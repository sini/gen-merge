# Core byte-mode merge engine — `evalModuleTree` + the shared `mergeDefs` fold.
#
# Design spec §1 (the 7-item primitive) + §2 (API). Reproduces `lib.evalModules` merge OUTPUT for
# den's surface with none of `lib.types`: collect+flatten imports, tie the self-referential `config`
# fixpoint (spec §1 item 4 — on the INJECTED evaluator, see `driveKnot`), collect per-option defs, priority-resolve
# (spec §1 priority subset, via ./priority.nix), dispatch structural types to their `.merge`
# strategy, route unknown keys through the freeformType, and check leaves via the injected gen-types
# `verify`. Class layering: gen-prelude → gen-types → gen-merge (this) → {gen-schema, gen-aspects}.
#
# ★★★ THE FOREIGN PROTOCOL IS REACHED THROUGH ONE UNIT AND NEVER SPELLED HERE. This engine runs types
# it did not build — a consumer may inject a foreign leaf vocabulary wholesale, and a gen type mounted
# in a foreign module system can face a foreign partner declared for the same option — so every
# question it asks a type it asks GEN-FIRST, then, for a type that answers in the other vocabulary,
# through `lib/interface.nix`'s import environment. The arm ORDER is the substance: the engine
# dispatches on gen's own record, and the foreign protocol is the foreign arm rather than the basis.
# A type carrying no foreign field is a first-class operand here, which is the whole point.
#
# `memo` (gen-memo.lib, REQUIRED — ADR-0008 item 2): the incremental plane's reuse DECISION.
# `warmDecide` below builds the bipartite contribution-relation FACT (module entries ↔
# declared-leaf locations) and hands it to `memo.warmDecision`, which answers `isClean`. This
# engine no longer decides reuse from its own footprint SET — it computes the relation and asks.
#
# `scope` (gen-scope.lib, REQUIRED — ADR-0006, ADR-0008 §1): the ONE universal graph evaluator.
# This engine declares no fixpoint driver of its own; the module tree is one node on that evaluator
# and `driveKnot` below is the whole of the seam. It is bound at the LIBRARY's construction
# (`lib/default.nix`), which is what puts it in lexical scope for `lib/types.nix`'s nested
# structural folds — see that file's header for why a per-call formal cannot reach them.
{
  prelude,
  priority,
  memo,
  scope,
  # The type vocabulary built OVER this engine (`lib/types.nix`'s result), for the one question
  # that needs gen's own constructors here: re-homing a recognised foreign container as the gen
  # container it is. A KNOT, tied lazily by every caller (`lib/default.nix`,
  # `ci/flake.nix`): nothing reads it while the vocabulary is still being built.
  strategies,
  # gen-types' library (the roster's `types`), for the one thing this engine takes from it: the
  # check-witness protocol gen-types owns, which the boundary builds every export through and reads
  # every fold's witness by. `lib/default.nix` has refused a `types` without it,
  # and one whose protocol disagrees with this engine's inline test, before this is imported.
  types,
  # The published, protocol-complete leaves (`lib/default.nix` `completedLeaves`), for the type the
  # engine's own `_module.check` record states: nixpkgs' docs walker reads `getSubOptions` off it,
  # which the raw gen-types leaf lacks. A KNOT, tied as `strategies` is.
  leaves,
  # The instantiating `lib` (`lib/default.nix`), present only when the engine was given one: the module
  # argument `lib`, never read here. `declArgs` and `baseArgs` branch on `engine ? lib` between a literal
  # without the key, the one the engine built with none uses, and the same literal with `inherit lib;`.
  # The branch reads the argument set's KEY and never the value: a `lib == null` test
  # forces the instance's top-level set on every engine built with nixpkgs' `lib`. The
  # branch is written at each site, not let-bound, because a binding here is a thunk every engine load
  # pays. A single literal with a null-able dynamic name still reserves its slot in every instance, for a
  # key that serves nothing on the no-`lib` engine; the branch costs the duplicated literal text. `engine`
  # is an already-interned name, so the binder adds no symbol.
  lib ? null,
  # The surface this instance's DOOR serves. `false`, the published instance: Gen's own evaluation, with the
  # declaration guard's strata. `true`: nixpkgs' `lib.evalModules` served on this engine (the seam that
  # replaces it in nixpkgs' `lib`), whose contract is nixpkgs' own fold, so an open module set takes no
  # declaration guard. An instantiation parameter like `lib`, never a request field: no caller of a
  # door can ask for it. It decides the door's evaluation only; a nested evaluation takes the surface of
  # whoever constructs it (`knot.stock`, below).
  stockSurface ? false,
  # the stock door record, supplied by the stock-surface instance only (`instance.nix`); `null` elsewhere
  stockDoor ? null,
}@engine:
let
  # The key set a child's request copies `nests.instance` through (`intersectAttrs`, which shares the value):
  # bound once per engine, because an attribute-set literal passed as an argument is a thunk per call.
  instanceSlot = {
    instance = null;
  };
  inherit (prelude)
    isAttrs
    isList
    concatMap
    concatLists
    foldl'
    filter
    map
    mapAttrs
    attrNames
    listToAttrs
    concatStringsSep
    optional
    length
    head
    tail
    setAttrByPath
    getAttrByPath
    all
    any
    ;
  # The two readers are the BUILTINS, stated rather than taken from gen-prelude. Module application,
  # in `callM` and `callD`, reads nixpkgs' functor-aware predicate (`lib.isFunction` and
  # `lib.functionArgs`, gen-prelude's readers) INLINE behind the builtin test, so a functor module is
  # applied by its `__functionArgs`. The
  # builtins stay bound here for that inline fast path and `isModuleValue`; every definition-value
  # site reads `prelude.isFunction` by name. Inline rather than the prelude
  # readers by name because `prelude.isFunction` is a lambda: binding it allocates an env on every
  # module application,
  # lambda and attrset modules included (+921,600 B on the hub's deepSubmodule n=1600, ratio 0.501
  # against the 0.500 bound), where the inline test costs those arms nothing.
  inherit (builtins) isFunction functionArgs;
  inherit (priority)
    dischargeIn
    filterOverrides
    filterOverridesRich
    sortProperties
    isOrderMarker
    pushDownProperties
    mkOptionDefault
    mkForce
    defaultPriority
    ;

  # nixpkgs' `lib.strings.escapeNixIdentifier`: a name that is not a Nix identifier, or is a keyword,
  # prints as a string literal (`$` escaped as `escapeNixString` does). The one home of the keyword
  # list, read by `showOption` and by the undeclared-option refusal's value print.
  escapeIdentifier =
    let
      keywords = [
        "assert"
        "else"
        "if"
        "in"
        "inherit"
        "let"
        "or"
        "rec"
        "then"
        "with"
      ];
    in
    s:
    if builtins.match "[a-zA-Z_][a-zA-Z0-9_'-]*" s != null && !(builtins.elem s keywords) then
      s
    else
      builtins.replaceStrings [ "$" ] [ "\\$" ] (builtins.toJSON s);

  # nixpkgs' `lib.options.showOption`: each segment through `escapeIdentifier`, so `a."b.c"` and
  # `a.b.c` stay two paths; the placeholders `*` and `<...>` print bare.
  showOption =
    let
      showPart =
        part: if part == "*" || builtins.match "<(.*)>" part != null then part else escapeIdentifier part;
    in
    loc:
    let
      # the path's JSON text: each segment one quoted string, so a segment class that holds no quote matches the
      # segments exactly
      s = builtins.toJSON loc;
    in
    # a path whose segments are each a non-keyword identifier, `*` or a `<...>` holding no dot prints as its join,
    # which is what `showPart` prints for each: the tests are primops applied here, so a refusal rendered under a
    # k-deep descent spends no call below this frame
    if
      builtins.match "\\[\"([a-zA-Z_][a-zA-Z0-9_'-]*|\\*|<[^.\"]*>)\"(,\"([a-zA-Z_][a-zA-Z0-9_'-]*|\\*|<[^.\"]*>)\")*]" s
      != null
      && builtins.match ".*\"(assert|else|if|in|inherit|let|or|rec|then|with)\".*" s == null
    then
      concatStringsSep "." loc
    else
      concatStringsSep "." (map showPart loc);

  showDefLine = (import ./definition-text.nix).line;
  showConflict =
    loc: defs:
    "gen-merge: the option `${showOption loc}' has conflicting definitions:"
    + (import ./definition-text.nix).values prelude defs;

  # The definition the undeclared-option refusal names: nixpkgs takes `head merged.unmatchedDefns`
  # (modules.nix), which is NAME-SORTED per level across a level's own undeclared keys and its
  # declared groups. `unmatched` lists own keys first, then groups, so the head is the first of the
  # smallest path (componentwise), the earlier entry winning a tie — which keeps nixpkgs' choice
  # among several definitions of one name.
  firstUnmatched =
    unmatched:
    foldl' (best: d: if d.path < best.path then d else best) (head unmatched) (tail unmatched);

  # The protocol boundary (lib/interface.nix). Imported HERE, and re-exported on the core seam, so the
  # dependency graph stays a chain — prelude → interface → this engine → the type vocabulary — rather
  # than a knot: the boundary needs only the prelude, this file's loc and conflict renderers, and the
  # constructor's default fold (`mergeDescriptorDefault`, below), and both of its consumers reach it
  # through the same binding, so their views of the foreign protocol cannot drift apart.
  #
  # ★ Two arguments close a loop back over this engine, both for the nested-tree crossing,
  # and both read lazily: gen's own containers, which re-homing rebuilds
  # a recognised foreign container as, and the nested tree's door, through which the export bridge
  # evaluates a nesting type's tree.
  interface = import ./interface.nix {
    inherit
      prelude
      showOption
      showConflict
      mergeDescriptorDefault
      nestedTreeAt
      emptyTreeAt
      types
      mergeDefsThreaded
      containerAt
      ;
    constructors = strategies;
  };
  # the declared-option homing door, applied once per library instance: each option then pays three frames, not four
  homedRootEval = interface.homedRootAt "evalModuleTree";

  reverse =
    xs:
    # a list of length 0 or 1 is its own reverse: no lets and no element thunk (`==` on `length` is evaluated in place)
    if length xs == 0 || length xs == 1 then
      xs
    else
      let
        n = length xs;
        # bound once, so an element's index is one subtraction of two variables, not a thunk for `n - 1`
        m = n - 1;
      in
      prelude.genList (i: prelude.elemAt xs (m - i)) n;

  # Vendored module-convention helper (audit §4 — a ~2-line pure attrset constructor, NOT the
  # `lib.types` machinery): tag a module with its definition site for error provenance.
  setDefaultModuleLocation = file: m: {
    _file = file;
    imports = [ m ];
  };

  # A nesting type's DEFINITIONS, as the modules its nested evaluation reads: the reference's
  # `submoduleWith` `allModules`, flag for flag. With `shorthandOnlyDefinesConfig` an attrset def is
  # CONFIG (`types.submodule`); otherwise, and for every function or path def, the def is a MODULE
  # (`(evalModules …).type`, `submoduleWith`'s default).
  defsAsModules =
    shorthandOnlyDefinesConfig: defs:
    map (
      d:
      if shorthandOnlyDefinesConfig && isAttrs d.value then
        {
          _file = toString (d.file or "<def>");
          config = d.value;
        }
      else
        setDefaultModuleLocation (toString (d.file or "<def>")) d.value
    ) defs;

  # A STRING naming an absolute path is a module the way a path literal is: the reference's
  # `loadModule` `import`s whatever is not a function or an attrset, so `"${inputs.x}/m.nix"` and
  # `"${modulesPath}/…"` load. Tested after the attrset arm, so a clean module never pays for it.
  isPathString = m: builtins.isString m && builtins.substring 0 1 m == "/";

  # The module-value domain, shared by every type whose definitions ARE modules (`submodule`,
  # `deferredModule`, and the tree's own `type` below) so they cannot drift into answering it
  # differently. The engine's `callM` applies a path, a string naming an absolute path, a function,
  # a `__functor` attrset or a plain attrset, and nothing else; the string test is the loader's own
  # `isPathString`, so this domain is nixpkgs `pathWith { absolute = true; }` beside attrsets and
  # functions, context irrelevant. It lives here rather than in `./types.nix` because the tree reads
  # it too, and this file is below that one.
  isModuleValue = v: isAttrs v || isFunction v || builtins.isPath v || isPathString v;

  # A STRUCTURAL FOLD IS TOTAL OVER ITS INPUT: a definition outside the type's stated domain is
  # refused catchably, naming the option, the type and the files, BEFORE the fold runs — otherwise
  # it reaches `imap0`/`//`/`?` and the interpreter aborts with a raw type error naming neither, or
  # (`deferredModule`) is accepted here and fails wherever it is imported. The engine reads a record's
  # `admits` only where the fold it runs carries no witness of a guard of it (`checked`), and a fold
  # is called from more places than the engine's option site, so each structural constructor applies
  # this to its own fold, passing the SAME binding it states as `admits`; its domain check therefore
  # cannot disagree with the `check` it exports. It tests the surviving definitions (after discharge, priority and
  # order), where nixpkgs' `checkedAndMerged` tests `defsFinal`, and forces each only to WHNF, which
  # the engine's discharge has already done. The refusal list is built only on refusal. The
  # quantifier is spelled inline rather than read from `admitsAll`: this door sits on every
  # structural fold, the submodule fold among them, and the call through the binding is a measured
  # allocation on the hub perf-bench's ratcheted `deepSubmodule` row. The
  # submodule's threaded fold spells the quantifier the same way and reaches this binding only to
  # refuse (`fold` is then never read), so its text is this throw's.
  refusingOutside =
    tyName: inDomain: fold: loc: defs:
    if all (d: inDomain d.value) defs then
      fold loc defs
    else
      throw "gen-merge: option `${showOption loc}' has definitions `${tyName}' cannot consume (${
        concatStringsSep ", " (map (d: toString (d.file or "<def>")) (filter (d: !(inDomain d.value)) defs))
      })";

  # The door's quantifier as the key walk's over-approximated arm (`keyWalk`) reads it: it keys a
  # position only where the door above would let its fold run. The door spells the same quantifier
  # inline, so the two are two spellings of one predicate, and `nesting-threaded-native-keyed-on-read`'s
  # agreement cell pins that they give one verdict over every structural container's domain.
  admitsAll = inDomain: defs: all (d: inDomain d.value) defs;

  # The refusal of a value that is none of those shapes, one binding for every reader that loads a
  # module: the config and declaration strata's `callM`/`callD`, and the lint's `collect`.
  notAModule =
    m:
    throw "gen-merge: a module must be a path, a function or an attribute set, and this one is ${builtins.typeOf m} (an `imports' element, or a nesting type's definition read as a module)";

  # Deep attrset merge (rhs wins at leaves) — for the `_module` pseudo-tree and the final
  # declared-over-freeform config merge (~:433).
  recursiveUpdate =
    lhs: rhs:
    lhs
    // mapAttrs (
      n: v:
      if (lhs ? ${n}) && isAttrs (lhs.${n} or null) && isAttrs v then recursiveUpdate lhs.${n} v else v
    ) rhs;

  # An option-decl LEAF is a `mkOption` descriptor (tagged `_type = "option"` by `lib/types.nix` `mkOption`).
  # Anything else inside the `options` tree is an option-GROUP: a plain attrset of sub-declarations.
  # THE TWO LEAF PREDICATES' LAW, stated once for both. `isOptLeaf v` is `(v._type or null) == "option"` on every
  # value (a non-attrset's `._type or null` is null on every evaluator, `test-leaf-test-on-non-attrsets`), and
  # `isPathString m` is its own body. At the hot sites (the per-module path test of the collector, the per-key leaf
  # test of the declaration walks) each is spelled in place with that exact text, so the site pays no call; every
  # other site, and every use as a function value, calls the definition. A spelling in place keeps `or null`:
  # without it a group child throws (the `or null` red). `test-leaf-predicates-in-place-answer-as-defined` reads both
  # spellings against the definitions, and `isOptLeaf` against nixpkgs' `isOption`, at each predicate's boundary.
  isOptLeaf = v: (v._type or null) == "option";

  # A GROUP declared at a loc another module declares as a LEAF (nixpkgs `mergeModules'`'s
  # `optionTreeToOption`, the `nix.settings` shape). Where every leaf there is typed `submodule`, which
  # is nixpkgs' own admission predicate (the type's name), each group is one more declaration of that
  # option: the last leaf's type rebuilt over the one module `{ options = <group>; }`. The rebuild
  # keeps the leaf's constructor, partiality, shorthand and class and states no specialArgs, as
  # nixpkgs' converted declaration (`specialArgs = { }`, `class = null`, `shorthand = null`) is
  # neutral in every field its relation joins (`interface.importedGroupRebuild`). The leaves'
  # relation folds it in and `fixupModuleSets` unions its module beside theirs, so the nested tree
  # declares the group's options. Any other leaf blocks nesting. The refusal names the first
  # blocking leaf that states a type, falling back to the untyped message only when none does.
  # Both declaration folds keep the order of `ys`. A blocked site lookup (`lk = null`) reads `null`.
  nestedGroupDecls =
    lk: ys:
    let
      leaves = filter isOptLeaf ys;
      blocking = filter (
        l:
        !((l.type.name or null) == "submodule" && (interface.importedSubstructure l.type).modules != null)
      ) leaves;
      typed = filter (leaf: leaf ? type) blocking;
      ty =
        if typed == [ ] then
          "it states no type, which"
        else
          "its type `${interface.nameOf (head typed).type}'";
      rebuild = interface.importedGroupRebuild (prelude.last leaves).type;
    in
    if leaves == [ ] then
      if all (y: y ? _type || (y ? type && y ? outPath && y.type == "derivation")) ys then
        ys
      else if lk == null then
        null
      else
        throw "gen-merge: option `${showOption lk}' is declared both as a non-option value and as an option-group; move the non-option value under `config' or declare an option with `mkOption'"
    else if blocking != [ ] then
      if lk == null then
        null
      else
        throw "gen-merge: option `${showOption lk}' is declared both as an option and as an option-group, and ${ty} admits no nested option"
    else
      map (
        y:
        if isOptLeaf y then
          y
        else if y ? _type || (y ? type && y ? outPath && y.type == "derivation") then
          throw "gen-merge: option `${showOption lk}' is declared both as an option and as a non-option value; move the non-option value under `config' or declare an option with `mkOption'"
        else
          {
            _type = "option";
            type = rebuild [ { options = y; } ];
          }
      ) ys;

  # ── THE OPTION RECORD, IN nixpkgs' SHAPE ──────
  # A declaration carries `loc` and `declarations` (the declaring modules' files, read off the
  # evaluation's own `sitesAt`, in nixpkgs' order: its module list is reversed once) and nixpkgs'
  # string form, `__toString = _: showOption loc` (nixpkgs `lib/modules.nix`
  # `mergeOptionDecls`/`evalOptionValue`), so `"${opt}"` reads the path there as here.
  #
  # THE STRATUM-1 DOOR (`declaredOptions`) publishes declarations, not evaluated options, so its record
  # is the declaration and the evaluated keys nixpkgs adds beside it are REFUSED BY NAME, never absent, because an absent key is
  # an uncatchable abort in the reader (ADR-0025 item 1). One shared record, so a refusal costs no
  # thunk per option. nixpkgs has no such door. `options` is not among them: it is `getSubModules` of
  # the declared type, a declaration fact, so a stamped declaration answers it as `serveOptions` does.
  unansweredOptionKeys = listToAttrs (
    map
      (k: {
        name = k;
        value = throw "gen-merge: a gen option record does not answer `${k}': it is the declaration, not the evaluated option; read the value off the evaluation's `config' and its definitions off `provenance'";
      })
      [
        "value"
        "isDefined"
        "definitions"
        "definitionsWithLocations"
        "files"
        "highestPrio"
        "declarationPositions"
        "valueMeta"
      ]
  );
  # THE EVALUATED RECORD, served wherever an evaluation publishes one: its `options`, a module's own
  # `options` argument, and `getSubOptions`. nixpkgs' keys are projections of ONE list, the
  # definitions its type merge read (`defsFinal`), and here they are projections of the list gen's
  # type merge read (`typeDefs`, carried on `optionDefs.defs`), so no key is a second derivation free
  # to disagree with the fold. `value` is the option's own merged value (`optionDefs.values`, the
  # declared-only tree), as nixpkgs' is, never the module config: that one's freeform layer would
  # make a freeform key gated on `options.x.value` a cycle. The `<default>` sentinel takes the file
  # nixpkgs gives it, `head declarations`; `highestPrio`'s `null` (nothing survived discharge) reads
  # as nixpkgs' `filterOverrides'` seed, 9999; `options` is `[ ]`, nixpkgs' value after
  # `fixupOptionType`. `valueMeta`, nixpkgs' v2-merge metadata, is the same projection where the type
  # is foreign and folded by its own merge (`interface.foreignValueMeta`), and refused by name at every
  # other type.
  # nixpkgs' `fixupOptionType` over one declaration `v` declared at `sites` (in the reference's order): the
  # served record's type (`serveOptions`) and the stratum-1 door's (`declaredOptions`), one derivation
  servedType =
    sites: v:
    # nixpkgs' `fixupOptionType`: a declaration stating no type is `unspecified`
    # and, with one TYPED declaration stating a module set, that set located at that
    # declaration's file, as nixpkgs' `mergeOptionDecls` hands each typed declaration's
    # sub-modules to `substSubModules` (an untyped one contributes none), and as a redeclared
    # option's is (`fixupModuleSets`, whose one-declaration case this is, built directly)
    if !(v ? type) then
      strategies.unspecified
    # presence first, so a gen type pays no call
    else if
      if v.type ? substructure then
        v.type.substructure.modules != null
      # a foreign record's module set by `rebuildsRecord`, which reads `importedSubstructure`'s `modules` field alone:
      # the record that call builds would allocate three fields per served option for this one test
      else
        interface.rebuildsRecord v.type
    then
      let
        typed = filter (s: s.decl ? type) sites;
      in
      if length typed == 1 then
        let
          sub = interface.importedSubstructure v.type;
        in
        # a null module set by `sameValue.modules`, which answers an absent field `[ ]`, as the general fixup asks it
        if sub.modules == null || interface.sameValue.modules v.type == null then
          v.type
        else
          # the modules are the DECLARATION's, located at its file; the rebuild is the served type's
          interface.carriedAtDepth true v.type (
            sub.rebuild (
              let
                m = interface.sameValue.modules (head typed).decl.type;
              in
              if m == null then [ ] else map (setDefaultModuleLocation (head typed).file) m
            )
          )
      else
        v.type
    else
      v.type;
  # The served and stamped trees descend `declaringSitesAt`'s trie with the key (`trie`, the node at `loc`), so a
  # leaf's sites are its node's, one select per key: a loc the trie does not hold has no sites, as the
  # trie's own walk answers it.
  serveOptions =
    trie: loc: prov: defs: cfg: tree:
    mapAttrs (
      k: v:
      let
        lk = loc ++ [ k ];
      in
      if ((v._type or null) == "option") then
        let
          # the reference's declaration order: its module list reversed once, as its definitions are
          sites = reverse (trie.under.${k}.sites or [ ]);
          # A `definition` record (`mkDefinition`) is served as the definition it is, `{ file; value; }`;
          # nixpkgs serves the record itself, so its entry also carries `_type = "definition"`. Equal
          # file and value, not equal records, and the difference is observable: nixos'
          # `tasks/filesystems/zfs.nix:703` compares `definitionsWithLocations == [ { file; value; } ]`,
          # which reads `true` here and `false` under nixpkgs for an option defined by a record.
          dwl = map (d: if d.file == "<default>" then d // { file = (head sites).file; } else d) defs.${k};
          ty = servedType sites v;
        in
        v
        // {
          type = ty;
          loc = lk;
          declarations = map (s: s.file) sites;
          __toString = _: showOption lk;
          definitionsWithLocations = dwl;
          definitions = map (d: d.value) dwl;
          files = map (d: d.file) dwl;
          isDefined = dwl != [ ];
          highestPrio = if prov.${k}.priority == null then 9999 else prov.${k}.priority;
          value = cfg.${k};
          declarationPositions =
            let
              # Only rebuilt groups need the path. All their sites share the same prefix.
              rel =
                let
                  d = (head (filter (x: x ? depth) sites)).depth;
                in
                if d == 0 then loc else drop d loc;
            in
            map (
              s:
              let
                pos = builtins.unsafeGetAttrPos k (
                  s.parent or (foldl' (a: k: a.${k}) (s.options or s.content.options or { }) rel)
                );
              in
              if pos != null then
                pos
              else
                {
                  inherit (s) file;
                  line = null;
                  column = null;
                }
            ) sites;
          options = [ ];
          # nixpkgs' v2-merge metadata of the served type (`interface.foreignValueMeta`); a declaration
          # stating no type has nixpkgs' `fixupOptionType` default, whose merge states no `v2`, so `{ }`
          valueMeta = if v ? type then interface.foreignValueMeta true ty lk dwl else { };
        }
      else
        serveOptions (trie.under.${k} or { }) lk prov.${k} defs.${k} cfg.${k} v
    ) tree;
  stampOptions =
    trie: loc: tree:
    mapAttrs (
      k: v:
      let
        lk = loc ++ [ k ];
      in
      # isOptLeaf inlined: the stamp runs once per staged pass, and the call costs a frame on each
      if isAttrs v then
        if (v._type or null) == "option" then
          v
          // unansweredOptionKeys
          // {
            options = [ ];
            loc = lk;
            declarations = map (s: s.file) (reverse (trie.under.${k}.sites or [ ]));
            __toString = _: showOption lk;
          }
        else if v ? _type || (v ? type && v ? outPath && v.type == "derivation") then
          v
        else
          stampOptions (trie.under.${k} or { }) lk v
      else
        v
    ) tree;

  # ── isOptLeaf's missing THIRD arm: a declaration-plane misuse ─────────────
  # The disjunction above is binary, so a value that is neither a leaf nor a group is recursed into
  # as though its own internals were sub-declarations — and the abort fires frames below the mistake
  # as a raw, pathless, `tryEval`-UNCATCHABLE Nix type error (`expected a set but found a string:
  # "merge"`). ADR-0025 item 1 rules that every operation returns a value or a NAMED refusal.
  #
  # The misplaceable tag set is CLOSED at seven, enumerable from this library's own source
  # (`grep -rhoP '_type\s*=\s*"\K[a-zA-Z-]+' lib/`): `merge`, `if`, `order`, `override` and
  # `definition` are DEFINITION-plane combinators (`lib/priority.nix`), the type tag belongs to a TYPE object
  # (`lib/interface.nix`, asked through `interface.isOptionType` because that literal is private to
  # that unit), and `configuration` is an evaluation's own result (`evalModuleTree`); `option` is the
  # legitimate leaf. They carry THREE diagnoses, not one message repeated — a combinator on the wrong
  # plane, a type where a declaration belongs and an evaluated configuration where a declaration
  # belongs have different remedies, and one shared string would misdiagnose a member while satisfying
  # the enumeration.
  declPlaneMisuseTag =
    v:
    if !(isAttrs v) then
      null
    else if interface.isOptionType v then
      "bare-type"
    else
      let
        tag = v._type or null;
      in
      if tag == "merge" || tag == "if" || tag == "order" || tag == "override" || tag == "definition" then
        "combinator"
      else if tag == "configuration" then
        "configuration"
      else
        null;

  declPlaneMisuseMessage =
    loc: v: tag:
    let
      # A misuse AT the root of a module's own `options` has no option path to name — the offending
      # value IS the tree. Every other depth names the path, like the collision throw below.
      at = if loc == [ ] then "the `options' attrset itself" else "option `${showOption loc}'";
    in
    if tag == "option" then
      "gen-merge: ${at} is a single option declaration, not an attrset of them; "
      + "name it: `options.<name> = mkOption { ... }'"
    else if tag == "bare-type" then
      "gen-merge: ${at} is declared as a bare type (`${interface.nameOf v}'), not a declaration; "
      + "wrap it: `mkOption { type = <that type>; }'"
    else if tag == "configuration" then
      "gen-merge: ${at} is declared as an evaluated configuration (an evaluation's result), not a "
      + "declaration; declare an option whose type is a submodule of the modules that make up the "
      + "configuration, or import those modules"
    else
      "gen-merge: ${at} is declared as the `${v._type}' combinator "
      + "(mkMerge/mkIf/mkOrder/mkBefore/mkAfter/mkForce/mkOverride/mkDefinition build DEFINITIONS, not "
      + "DECLARATIONS); move it under `config'/`imports', or write one plain attrset here";

  # Walks a module's declaration subtree, refusing BY NAME the instant it meets a misplaced tag at
  # ANY depth. Stops structurally at a genuine leaf (`_type == "option"`), any other typed value
  # (`_type` outside the seven misuse tags), or a derivation (`type == "derivation"` with `outPath`,
  # so an option group carrying an unread `type` key is never forced) — their internals are not a
  # declaration tree. Otherwise recurses exactly where `isOptLeaf`'s group arm
  # would, keeping per-key `mapAttrs` laziness and zero extra checks on plain groups.
  validateDeclSubtree =
    loc: v:
    if !(isAttrs v) then
      v
    else if v ? _type then
      if isOptLeaf v then
        v
      else if declPlaneMisuseTag v != null then
        throw (declPlaneMisuseMessage loc v (declPlaneMisuseTag v))
      else
        v
    else if v ? type && v ? outPath && v.type == "derivation" then
      v
    else
      mapAttrs (
        k: c: if ((c._type or null) == "option") then c else validateDeclSubtree (loc ++ [ k ]) c
      ) v;

  # ── fixed-input core marker (design spec §2.5) ────────────────────────────
  # A def value that CARRIES an already-merged subtree: `mkCoreValue digest values` tags
  # `values` (the by-contract full-merge output for a whole loc) so a consumer (gen-class tier-2)
  # can hand the engine a pre-computed result and skip the discharge/fold/verify spine for that loc.
  # This is a DIFFERENT insertion point from the README's per-option combine-kernel seam (that swaps
  # byte-vs-confluent HOW defs join; this short-circuits WHETHER they are joined at all). Recognised
  # ONLY when `evalModuleTree` runs with `coreShortCircuit = true` — default-off leaves the marker an
  # ordinary attrset value, so the engine is byte-for-byte unchanged (spec §2.5 opt-in constraint).
  # Two positional operands: the digest names the subtree, `values` is the
  # subject it tags. Positional arity is structural, so there is no field to check.
  mkCoreValue = digest: values: {
    __coreValue = true;
    inherit digest values;
  };
  isCoreValue = v: isAttrs v && (v.__coreValue or false) == true;

  # Merge two TYPES through the `functor`/`typeMerge` protocol the library already ships
  # (lib/types.nix), guarded on both halves. nixpkgs assumes every type it meets carries the full
  # protocol; gen-merge meets types that do not — a gen-types PARAMETRIC leaf (`enum`, `struct`,
  # `union`) reaches the unified namespace as a bare constructor and is never protocol-completed, so
  # it carries no `functor`. A missing half answers "not mergeable" rather than aborting on a missing
  # attribute. This is the ONE binding both strata that ask the question consult — the ELEMENT
  # stratum (a container's own relation, `lib/types.nix` `elementRel`, which asks this about the two
  # ELEMENTS) and the DECLARATION stratum (`redeclareDecl` below) — so the two cannot drift into
  # answering it differently.
  #
  # A NON-MOUNTABLE operand answers "not mergeable" BEFORE the protocol halves are read, and this
  # ordering is load-bearing rather than defensive. The tree-as-a-type (`evalModuleTree`'s `.type`,
  # below) now carries `typeMerge`/`functor` as NAMED REFUSALS — reading either says "this is not an
  # option type" — but "do these two types merge?" is a question with a true answer here, and it is
  # `null`: they do not. Returning the value keeps the declaration stratum's own refusal, which names
  # BOTH types and every declaring file, in place of a refusal that would name only the tree.
  # ★★★ THE DISPATCH BASIS IS THE GEN-NATIVE RELATION, AND THE FOREIGN PROTOCOL IS THE SECOND ARM.
  #
  # This read `a.typeMerge b.functor` and nothing else — so the engine spoke the foreign protocol on
  # types that NEVER CROSS. That was not incidental coupling: `redeclareDecl` below calls this on the
  # pure-gen declaration path and throws on a `null` answer, and the containers reached it through
  # the element functor's `binOp`, so every container merge recursed back through the same
  # protocol-shaped relation. Strip the protocol fields from gen types under that arrangement and
  # every option declared twice throws.
  #
  # ★★ `typeMergeRel` IS ROW-FREE, WHICH IS THE WHOLE DIFFERENCE. nixpkgs asks
  # `a.typeMerge b.functor`: the second operand is a FUNCTOR PAYLOAD — a row whose shape both sides
  # must agree on, which is why the boundary needs a guard for a payload naming anything beyond the
  # role it understands (`lib/interface.nix` `importedCarried`). The relation takes THE OTHER TYPE.
  # No payload spelling crosses, so it is gen's own relation rather than the foreign protocol renamed.
  #
  # It is PARTIAL and its refusal is NAMED: `{ merged = <type>; }` or `{ refused = <reason>; }`, so
  # a caller that must throw can say what did not merge instead of reporting a bare null. This
  # binding still answers `null` for "not mergeable" because that is the contract its two callers
  # already read; the named reason is available to a caller that wants it.
  #
  # ★ THE FOREIGN ARM STAYS, AND IT IS NOT LEGACY. gen-merge meets FOREIGN functors by construction —
  # a gen type mounted in a foreign module system can face a same-named foreign type declared for
  # the same option. That partner has no `typeMergeRel` and never will. Removing the arm would make
  # the boundary one-directional, which is exactly the ceremony predicate this work is measured
  # against. The arm is the boundary's IMPORT ENVIRONMENT, reached here and spelled there: this is
  # the engine's own read of a foreign type, and it is why the inbound half is load-bearing rather
  # than decorative.
  #
  # ★ THE GEN ARM TAKES THE FOREIGN ARM'S PRE-FLIGHT, ONCE PER ENTRY. A gen relation
  # descends one carried role per call (`elementRel`, the union's pairwise members), so over a cyclic
  # type (`r = either int (listOf r)` declared twice) it never bottoms out, and nixpkgs' twin
  # overflows the stack on the same pair. Both operands are asked `importedDecidable` first, the
  # foreign arm's own walk and fuel; a pair that passes is a finite tree within the fuel, so the
  # relation's descent ends, and one that does not is `null`, named by `mergeTypesReason` below. The
  # descent itself (`relationMergeWithin`, reached through `mergeTypesWithin`, the element stratum's
  # `mergeElemTypes`) asks no pre-flight again: each operand it meets is a sub-tree of one already
  # walked, so asking again would re-walk every sub-tree once per level, quadratic in depth. Every
  # other ENTRY to a gen relation asks it too: `declaredPair`'s veto below, and `exportType`'s
  # `typeMerge` and `binOp` (`lib/interface.nix`), which a foreign engine calls.
  # one role down, a step owing a debt owes the debt tree's node there (one operand per owed set) and the role its own
  # earlier operand carries; a thread with no debt tree is read as before (`interface.metWith.anything.functorRecord`)
  relationMergeWithin =
    rewrites: a: b:
    if b ? wraps && interface.wrapsKeyOf b a then
      relationMergeWithin rewrites b a
    else if a ? typeMergeRel then
      let
        # a gen container relation taking a step's debt meets its role pair with it, one descent (`rewrites`): a gen
        # partner's, and an element container's foreign partner's (`lib/types.nix` `elementRelIn`, whose foreign arm meets
        # the element pair with the debt); a union's threaded form is a gen partner's alone
        answer =
          if
            rewrites != null
            && rewrites ? band
            && a ? typeMergeRel.rewrites
            && isAttrs b
            && (b ? carries || a ? carries.element)
          then
            a.typeMergeRel.rewrites rewrites b
          else
            a.typeMergeRel b;
      in
      # a `meets` answer is the carrier: met at every role it carries and at the top. A join carrying no role
      # (no element, no alternatives, no payload to hold an option) is met at the top alone, so it pays no
      # `rolesMet`, which would read nothing of it
      if answer.meets or false then
        (
          let
            r = answer.merged;
          in
          # a join taken past the witness (`holds`) is met holding each operand's fold; the word is spelled per
          # call, so a meet that does not hold allocates nothing for it
          if answer.holds or false then
            interface.metWith.importLeaf rewrites (
              interface.metWith.metWith rewrites "holds"
                (
                  if !(interface.statesPayload r) && !(r ? carries.element) && !(r ? carries.alternatives) then
                    r
                  else
                    rolesMet rewrites r a b
                )
                (
                  if rewrites == null then
                    [
                      a
                      b
                    ]
                  else
                    rewrites.xs
                )
            )
          else if !(interface.statesPayload r) && !(r ? carries.element) && !(r ? carries.alternatives) then
            (interface.metWith.importLeaf rewrites (
              interface.metWith.metWith rewrites true r (
                if rewrites == null then
                  [
                    a
                    b
                  ]
                else
                  rewrites.xs
              )
            ))
          else
            (interface.metWith.importLeaf rewrites (
              interface.metWith.metWith rewrites true
                # a relation whose element is the pair's own met element (`rolesMet`, `lib/types.nix`) descended once
                # already; a step owing a debt still meets its roles with it
                (
                  if
                    (answer.rolesMet or false)
                    && (
                      rewrites == null
                      ||
                        rewrites != null
                        && rewrites ? band
                        && a ? typeMergeRel.rewrites
                        && isAttrs b
                        && (b ? carries || a ? carries.element)
                    )
                  then
                    r
                  else
                    rolesMet rewrites r a b
                )
                (
                  if rewrites == null then
                    [
                      a
                      b
                    ]
                  else
                    rewrites.xs
                )
            ))
        )
      # a foreign author's relation the door retained (`retainedRelation`) is met at every role its functor
      # payload states even where its witness took the join: the witness compares names, never checks, so a
      # held role's check is as uncertified as on the raw foreign arm below. The top is met by the caller
      # (`mergeTypesBy`), relativised; only the absolute meet waits on `holds`. A join the door refused by name, an
      # ad-hoc override again, stays refused: its functor would rebuild the override unrefused. The door's closure
      # (`interface.rebuildClosed.own`) marks every join it serves coherent and keeps a refused join's own check, so
      # the mark tells the two apart
      else if answer ? merged then
        (
          if answer.rolesMet or false then
            answer.merged
          else if
            rewrites != null
            ||
              a ? retainedRelation
              && !((answer.merged.merge or { }) ? v2 && !(answer.merged.check.isV2MergeCoherent or false))
          then
            rolesMet rewrites answer.merged a b
          else
            answer.merged
        )
      else
        null
    else
      let
        r = interface.importedMerge a b;
      in
      if r == null then
        (
          # A collection its entries can read (lib/types.nix `collectionOf`) below a foreign decider: the decider's relation
          # would rebuild its own plain container, so it declines the pair, and the collection's relation is asked instead.
          # The wrappers above it are joined by their own relation over one element, which decides their parameters alone.
          if b ? collects then
            relationMergeWithin rewrites b a
          else if !(interface.importedDecidable b && interface.collections.held b) then
            null
          else
            let
              ea = interface.carriedAt "element" a;
              eb = interface.carriedAt "element" b;
              la = interface.carriedAt "alternatives" a;
              lb = interface.carriedAt "alternatives" b;
            in
            if ea != null && eb != null then
              let
                wrapper = interface.rebuiltOverAt "element" ea b;
                joined = if wrapper == null then null else interface.importedMerge a wrapper;
                met = mergeTypesWithin ea eb;
              in
              if joined == null || met == null then null else interface.rebuiltOverAt "element" met joined.merged
            else if la != null && lb != null && (a.name or null) == (b.name or null) then
              let
                met = builtins.genList (i: mergeTypesWithin (builtins.elemAt la i) (builtins.elemAt lb i)) 2;
              in
              if builtins.any (x: x == null) met then null else interface.rebuiltOverAt "alternatives" met a
            else
              null
        )
      # a join taken past the witness (it renames an operand, `importedMerge`'s answer `holds`) is met here
      # holding every operand's fold
      else if r.holds or false then
        (interface.metWith.importLeaf rewrites (
          interface.metWith.metWith rewrites "holds" (rolesMet rewrites r.merged a b) (
            if rewrites == null then
              [
                a
                b
              ]
            else
              rewrites.xs
          )
        ))
      else
        rolesMet rewrites r.merged a b;
  rolesMet =
    rewrites: r: a: b:
    let
      # (each role's three records, and the helpers below, written where they are read: a binding is a thunk per call)
      el = map (interface.carriedAt "element") [
        r
        a
        b
      ];
      al = map (interface.carriedAt "alternatives") [
        r
        a
        b
      ];
      # a carried role's own join met with the operands' at that role, and at every role below it
      innerMet =
        o: r': a': b':
        (if o ? tag || o ? bNames then interface.metWith.metWith o else interface.metWith.core) false
          (rolesMet o r' a' b')
          (
            if o == null || o ? tag then
              [
                a'
                b'
              ]
            else
              o.xs
          );
    in
    if builtins.all (x: x != null) el then
      (
        let
          # a role's thread: a step thread's own (`readers`, the fold's), or the role's operands read off a thread with no debt tree;
          # a step owing no debt hands the role its operands' tree comparisons with the join's (`tag`), made once at the descent's
          # top and read node by node below it (`interface.metWith.anything.below`), forced only where a role meet relativises
          m = innerMet (
            if rewrites == null || rewrites ? tag then
              {
                tag =
                  interface.metWith.anything.below rewrites r 0 a b (builtins.elemAt el 0) (builtins.elemAt el 1)
                    (builtins.elemAt el 2);
              }
            else if rewrites ? readers then
              interface.metWith.anything.inner rewrites r 0 (interface.carriedAt "element") (
                rewrites.readers rewrites (t: t.el) (interface.carriedAt "element")
              )
            else
              interface.metWith.anything.functorRecord rewrites (interface.carriedAt "element")
          ) (builtins.elemAt el 0) (builtins.elemAt el 1) (builtins.elemAt el 2);
        in
        if interface.sameValue m (builtins.elemAt el 0) then
          r
        else
          (
            let
              x = interface.rebuiltOverAt "element" m r;
            in
            if x == null then r else x
          )
      )
    else if builtins.all (x: x != null) al then
      (
        let
          m = builtins.genList (
            i:
            innerMet
              (
                if rewrites == null || rewrites ? tag then
                  {
                    tag =
                      interface.metWith.anything.below rewrites r i a b (builtins.elemAt (builtins.elemAt al 0) i)
                        (builtins.elemAt (builtins.elemAt al 1) i)
                        (builtins.elemAt (builtins.elemAt al 2) i);
                  }
                else if rewrites ? readers then
                  interface.metWith.anything.inner rewrites r i
                    (
                      d:
                      let
                        x = interface.carriedAt "alternatives" d;
                      in
                      if x == null then null else builtins.elemAt x i
                    )
                    (
                      rewrites.readers rewrites (t: builtins.elemAt t.priorityBand i) (
                        d:
                        let
                          x = interface.carriedAt "alternatives" d;
                        in
                        if x == null then null else builtins.elemAt x i
                      )
                    )
                else
                  interface.metWith.anything.functorRecord rewrites (
                    d:
                    let
                      x = interface.carriedAt "alternatives" d;
                    in
                    if x == null then null else builtins.elemAt x i
                  )
              )
              (builtins.elemAt (builtins.elemAt al 0) i)
              (builtins.elemAt (builtins.elemAt al 1) i)
              (builtins.elemAt (builtins.elemAt al 2) i)
          ) 2;
        in
        if
          interface.sameValue (builtins.elemAt m 0) (builtins.elemAt (builtins.elemAt al 0) 0)
          && interface.sameValue (builtins.elemAt m 1) (builtins.elemAt (builtins.elemAt al 0) 1)
        then
          r
        else
          (
            let
              x = interface.rebuiltOverAt "alternatives" m r;
            in
            if x == null then r else x
          )
      )
    else
      # a held option (`attrTag`'s tag) is met as an element is: the join's option with both operands'
      (
        let
          # the meet is handed the operands without `verify`, which is read once on the MERGED value, as the
          # held option's carriage reads it (`interface.carriedAtDepth`'s `optioned`): met per definition, it would
          # refuse two definitions whose merged value it admits
          unverified = d: if d ? verify then builtins.removeAttrs d [ "verify" ] else d;
          x = interface.rebuiltOverAt "options" {
            from = [
              a
              b
            ];
            over =
              _: _: o: ds:
              if length ds == 2 then
                let
                  vs = filter (d: d ? verify) ds;
                  c = innerMet null o.type (unverified (head ds)) (unverified (builtins.elemAt ds 1));
                  verdict = v: builtins.foldl' (e: d: if e != null then e else d.verify v) null vs;
                in
                if vs == [ ] then
                  c
                else if c.merge ? v2 then
                  c
                  // {
                    merge = {
                      __functor =
                        self: loc: defs:
                        (self.v2 { inherit loc defs; }).value;
                      v2 =
                        args:
                        let
                          v = c.merge.v2 args;
                          e = verdict v.value;
                        in
                        if v.headError != null || e == null then v else v // { headError.message = e; };
                    };
                  }
                else
                  c
                  // {
                    merge =
                      loc: defs:
                      let
                        v = c.merge loc defs;
                        e = verdict v;
                      in
                      if e == null then
                        v
                      else
                        throw "gen-merge: a definition for option `${showOption loc}' is not of type `${
                          if builtins.isString (c.description or null) then c.description else interface.nameOf c
                        }'. TypeError: ${e}";
                  }
              else
                o.type;
          } r;
        in
        if x == null then r else x
      );
  relationMerge =
    a: b:
    if a ? typeMergeRel && !(interface.importedDecidable a && interface.importedDecidable b) then
      null
    else
      relationMergeWithin null a b;

  # ★★ A REDECLARED OPTION ACCEPTS A DEFINITION ONLY IF EVERY DECLARED CHECK DOES: EVERY TYPE MERGE IS
  # MET (owner-ruled 2026-10-06, the meet reading of a redeclaration). nixpkgs'
  # `addCheck` is `elemType // { check = …; }`: it keeps its base's name and relation, so a relation
  # answers its base's own `self`, a type that no longer holds the added check, and nixpkgs serves the
  # value the wrapper refuses. Each step here answers `interface.metWith.core false m [ a b ]`: the relation's join
  # `m` (the carrier: its fold, name and functor, decided by nixpkgs' later-operand rule) restricted by
  # each operand's check it does not carry. By induction over the fold, the declared type accepts only
  # what every declaration accepts, a lower bound, not the greatest one (a join stricter than the
  # conjunction stays stricter). `declaredPair`'s veto arm routes a relation's `meets` answer through
  # the same function, and the foreign arm meets role by role (`rolesMet`).
  #  - A gen x gen step whose answer carries both operands owes nothing, so it is answered before
  #    `metWith` is called and allocates nothing. A certified operand (`typeMergeRel.exact`) is carried
  #    only where the answer is its own construction or a join stating parameters (`metWith`'s reading,
  #    with its scope); a leaf answer beside another construction's record meets it.
  #  - A pair that is ONE value keeps it (`x ⊔ x = x ⊓ x = x`): the same wrapped binding declared
  #    twice merges and keeps its check. An ad-hoc override (`adHocChecked`) is the exception: it is no
  #    type, so `sameValue.kept` meets it as two values are met.
  #  - The constructor's own law over its PARAMETERS is kept: a fresh join of one constructor that
  #    widens an operand's parameters (`enum`'s value union) owes that operand only where its own
  #    parameters admit the value, so a wrapper over it stays owed (`metWith`).
  #  - ★ AT A MODULE SET THE STEP CARRIES EVERY CHECK THE JOIN DROPS: the
  #    module-set fold does not enforce a met record's check, so `metWith` answers the join restricted by
  #    the dropped checks (`interface.carriedAtDepth`), which the fold enforces as it enforces one declared
  #    alone: a witnessed rewrite's, a foreign wrapper's, which states no witness, and a mounted record's.
  #    The declaration list's fixup carries a root again over its rebuild (`fixupModuleSets`),
  #    and so does the type merge of several definitions, the freeform plane's
  #    (`mergeTypeDefs`); a union's member, which no fixup reaches, is carried by the step.
  #  - EVERY FOLD STEP IS MET, A HELD STEP INCLUDED. An answer stating `holds` is not taken as met:
  #    an operand's exported `typeMerge` answers a held record met with that operand alone (it is
  #    handed a functor, never the partner), and an author's answer can state `holds` itself. A
  #    stated relation supplies the join, never a certificate (`interface.foreignRel`).
  #
  # The step lives HERE rather than at `declaredPair`, because a check is dropped wherever a type
  # merge runs and this is the binding every stratum reaches: `listOf (addCheck int p)` beside
  # `listOf int` drops it one level down, inside `elementRel`, which `declaredPair` never sees.
  # "One value" is `interface.sameValue`: Nix `==` over `closuresFirst`'s subject, because an exported
  # record is cyclic, with the record's PHRASE left out (display data, and for a nesting type an output of
  # its own module set), and on a record stating a module set its own evaluation's outputs too
  # (`interface.sameValue.subject`). The comparison runs only on the path where a witnessed rewrite would be dropped;
  # a record with no witness short-circuits. The kept value publishes nixpkgs' phrase (`interface.sameValue.kept`).
  # `replacesVerify` (lib/interface.nix), restated inline for cost: this is asked of both operands of every step
  dropsWrappedCheck =
    let
      verifySlice = builtins.intersectAttrs { verify = null; };
      dropsWrappedCheck =
        m: o:
        (
          interface.rewritesCheck o
          ||
            o ? verify
            && !(builtins.isFunction (o.__typeSelf or null) && verifySlice o == verifySlice (o.__typeSelf null))
        )
        && !(interface.sameValue m o);
    in
    dropsWrappedCheck;
  mergeTypesBy =
    relation: a: b:
    let
      m = relation a b;
    in
    if m == null then
      null
    else if !(dropsWrappedCheck m a || dropsWrappedCheck m b) then
      # a gen relation's answer carries a certified operand where it is a container join, that operand's own
      # construction (one check witness), or a fresh join, stating parameters and neither operand's own
      # construction: nothing is owed, and nothing is allocated (`metWith`'s first test, inline, and its scope;
      # reached past the operand's own witness test, the partner's makes the payload disjunct `metWith`'s fresh-join
      # test over the pair). `m ? carries` comes first: it answers a container join without forcing that join's
      # functor or witness. `statesPayload` is read through `interface`, which alone utters the payload's protocol
      # name.
      if
        m ? typeMergeRel
        && (
          !(a ? check || a ? admits)
          ||
            a ? typeMergeRel.exact
            && (
              m ? carries
              || (a._checkWitness or null) == (m._checkWitness or null)
              || interface.statesPayload m && (b._checkWitness or null) != (m._checkWitness or null)
            )
        )
        && (
          !(b ? check || b ? admits)
          ||
            b ? typeMergeRel.exact
            && (
              m ? carries
              || (b._checkWitness or null) == (m._checkWitness or null)
              || interface.statesPayload m && (a._checkWitness or null) != (m._checkWitness or null)
            )
        )
        && !(a ? holds)
        && !(b ? holds)
      then
        m
      else
        interface.metWith.core false m [
          a
          b
        ]
    else if interface.sameValue a b then
      interface.sameValue.kept m a b
    else
      interface.metWith.core false m [
        a
        b
      ];
  mergeTypes = mergeTypesBy relationMerge;
  mergeTypesWithin = mergeTypesBy (relationMergeWithin null);

  # The same relation, answering with its REASON rather than with `null` — for a caller that reports
  # rather than dispatches. `redeclareDecl` throws on a failed merge and has to name the pair; where
  # the relation supplied a reason, that reason is better than a name comparison reconstructed at
  # the throw site.
  # ★ THE FOREIGN ARM NAMES THE ONE REFUSAL THE BOUNDARY MAKES ON ITS OWN. `importedMerge` answers
  # `null` for a pair whose structure does not bottom out within its type-walk fuel — the foreign
  # `typeMerge` would abort uncatchably on it — and that `null` is indistinguishable at the throw
  # site from an ordinary "these two names do not merge". Reading the predicate back here is what
  # turns it into a reason an author can act on; the fuel is interpolated from the one binding that
  # states it, so the number lives at a single site.
  #
  # ★ BOTH THROW SITES INHERIT THIS through `declaredPair` below: `redeclareDecl` (the declaration
  # plane) and the freeform selection both report `declaredRefusalText`, which prefers this reason
  # to a bare name pair. It is asked `(later, earlier)`, the deciding operand first. A gen type is unaffected — `mergeTypes` short-circuits on `typeMergeRel` before the
  # boundary is reached, so the first arm still answers for every pair that has a relation.
  # The drop arm comes first: where the relation answers but `mergeTypes` refused a dropped check, the
  # relation itself has no refusal to report, so this names the merged type and whose check it lost.
  # Whose is said by POSITION in the pair the reason names, not as "later"/"earlier": inside a
  # container the pair arrives in whichever order the deciding relation asked it, and `declaredPair`'s
  # veto asks the earlier operand's relation first.
  mergeTypesReasonBy =
    within: a: b:
    let
      m = (if within then relationMergeWithin null else relationMerge) a b;
      dA = m != null && dropsWrappedCheck m a;
      dB = m != null && dropsWrappedCheck m b;
    in
    if (dA || dB) && !(interface.sameValue a b) then
      "`${interface.nameOf a}' and `${interface.nameOf b}', which merge to `${interface.nameOf m}', a type that drops the `check' a wrapper added to ${
        if dA && dB then
          "both"
        else if dA then
          "the first"
        else
          "the second"
      }"
    else if
      a ? typeMergeRel && (within || interface.importedDecidable a && interface.importedDecidable b)
    then
      (a.typeMergeRel b).refused or null
    else if !(interface.importedDecidable a) || !(interface.importedDecidable b) then
      "`${interface.nameOf a}' and `${interface.nameOf b}', whose structure does not bottom out within the boundary's type-walk fuel (${toString interface.importedTypeWalkFuel})"
    else
      interface.importedMergeReason a b;
  mergeTypesReason = mergeTypesReasonBy false;
  mergeTypesReasonWithin = mergeTypesReasonBy true;

  # ── the declared-type LIST: how N declarations of one option (or N freeform winners) merge ──
  bandedLeaves =
    rewrites: earlier: later:
    let
      # the pre-flight, asked once for both the veto and the merge (`relationMerge` above)
      decidable = interface.importedDecidable earlier && interface.importedDecidable later;
      # a step owing a debt hands it to a gen container relation, which meets its role pair with it (`rolesMet`): a gen
      # partner's, and an element container's foreign partner's (`relationMergeWithin` above)
      veto =
        if
          earlier ? typeMergeRel
          && decidable
          && !(later ? wraps && interface.wrapsKeyOf later earlier)
          # the key agreement: the hold over a retained earlier relation exists only where gen's decider keys the partner
          # by type name and nixpkgs' by functor name (`interface.foreignRel`); where the earlier operand's retained
          # relation keys it as its own type name (`interface.retainsOwnKey`) before a gen-native type, both deciders read
          # one key, so the veto is not asked and the author's relation is not applied. Spelled in the condition, not
          # bound, so a step allocates nothing for it.
          && !(
            earlier ? retainedRelation
            && later ? typeMergeRel
            && !(later ? retainedRelation)
            && interface.retainsOwnKey earlier
          )
        then
          (
            if
              rewrites != null
              && rewrites ? band
              && earlier ? typeMergeRel.rewrites
              && isAttrs later
              && (later ? carries || earlier ? carries.element)
            then
              earlier.typeMergeRel.rewrites rewrites later
            else
              earlier.typeMergeRel later
          )
        else
          { };
      # read only where the veto did not end the step, so a refusal seen here is one that defers
      m =
        if !decidable then
          null
        else if veto ? refused then
          (
            let
              tried = builtins.tryEval (
                if rewrites == null then
                  mergeTypesWithin later earlier
                else
                  # a step owing a met accumulator's debt: the relation's answer met with the step's thread, unless the
                  # relation met it already (`replaced`)
                  (
                    let
                      x = relationMergeWithin rewrites later earlier;
                    in
                    if x == null then
                      null
                    else if x ? replaced then
                      x.replaced
                    else
                      interface.metWith.metWith rewrites false x rewrites.xs
                  )
              );
            in
            if tried.success then tried.value else null
          )
        else if rewrites == null then
          mergeTypesWithin later earlier
        else
          (
            let
              x = relationMergeWithin rewrites later earlier;
            in
            if x == null then
              null
            else if x ? replaced then
              x.replaced
            else
              interface.metWith.metWith rewrites false x rewrites.xs
          );
    in
    if veto.meets or false then
      {
        # met as `relationMergeWithin` meets a `meets` answer: a roleless join at the top alone
        merged =
          let
            r = veto.merged;
          in
          # a join taken past the witness (`holds`) is met holding each operand's fold; the word is spelled per
          # call, so a meet that does not hold allocates nothing for it
          if veto.holds or false then
            interface.metWith.metWith rewrites "holds"
              (
                if !(interface.statesPayload r) && !(r ? carries.element) && !(r ? carries.alternatives) then
                  r
                else
                  rolesMet rewrites r earlier later
              )
              (
                if rewrites == null then
                  [
                    earlier
                    later
                  ]
                else
                  rewrites.xs
              )
          else if !(interface.statesPayload r) && !(r ? carries.element) && !(r ? carries.alternatives) then
            interface.metWith.metWith rewrites true r (
              if rewrites == null then
                [
                  earlier
                  later
                ]
              else
                rewrites.xs
            )
          else
            interface.metWith.metWith rewrites true
              (
                if
                  (veto.rolesMet or false)
                  && (
                    rewrites == null
                    ||
                      rewrites != null
                      && rewrites ? band
                      && earlier ? typeMergeRel.rewrites
                      && isAttrs later
                      && (later ? carries || earlier ? carries.element)
                  )
                then
                  r
                else
                  rolesMet rewrites r earlier later
              )
              (
                if rewrites == null then
                  [
                    earlier
                    later
                  ]
                else
                  rewrites.xs
              );
      }
    else if veto ? refused && (veto.vetoes or true) then
      {
        inherit (veto) refused;
        inherit earlier later;
      }
    else if m == null then
      {
        refused = veto.refused or (mergeTypesReason later earlier);
        inherit earlier later;
      }
    else
      { merged = m; };
  # nixpkgs `fixupOptionType`: the merged type rebuilt over the AUTHORED concatenation of every
  # declaration's own module set, replacing whatever module list the join's `binOp` built, or, where that
  # concatenation is empty, the join kept as it is (nixpkgs d17afff), and
  # restricted by every check a declaration states that the rebuild cannot carry, at every depth
  # (`interface.carriedAtDepth`): nixpkgs' rebuild erases them, gen's enforces them. A type
  # that states no module set (a leaf, `either`, `oneOf`) is returned as is. Lives on the
  # declaration plane and in `mergeTypeDefs`, not in `mergeDeclaredTypes`, because only those readers
  # hold each type's declaring file; nixpkgs' `optionType.merge` rebuilds the freeform type and an
  # `optionType` option of two or more definitions the same way. Each module is handed on located at its
  # declaring file (`setDefaultModuleLocation`), as nixpkgs' `mergeOptionDecls` hands `opt.options`:
  # a foreign `substSubModules` may destructure that shape (`attrTag`'s takes `{ _file, imports }`).
  fixupModuleSets =
    r:
    let
      sub = interface.importedSubstructure r.upTo.merged;
      own =
        s:
        let
          m = interface.sameValue.modules s.decl.type;
        in
        if m == null then [ ] else map (setDefaultModuleLocation s.file) m;
    in
    # a type whose carried substructure states no module set states none (`sameValue.modules`), so it is asked first
    if sub.modules == null || interface.sameValue.modules r.upTo.merged == null then
      r.upTo.merged
    else
      let
        ms = concatMap own r.prior;
      in
      # nixpkgs' `fixupOptionType` keeps the merged type as it is where the declarations state no module set
      # (`opt.options == [ ]`, nixpkgs d17afff): it is the join of the copies' functors, mounting the sets they carry,
      # earlier declaration first
      interface.carriedAtDepth true r.declaredTypes (if ms == [ ] then r.upTo.merged else sub.rebuild ms);
  # The list, in AUTHORED order; stops at the first refusing step. A one-element list is itself.
  #
  # ★ THE ACCUMULATOR'S DEBT IS THE FOLD'S, NOT THE RECORD'S. A met record
  # this fold built (`met`) answers for the declarations folded so far, never for its carrier's own check: nixpkgs' next
  # step asks the carrier's relation and drops a check no declaration made (ADR-0039 THE MEET owes DECLARED checks). So
  # the next step asks the carrier (`__meetJoin`) and owes every declaration folded so far (`checkedTypes`, one per value), the
  # earlier one included. Only the fold knows a record's ROLE: a met record DECLARED (`type = options.x.type`) is a declaration,
  # owed whole by its own check, and keeps its own relation. Each folded declaration is owed relative to its own parameters,
  # its form fixed at its own step (`interface.metWith.anything.seen`), and is owed by its check alone; a step over a held accumulator
  # holds its earlier operand and the accumulator itself, the pair a step with no debt holds (`answers`).
  mergeDeclaredTypes =
    let
      #
      # nixpkgs' `mergeOptionDecls` folds `res.type.typeMerge opt.options.type.functor` over a
      # declaration list `evalModules` has REVERSED, so the accumulated type is seeded from the LAST
      # declaration and decides against each earlier one: [a,b,c] = (c ⊳ b) ⊳ a. `⊳` is not
      # associative, so the bracketing is part of the answer, not a presentation choice: a left fold
      # (a ⊳ b) ⊳ c, or pairwise-correct operands under a left fold, c ⊳ (b ⊳ a), each disagree with
      # nixpkgs from three declarations up. Both planes read the list through `mergeDeclaredTypes`.
      #
      # `declaredPair earlier later` is ONE fold step, and it answers
      # `{ merged = <type>; }` or `{ refused = <reason-or-null>; earlier; later; }`:
      #   · VETO FIRST — an earlier gen-native relation (`typeMergeRel`) that refuses the later operand
      #     is the answer, in that relation's own words. No later relation overrules it. EXCEPT a refusal
      #     stated `vetoes = false`: the relation's answer AS THE DECIDER, mirroring what its nixpkgs twin's
      #     relation answers in the order where the twin decides — the leaf relation's payload refusal, and
      #     a refusal of a FOREIGN partner (raw, or stating its author's relation, `retainedRelation`) by
      #     the leaf relation (`lib/types.nix` `nullaryRel`) or by a stated foreign relation
      #     (`interface.foreignRel`). A refusal of a gen-native later operand still vetoes, except where the
      #     earlier operand states its author's relation over one nullary functor named as its own type name
      #     (the key agreement, below): there gen's decider and nixpkgs' read one key, so the veto is not asked.
      #     Elsewhere the veto over a gen-native later operand is a hold, not a law (README "Redeclaring an
      #     option"), and the earlier operand IS asked, which nixpkgs never does. On a `vetoes = false` refusal
      #     and on a key-agreeing pair the step does as nixpkgs does: the later operand decides, and the refusal
      #     only names the pair where that relation
      #     gives no join (a foreign relation's assert included, taken through `tryEval` on this path
      #     alone, as `interface.joinInRebuiltPartner` takes one). A partner relation's own `throw` is
      #     caught the same way, so it is reported in gen's words and the partner's are lost; an `abort`
      #     is not caught and surfaces unchanged.
      #   · otherwise the LATER operand decides, `mergeTypes later earlier`, which is nixpkgs'
      #     `later.typeMerge earlier.functor` on a foreign pair.
      # Because the step is asked of the ACCUMULATED later type, a gen relation is asked about the type
      # the later declarations jointly became, never about a declaration a later relation has already
      # merged away. Where this departs from nixpkgs it departs by REFUSING — where a step's gen relation
      # refuses, or where a foreign join drops a name an operand states (`interface.joinRenames`) — or,
      # for a foreign pair that is one shared value, by keeping it: README "Known byte-mode boundaries
      # (deliberate)".
      # the step with no thread, applied once (owner, 2026-10-30, D.4: the null step's per-step env equals main's on Lix, at
      # one load thunk)
      declaredPair = bandedLeaves null;
      mergeDeclaredTypes =
        ts:
        let
          n = length ts;
          # the fold's met-step machinery, thunked only by a fold whose step builds a met record
          library = rec {
            # one role down, a step thread's thread (`rolesMet`, and a gen container relation's element meet, `lib/types.nix`),
            # and the meet of one role pair with it, carried by the thread: a fold that never meets binds neither
            readers =
              rewrites: functorRecord: f:
              if rewrites == null then
                null
              else if !(rewrites ? band) then
                interface.metWith.anything.functorRecord rewrites f
              else
                let
                  importLeaf = functorRecord rewrites.band;
                  own = builtins.concatMap (
                    d:
                    let
                      x = f d;
                    in
                    if x == null then [ ] else [ x ]
                  ) rewrites.own;
                in
                {
                  band = importLeaf;
                  bNames = importLeaf.node;
                  inherit (rewrites) readers exports;
                  inherit own;
                  keys = map keyOf own;
                  xs = importLeaf.node.all ++ own;
                };
            # a step thread's meet of one role pair (`mkMerge` the role thread): the relation's answer met with the thread once, unless
            # the relation met it (`replaced`); the one descent a gen container relation's element meet takes under a debt
            exports =
              mkMerge: a: b:
              let
                x = relationMergeWithin mkMerge a b;
              in
              if x == null then
                null
              else if x ? replaced then
                x.replaced
              else
                interface.metWith.metWith mkMerge false x mkMerge.xs;
            keyOf = x: interface.closuresFirst [ x ] x;
            # each declaration's one-value key (`closuresFirst`, as `metWith`'s one-value test reads it), read only by a met
            # step and shared by every step that reads it
            ks = map keyOf ts;
            # a debt extended by the declaration at `j`, owed as `d` (its own-step form, ADR-0039 THE MEET: a declaration's
            # relativisation to its own parameters is the step's where it meets), one per value (`ks`, the declarations' keys),
            # in folding order; a later step owes them as they are (`rewrites.ds`, `interface.metWith.metWith`)
            # THE DEBT AT EVERY ROLE: beside the forms (`ds`) and the declarations' keys (`ks`), a tree (`bNames`) whose node at the
            # top and at each role down (`el`, each `priorityBand`) is an owed set (`interface.metWith.anything.elemsOf`): the forms owed
            # there, each declaration added once, in the form its own step's meet owes it at that node (relativised against that
            # step's join there where the join widens its tree, `interface.metWith.anything.seen`; where the join is its own tree,
            # pending, relativised once by the first later join that widens it: ADR-0039 THE MEET, "relativised once, at the join
            # that widens it"). A step owes each node's set as one operand: it pays one extension per node it descends,
            # never the debt re-read per step and per role (`d` the form at the top, `completedLeaves` the step's join)
            defineEmbedded =
              o: j: raw: completedLeaves:
              let
                link = builtins.elemAt ks j;
                so = interface.metWith.anything.shapeOf interface.importedTypeWalkFuel raw;
                # the declaration's tree compared with the step's join's ONCE: its own-step form here (`seen`'s test, read off
                # it) and at every node down the debt tree (`structuring`); a tree stating no parameter at any node is relativised
                # at none (`false`), so it builds no comparison
                deep =
                  if interface.metWith.anything.stated so then
                    interface.metWith.anything.pair so (
                      interface.metWith.anything.shapeOf interface.importedTypeWalkFuel completedLeaves
                    )
                  else
                    false;
                d =
                  if deep != false && deep.holds && !deep.same then
                    interface.metWith.anything.witnessedCheck completedLeaves raw
                  else
                    raw;
              in
              if builtins.elem link o.ks then
                o
              else
                {
                  ds = o.ds ++ [ d ];
                  ks = o.ks ++ [ link ];
                  bNames = structuring o.bNames d raw completedLeaves link deep;
                };
            # the empty debt tree, every node empty, built as deep as a step descends
            inlineOwn = {
              node = interface.metWith.anything.scopeDefect;
              el = inlineOwn;
              priorityBand = [
                inlineOwn
                inlineOwn
              ];
            };
            # the tree `t` extended by the declaration `raw`, owed as `x` at this node, over the step's join `completedLeaves` there
            # (`deep`: `raw`'s tree compared with `completedLeaves`' at this node, `interface.metWith.anything.node`; `null` walks;
            # `false`: no node of `raw`'s tree states a parameter, so none is relativised)
            structuring =
              t: x: raw: completedLeaves: defaultOrderPriority: deep:
              let
                protocolNames = y: if y == null then null else y.__meetJoin or y;
                markShared =
                  importLeaf: mergeConfigAttrs: lintLib: allow:
                  if mergeConfigAttrs == null then
                    importLeaf
                  else
                    let
                      # the role's comparison read off this node's; where none is read there (a role that is not its payload
                      # element), its own trees compared once, and read node by node below it
                      c =
                        let
                          c0 = interface.metWith.anything.nodeAt completedLeaves deep allow raw;
                        in
                        if lintLib != null && c0 == null then
                          interface.metWith.anything.pair (interface.metWith.anything.shapeOf interface.importedTypeWalkFuel mergeConfigAttrs) (
                            interface.metWith.anything.shapeOf interface.importedTypeWalkFuel lintLib
                          )
                        else
                          c0;
                    in
                    structuring importLeaf (
                      if lintLib == null then
                        mergeConfigAttrs
                      else
                        interface.metWith.anything.seen c lintLib mergeConfigAttrs
                    ) mergeConfigAttrs lintLib (keyOf mergeConfigAttrs) c;
                re = interface.carriedAt "element" raw;
                ra = interface.carriedAt "alternatives" raw;
                completeParametric =
                  if completedLeaves == null then null else interface.carriedAt "alternatives" completedLeaves;
              in
              {
                node = interface.metWith.anything.elemsOf t.node x raw defaultOrderPriority deep completedLeaves;
                el = markShared t.el re (
                  if completedLeaves == null then
                    null
                  else
                    protocolNames (interface.carriedAt "element" completedLeaves)
                ) 0;
                priorityBand = builtins.genList (
                  allow:
                  markShared (builtins.elemAt t.priorityBand allow)
                    (if ra == null then null else builtins.elemAt ra allow)
                    (
                      if completeParametric == null then
                        null
                      else
                        protocolNames (builtins.elemAt completeParametric allow)
                    )
                    allow
                ) 2;
              };
            # the empty debt
            completeType = {
              ds = [ ];
              ks = [ ];
              bNames = inlineOwn;
            };
            # the debt behind the first step that meets: every declaration from index `i` to the last, one per value, each in
            # the form that step's meet (join `j`) owes it. None was owed at its own step (each step since built
            # no met record), so each meets here, carried by this step's later operand
            elemsOf =
              i: j:
              builtins.foldl' (o: x: defineEmbedded o x (builtins.elemAt ts x) j) completeType (
                builtins.genList (x: n - 1 - x) (n - i)
              );
            # step `i`'s record `r`, over operands `earlier` and `later`, behind the debt `checkedScope` (a
            # met accumulator's, or `elemsOf`'s, read against this step's join):
            # `r` itself where the step built no met record (the next step owes nothing), else `{ merged; checkedTypes; sealed }`,
            # the debt extended by this step's earlier in the form this step's meet owed it (`interface.metWith.anything.seen`)
            spelledRead =
              r: i: later: checkedScope:
              let
                t = r.merged;
                earlier = builtins.elemAt ts i;
                k = builtins.elemAt ks i;
                pb = keyOf later;
                structured = earlier ? __meetJoin || later ? __meetJoin;
                # a met record is built by this step where it is neither operand (an operand that is one is a declaration)
                ctorOf = x: x ? __meetJoin && (!structured || keyOf x != k && keyOf x != pb);
              in
              if !(ctorOf t) then
                r
              else
                let
                  j = t.__meetJoin or t;
                  checkedTypes = defineEmbedded (
                    if builtins.isFunction checkedScope then checkedScope j else checkedScope
                  ) i earlier j;
                  # the step's carrier under every meet it built (a relation's meet, then the step's own), and at each
                  # role the carrier's own met role likewise: a foreign relation asked of the carrier asks its roles'
                  # exported `typeMerge`, which would meet them again. A role that is a declaration's own role is kept
                  # (`declaredAt`), at `element` and at either `alternatives` member. A step that built no met record
                  # (above) leaves the next step owing nothing, so a role it met keeps its meet: unwound there, that
                  # role's declared checks would be owed by nobody
                  inline = x: if ctorOf x then inline x.__meetJoin else x;
                  # a role is a declaration's own where its record is one of the debt's at that role (`unapplicable`)
                  declaredAt = node: x: builtins.elem (keyOf x) node.unapplicable;
                  u = inline t;
                  e = interface.carriedAt "element" u;
                  al = interface.carriedAt "alternatives" u;
                  re =
                    if e != null && e ? __meetJoin && !(declaredAt checkedTypes.bNames.el.node e) then
                      interface.rebuiltOverAt "element" (inline e) u
                    else
                      null;
                in
                {
                  merged = t;
                  inherit checkedTypes;
                  sealed =
                    if re != null then
                      re
                    else if al != null && builtins.any (y: y ? __meetJoin) al then
                      (
                        let
                          fieldList = builtins.genList (
                            allow:
                            let
                              y = builtins.elemAt al allow;
                            in
                            if
                              y ? __meetJoin && !(declaredAt (builtins.elemAt checkedTypes.bNames.priorityBand allow).node y)
                            then
                              inline y
                            else
                              y
                          ) 2;
                          x = interface.rebuiltOverAt "alternatives" fieldList u;
                        in
                        if x == null then u else x
                      )
                    else
                      u;
                };
            # the step over a met accumulator: asks its carrier and owes its debt and this step's earlier; the last step's
            # record is not read for a met one
            readPair =
              acc: i:
              let
                earlier = builtins.elemAt ts i;
                # this step owes its earlier as this step's meet relativises it, and the debt as owed at each one's own step
                own = if builtins.elem (builtins.elemAt ks i) acc.checkedTypes.ks then [ ] else [ earlier ];
                xs = acc.checkedTypes.ds ++ own;
                r = bandedLeaves (
                  {
                    inherit xs own;
                    # `own`'s one-value keys, the fold's memo
                    keys = if own == [ ] then [ ] else [ (builtins.elemAt ks i) ];
                    inherit (acc.checkedTypes) ds;
                    # the role thread and its meet, for a gen container relation's element meet (`lib/types.nix`)
                    inherit readers exports;
                    band = acc.checkedTypes.bNames;
                    bNames = acc.checkedTypes.bNames.node;
                  }
                  # a held accumulator: this step holds its earlier and the accumulator's own unchecked fold, as main's step
                  # held them (the debt is owed as a check only)
                  // (
                    if acc.merged ? holds then
                      {
                        answers = [
                          earlier
                          acc.merged
                        ];
                      }
                    else
                      { }
                  )
                ) earlier acc.sealed;
              in
              if i == 0 || r ? refused then r else markShared (spelledRead r i acc.sealed acc.checkedTypes);
            # a record that built no met record yet carries `__meetJoin` passed an operand on: marked, so the next step does
            # not take it for one its step built
            markShared =
              x:
              if x ? checkedTypes || !(x.merged ? __meetJoin) then
                x
              else
                {
                  inherit (x) merged;
                  markShared = true;
                };
          };
          steps = builtins.genList (j: n - 2 - j) (n - 1);
        in
        # No declaration is a met record (the common fold): an accumulator that carries `__meetJoin` was then built by the
        # step before, so that step's record is classified only when this step reads it, and a step that builds none is
        # `declaredPair`'s own answer, as before this fold owed a debt. The step's earlier operand is forced first, as
        # `declaredPair` forces it
        if !(builtins.any (t: t ? __meetJoin) ts) then
          foldl' (
            acc: i:
            if acc ? refused then
              acc
            else if acc ? checkedTypes then
              library.readPair acc i
            else if acc ? markShared then
              let
                r = declaredPair (builtins.elemAt ts i) acc.merged;
              in
              if i == 0 || r ? refused then
                r
              else
                library.markShared (library.spelledRead r i acc.merged (library.elemsOf (i + 1)))
            else if !(acc.merged ? __meetJoin) then
              declaredPair (builtins.elemAt ts i) acc.merged
            else
              # the step before built it, and neither of its operands carried `__meetJoin` (`later`: `declaredPair`'s record
              # states it)
              library.readPair (library.spelledRead acc (i + 1) { } (library.elemsOf (i + 2))) i
          ) { merged = prelude.last ts; } steps
        else
          foldl' (
            acc: i:
            if acc ? refused then
              acc
            else if acc ? checkedTypes then
              library.readPair acc i
            else
              let
                r = declaredPair (builtins.elemAt ts i) acc.merged;
              in
              if i == 0 || r ? refused then
                r
              else
                library.markShared (library.spelledRead r i acc.merged (library.elemsOf (i + 1)))
          ) { merged = prelude.last ts; } steps;
    in
    mergeDeclaredTypes;
  # A relation-supplied reason is that relation's own text and names the DECIDING (later) type
  # first; only the null-reason fallback is spelled here, and it names the pair in authored order,
  # through the library's one total name reader (`interface.nameOf`). Where the two state functor
  # names that differ, those are what a foreign `typeMerge' keyed on, so the fallback names them too
  # (`interface.functorNamesOf`): a derivation keeps its base's type name, and the bare pair would
  # read "`int' and `int'".
  declaredRefusalText =
    d:
    if d.refused != null then
      d.refused
    else
      let
        pair = "`${interface.nameOf d.earlier}' and `${interface.nameOf d.later}'";
        functorNames = interface.functorNamesOf d.earlier d.later;
      in
      if functorNames == null then
        pair
      else
        "${pair}, whose functors are named `${functorNames.first}' and `${functorNames.second}'";

  # Each site keeps its original module index. This identifies the contributor
  # of a shadowed field, even when earlier modules did not declare this option. The original parent set
  # gives unsafeGetAttrPos the authored position. A group rebuilt as a leaf uses its original entry.
  # As in nixpkgs mergeModules' declsByName, zipAttrsWith preserves module order at each key.
  # A node forces only its own level to WHNF. Deeper groups stay lazy.
  # The caller binds the prefix length once, so a lookup walks the relative path without scanning modules.
  # redeclareDecl reads the typed sites and mergeOptionDeclTrees reads their indices on the happy path.
  declaringSitesAt =
    depth: entries:
    let
      # Below a single declaration, every descendant has the same owner.
      single =
        item@{
          idx,
          file,
          decl ? item.options or item.content.options or { },
          ...
        }:
        let
          walk = parent: child: {
            sites =
              if (child._type or null) == "option" then
                [
                  {
                    inherit idx file parent;
                    decl = child;
                  }
                ]
              else
                [ ];
            under =
              if isAttrs child && (child._type or null) != "option" then mapAttrs (_: walk child) child else { };
          };
        in
        if isAttrs decl && (decl._type or null) != "option" then mapAttrs (_: walk decl) decl else { };
      # Check nesting against the typed leaves once and rebuild only the group sites.
      rebuild =
        xs: ls:
        let
          leaves = map (x: x.decl) ls;
          rebuild = interface.importedGroupRebuild (prelude.last leaves).type;
        in
        if nestedGroupDecls null leaves == null then
          ls
        else
          map (
            x:
            if x ? parent || (!(x ? e) && isOptLeaf x.decl) then
              x
            else
              (x.e or x)
              // {
                inherit depth;
                decl = {
                  _type = "option";
                  type = rebuild [ { options = x.decl; } ];
                };
              }
          ) xs;
      sites =
        xs:
        let
          ls = filter (x: (x.decl._type or null) == "option") xs;
        in
        if ls == [ ] || length ls == length xs then ls else rebuild xs ls;
      # Share the child mapper across levels instead of allocating one per group.
      children =
        {
          e ? null,
          decl,
          ...
        }:
        if isAttrs decl && (decl._type or null) != "option" then
          mapAttrs (
            _: child:
            if (child._type or null) == "option" then
              e
              // {
                parent = decl;
                decl = child;
              }
            else
              {
                inherit e;
                decl = child;
              }
          ) decl
        else
          { };
      node = xs: {
        # One zip per level. Only leaves carry the parent set, so shared groups stay compact.
        sites =
          if length xs == 1 then
            if (head xs) ? parent then xs else [ ]
          else
            let
              ls = filter (x: x ? parent) xs;
            in
            if ls == [ ] || length ls == length xs then ls else rebuild xs ls;
        under = builtins.zipAttrsWith (_: node) (
          map children xs

        );
      };
      # `lk` walked by index from `depth`: no `drop` copy of the loc per query, no `tail` copy per step
      at =
        n: lk: i:
        if i == length lk then
          n.sites
        else if n.under ? ${builtins.elemAt lk i} then
          at n.under.${builtins.elemAt lk i} lk (i + 1)
        else
          [ ];
    in
    {
      # past the end (`drop`'s empty arm) decided once per query, so the walk's end test is `==`, which is evaluated
      # in place, where a comparison's operand is a thunk per step
      __functor =
        self: lk:
        if depth < length lk then
          at self lk depth
        else
          sites (
            map (
              e@{ idx, file, ... }:
              {
                inherit idx file;
                decl = e.options or e.content.options or { };
              }
            ) entries
          );
      # the trie's node at the loc of length `depth`: a reader already descending the tree key by key (the served and
      # stamped trees) carries the node down with the key and reads a leaf's `sites` there, so no leaf walks from here
      under =
        if length entries == 1 then
          single (head entries)
        else
          builtins.zipAttrsWith (_: node) (
            map (
              e@{
                options ? e.content.options or { },
                ...
              }:
              if isAttrs options && (options._type or null) != "option" then
                mapAttrs (
                  _: child:
                  if (child._type or null) == "option" then
                    e
                    // {
                      parent = options;
                      decl = child;
                    }
                  else
                    {
                      inherit e;
                      decl = child;
                    }
                ) options
              else
                { }
            ) entries
          );
      # an evaluation whose options ONE module declares: the trie is that module's tree, so the first typed site's
      # file is read off the tree, the trie never built (the mount's label, `homedRootFixed`)
      # only body tries reach it: it reads `e.options` bare, which the served and stamped trees' entries do not state
      file =
        let
          declaring = filter (e: isAttrs e.options && !(isOptLeaf e.options) && e.options != { }) entries;
          go =
            o: path:
            if path == [ ] then
              isOptLeaf o && o ? type
            else
              isAttrs o && !(isOptLeaf o) && o ? ${head path} && go o.${head path} (tail path);
        in
        if length declaring == 1 then
          lk: if go (head declaring).options (drop depth lk) then (head declaring).file else null
        else
          null;
    };

  # redeclareDecl — the ENGINE's answer when one option loc is declared by two modules.
  #
  # A DECLARATION MERGE CONSULTS THE TYPE ALGEBRA THE LIBRARY ALREADY SHIPS. When both declarations
  # carry a `type`, the merged declaration's type is `mergeDeclaredTypes`' answer about EVERY typed
  # declaration of the loc, bracketed as nixpkgs brackets it (see `declaredPair`); a refusal is a
  # NAMED REFUSAL carrying the option path and the declaring files. This is
  # the one place on the declaration path that did not consult the protocol, and the measured cost
  # was a record disagreeing with itself: one declaration's descriptor surviving beside the OTHER's
  # type, no error and no warning. Routing here is why that is no longer expressible — the only way
  # a merged declaration acquires a type is through a merge that must return one. The predicate is
  # not invented here: it ships as the advisory lint kind `type-merge` (lib/lint.nix), whose own
  # finding text is a standing admission that the library knew the answer and declined to give it.
  #
  # TWO DECLARATIONS BOTH STATING `default`, `example`, `description` OR `apply` ARE REFUSED, as
  # nixpkgs' `mergeOptionDecls` refuses them (`bothHave`), by presence and ahead of the type decision.
  # The other non-type fields (`visible`, `readOnly`, `defaultText`, …) stay right-biased, and the
  # ground is ADR-0029: positional authority is the substrate's, and this fold is an ORDERED fold over
  # the authored module order — a later declaration is a later contribution, not a stronger one.
  # gen-schema's ref-binding modules are the deliberate consumer of a field stated on one side: a
  # module layering `apply` onto an earlier typed leaf states none of the four the earlier one does.
  #
  # AN ORDERED BIAS IS A RULE ONLY WHILE THE LOSER STAYS REACHABLE. Bracha & Cook 1990 keep the
  # overridden parent behind `super`; Leijen 2005's scoped labels retain a shadowed field "both in
  # the value and in the type", against free extension where "the previous value is overwritten,
  # after which it is no longer accessible". So a merge that actually shadows a field records what
  # it shadowed, oldest first, under `overridden` — the declaration stratum's provenance, beside the
  # definition stratum's on the result.
  #
  # BOUNDARY, stated because the rule does not reach it: a field whose value is REFLECTED INTO AN
  # IDENTITY is not made safe here. Those sit under ADR-0016's option-set-closure precondition, and
  # enforcing it belongs to the minting spec, not to this engine. What this guarantees is narrower:
  # the merged record's TYPE is the algebra's answer about every typed declaration, never one of
  # them picked in silence.
  #
  # THE TYPE IS DECIDED ONCE, AT THE LAST TYPED DECLARATION. The record fold is left and binary
  # (ADR-0029) and `⊳` is not associative, so the fold cannot compute (c ⊳ b) ⊳ a step by step.
  # The loc's typed sites and the index of the last of them are read from `sitesAt` once per loc, and
  # each step is told its position `j` in the loc's declaration list; the step with no typed site
  # after it (`modIndex >= lastTypedIdx`) decides, and only there does a refusal throw. An earlier step's `type` is
  # the prefix's answer — lazy, so `overridden[].declaration.type` keeps its meaning of "the
  # accumulated earlier declaration" — and a prefix that does not merge on its own reads as a named
  # throw if forced, since a later declaration may still merge the whole list (with `B = attrsOf
  # int`, `fo` a `B` whose functor is renamed and `Fk` a `B` whose relation admits any partner,
  # `[fo, B, Fk]` merges to `attrsOf` on both engines). A later UNTYPED site does not defer the
  # decision.
  # The shadow chain `redeclareDecl` threads, as the published oldest-first list: one
  # `genericClosure` walk back along `prev` (each node's `key` is its depth), reversed once. The
  # functional queue: a `++` per step would copy every earlier entry, quadratic in bytes when forced.
  redeclareDecl =
    let
      shadowChainList =
        c:
        map (n: n.entry) (
          reverse (
            builtins.genericClosure {
              startSet = [ c ];
              operator = n: if n.prev == null then [ ] else [ n.prev ];
            }
          )
        );
      redeclareDecl =
        sitesAt: lk:
        let
          sites = sitesAt lk;
          # the loc's typed sites and the index of the last of them, bound ONCE per loc: the step function
          # below is applied to the loc's whole declaration list, so a scan of `sites` inside it would run
          # once per declaring module
          typed = filter (s: s.decl ? type) sites;
          lastTypedIdx = if typed == [ ] then -1 else (prelude.last typed).idx;
          # the declared-type list through module index `i`: every typed site at or before it, and the
          # list's answer. Bound once per loc and applied per step, so a step that is not the last typed
          # one allocates the one `type` thunk that reads it, and nothing else.
          through =
            i:
            let
              prior = filter (s: s.idx <= i) typed;
              declaredTypes = map (s: s.decl.type) prior;
            in
            {
              inherit prior declaredTypes;
              upTo = mergeDeclaredTypes declaredTypes;
            };
          typeOf =
            r:
            if r.upTo ? merged then
              fixupModuleSets r
            else
              throw "gen-merge: option `${showOption lk}': the declarations through the one in ${(prelude.last r.prior).file} do not merge on their own (${declaredRefusalText r.upTo}); a later declaration decides them";
          step =
            j: av: bv:
            let
              modIndex = (prelude.elemAt sites j).idx;
              merged = av // bv;
              # PRESENCE, never value equality: deciding "did B restate this field" by comparison would
              # force declaration values nothing has asked for. `_type` is the metadata every option record
              # carries — identical by construction, so never a shadow.
              shadowed = filter (k: k != "_type" && bv ? ${k}) (attrNames av);
              # `av` is an ACCUMULATION of every earlier module that declared `lk`, and `file` names the one
              # that most recently contributed to it — the last declaring site before this merge. It is NOT
              # "the file that declared every field in the record": a module that only ADDS a field shadows
              # nothing and records no entry, yet its contribution is what a later module goes on to shadow,
              # and that entry must name IT rather than whoever declared the option first. Indexing the site
              # list by how many entries have accumulated says otherwise and is wrong for exactly that shape
              # — shadow events and declaring modules are different counts. `<unknown-file>` where there is
              # no earlier site (a decl tree assembled outside the module fold), never a guess. It is also
              # the label an anonymous declaring module carries (nixpkgs' `unknownModule`), so the entry does
              # not tell "no earlier site" from "an anonymous module declared it"; nothing compares it.
              #
              # `overridden` appears ONLY where a declaration really was shadowed: a layering module that
              # merely ADDS fields leaves the record exactly what the plain union produced. An intermediate
              # step's `overridden` is a chain node (`shadowChainList`), cons-ed in constant space; nothing
              # observes it, since each entry's `declaration` drops the field and only the next step reads
              # it. The last step (`j + 1 == length sites`, the alignment `elemAt sites j` already rests on)
              # publishes the list, oldest first.
              chain =
                let
                  c = {
                    key = (av.overridden.key or 0) + 1;
                    entry = {
                      file = if j == 0 then "<unknown-file>" else (prelude.elemAt sites (j - 1)).file;
                      declaration = builtins.removeAttrs av [ "overridden" ];
                    };
                    prev = av.overridden or null;
                  };
                in
                if j + 1 == length sites then shadowChainList c else c;
              kept =
                if shadowed == [ ] then
                  if av ? overridden && j + 1 == length sites then
                    merged // { overridden = shadowChainList av.overridden; }
                  else
                    merged
                else
                  merged // { overridden = chain; };
            in
            # nixpkgs' `mergeOptionDecls` guard (`bothHave`), ahead of the type decision as there: two
            # declarations both stating `default`, `example`, `description` or `apply` are refused, by
            # PRESENCE. `av` is the accumulation, so the pair need not be adjacent.
            if
              av ? default && bv ? default
              || av ? example && bv ? example
              || av ? description && bv ? description
              || av ? apply && bv ? apply
            then
              let
                k = head (
                  filter (k: av ? ${k} && bv ? ${k}) [
                    "default"
                    "example"
                    "description"
                    "apply"
                  ]
                );
                earlier = filter (s: s.idx < modIndex && s.decl ? ${k}) sites;
              in
              throw "gen-merge: The option `${showOption lk}' in `${
                if earlier == [ ] then "<unknown-file>" else (head earlier).file
              }' is already declared in `${(prelude.elemAt sites j).file}': both declarations state `${k}'"
            # A step whose two operands both carry a `type` shadows `type`, so it records a shadow by
            # construction: its record is the union, the chain and the type, built in one `//`.
            else if !((av ? type) && (bv ? type)) then
              kept
            # the LAST typed declaration decides the whole list; an earlier step's prefix is provisional
            else if modIndex >= lastTypedIdx then
              let
                r = through modIndex;
              in
              if r.upTo ? refused then
                throw (
                  # The stock surface words it as nixpkgs' `mergeOptionDecls`, which folds the declarations last module
                  # first, each into the later ones' type, and refuses at the first that does not merge: the
                  # declaration opening the shortest refusing suffix, against every later declaration, latest first.
                  if stockSurface then
                    let
                      at = head (
                        filter (s: mergeDeclaredTypes (map (t: t.decl.type) (filter (t: t.idx >= s.idx) typed)) ? refused) (
                          reverse typed
                        )
                      );
                    in
                    "gen-merge: The option `${showOption lk}' in `${at.file}' is already declared in ${
                      concatStringsSep " and " (map (s: "`${s.file}'") (reverse (filter (s: s.idx > at.idx) sites)))
                    }."
                  else
                    "gen-merge: option `${showOption lk}' is declared with types that do not merge (${declaredRefusalText r.upTo}); declared in ${
                      concatStringsSep ", " (map (s: s.file) sites)
                    }"
                )
              else
                merged
                // {
                  overridden = chain;
                  type = typeOf r;
                }
            else
              merged
              // {
                overridden = chain;
                type = typeOf (through modIndex);
              };
        in
        # the leaf's k declarations, folded from the left as the binary fold does, each step forced to
        # WHNF as it is made (a lazy accumulator would be forced from the outside, to depth k); `j` is the
        # position of the step's later operand in the loc's list
        ys:
        if ((head ys)._type or null) != "option" then
          prelude.last ys
        else
          (foldl' (
            acc: j:
            let
              v = step j acc.v (prelude.elemAt ys j);
            in
            builtins.seq v { inherit v; }
          ) { v = head ys; } (prelude.genList (j: j + 1) (length ys - 1))).v;
    in
    redeclareDecl;

  # mergeOptionDecls — combine two option-decl TREES (nixpkgs mergeModules' descent, byte-mode).
  # This is what lets `options.a.b.c = mkOption {…}` build a NESTED tree rather than the old
  # single-level view:
  #   leaf ∪ leaf  = `onRedeclare` — see below;
  #   group ∪ group = RECURSE (a second module's `options.a.b.d` merges beside `options.a.b.c`);
  #   leaf ⁄ group at the same path = `nestedGroupDecls`: under leaves typed `submodule` each group
  #                  is one more declaration of the leaf; under any other leaf a refusal naming the
  #                  type (nixpkgs likewise refuses to make it the parent of sub-options) — never a
  #                  silent `//`-merge.
  # `onRedeclare lk av bv` is a REQUIRED formal, not a defaulted hook: the tree walk knows the shape
  # of a redeclaration and nothing about what it means, and the two callers genuinely disagree. The
  # engine passes `redeclareDecl`; the portable-subset lint passes the plain field-union, because a
  # lint that ABORTED on the redeclaration it exists to report could never report it. Making the
  # caller state it keeps that divergence one legible argument rather than a fork of the descent.
  # nixpkgs' `optionTreeToOption` sugar, raw options declared beneath a `submodule`-typed leaf, is
  # that construction: the converted group reaches `onRedeclare` as a leaf redeclaration does.
  mergeOptionDecls =
    onRedeclare: loc: a: b:
    a
    // mapAttrs (
      k: bv:
      let
        lk = loc ++ [ k ];
      in
      if a ? ${k} then
        let
          av = a.${k};
          aLeaf = isOptLeaf av;
          bLeaf = isOptLeaf bv;
        in
        if aLeaf && bLeaf then
          onRedeclare lk av bv
        else if (!aLeaf) && (!bLeaf) then
          mergeOptionDecls onRedeclare lk av bv
        else
          let
            cs = nestedGroupDecls lk [
              av
              bv
            ];
          in
          onRedeclare lk (head cs) (prelude.last cs)
      else
        bv
    ) b;

  # mergeOptionDeclTrees — the engine's declaration fold: `mergeOptionDecls`' answer over a whole
  # LIST of trees (the declaring entries' `options`, in entry order), grouped once per level
  # with `zipAttrsWith`, so no step copies a growing accumulator (a `//` fold copies it once per
  # module). A key declared once is that declaration; a group recurses; a leaf/group mix is
  # `onRedeclare` over the binary fold's `nestedGroupDecls` answer; a leaf declared k times is
  # `onRedeclare lk ys`, one call over the loc's k declarations: `redeclareDecl` folds its step from
  # the left there, as the binary fold does. The binary `mergeOptionDecls` stays the lint's fold, and
  # applies `onRedeclare lk av bv`.
  #
  # The trees are the modules' raw `options`, and the fold refuses a misplaced tag by name as it goes
  # (`validateDeclSubtree`'s refusal), at the node and in the order the fold over validated copies
  # forced each copy: a tree's root in the `filter`, a child two or more trees reach in the `all`, from
  # the head on. A group the `all` checked is checked again as a root of the level below, which forces
  # nothing it has not forced. A subtree one tree reaches is that tree's `validateDeclSubtree` copy,
  # and the leaf/group mix hands `nestedGroupDecls` the copies, so what is not folded here is walked
  # as before. No per-tree copy is built at a level the trees share.
  mergeOptionDeclTrees =
    onRedeclare: loc: trees:
    let
      # Nix's attrset equality first tests for a derivation, reading a member named `type`, so a tree
      # holding one is non-empty by its key set and never compared. A leaf reaches this filter only as
      # a module's whole `options` (the fold recurses into groups alone), so a leaf here is a misuse.
      xs = filter (
        v:
        if v ? _type && (isOptLeaf v || declPlaneMisuseTag v != null) then
          throw (declPlaneMisuseMessage loc v (if isOptLeaf v then "option" else declPlaneMisuseTag v))
        else
          v ? type || v != { }
      ) trees;
    in
    if xs == [ ] then
      { }
    else if length xs == 1 then
      validateDeclSubtree loc (head xs)
    else
      builtins.zipAttrsWith (
        k: ys:
        if length ys == 1 then
          # `all` reads the one tree's child without a thunk for `head ys`; a leaf is its own copy
          if !(all isOptLeaf ys) then validateDeclSubtree (loc ++ [ k ]) (head ys) else head ys
        else
          let
            lk = loc ++ [ k ];
            # `isOptLeaf`'s test read off the head in place: the call's argument would be a thunk
            leaf = (head ys)._type or null == "option";
          in
          if
            !(all (
              y:
              if ((y._type or null) == "option") then
                leaf
              else if y ? _type then
                if declPlaneMisuseTag y != null then
                  throw (declPlaneMisuseMessage lk y (declPlaneMisuseTag y))
                else
                  false
              else if y ? type && y ? outPath && y.type == "derivation" then
                false
              else
                !leaf
            ) ys)
          then
            onRedeclare lk (nestedGroupDecls lk (map (validateDeclSubtree lk) ys))
          else if leaf then
            onRedeclare lk ys
          else
            mergeOptionDeclTrees onRedeclare lk ys
      ) xs;

  # spineFold — the guard's type-free spine (`spineRedeclare`, which answers the last declaration, as
  # the binary fold keeping its later operand does): `mergeOptionDeclTrees`' grouping over the trees as
  # given, checking nothing; `allOptions` refuses a misplaced tag in the same trees by name. A binding
  # of its own rather than a mode of the fold: a curried mode costs an environment on every fold call.
  spineFold =
    onRedeclare: loc: trees:
    let
      # Nix's attrset equality first tests for a derivation, reading a member named `type`, so a tree
      # holding one is non-empty by its key set and never compared
      xs = filter (v: v ? type || v != { }) trees;
    in
    if xs == [ ] then
      { }
    else if length xs == 1 then
      head xs
    else
      builtins.zipAttrsWith (
        k: ys:
        if length ys == 1 then
          head ys
        else
          let
            lk = loc ++ [ k ];
            # `isOptLeaf`'s test read off the head in place: the call's argument would be a thunk
            leaf = (head ys)._type or null == "option";
          in
          if
            !(all (
              y:
              if ((y._type or null) == "option") then
                leaf
              else if y ? _type || (y ? type && y ? outPath && y.type == "derivation") then
                false
              else
                !leaf
            ) ys)
          then
            onRedeclare lk (nestedGroupDecls lk ys)
          else if leaf then
            onRedeclare lk ys
          else
            spineFold onRedeclare lk ys
      ) xs;

  # ── list/path helpers for the warm re-eval path (design spec §§1-3) ─────────
  # `drop n` / `take n` (gen-prelude ships neither) — index-based, no `++` accumulation.
  drop =
    n: xs:
    let
      l = length xs;
    in
    prelude.genList (i: prelude.elemAt xs (n + i)) (if l > n then l - n else 0);
  take =
    n: xs:
    let
      l = length xs;
      m = if n < l then n else l;
    in
    prelude.genList (i: prelude.elemAt xs i) (if m > 0 then m else 0);

  # ── freeform def coalescing (per originating module instance) ──────────────────────────────────
  # nixpkgs' freeformType option receives a FEW WIDE defs — one per module, each carrying that
  # module's WHOLE unmatched-config subtree — so the `attrsOf`/`lazyAttrsOf` key-union and per-key
  # folds run linear in sibling-key count. The realizer instead bubbles undeclared keys up ONE def
  # PER KEY (`mergeTree`'s `unmatched`), so handing them straight to `freeform.merge` would give it
  # n single-key defs → its `foldl' (//)` key-union and per-key `concatMap` both go O(n²). Coalescing
  # rebuilds the per-module shape (byte-identical output): group the unmatched defs by originating
  # MODULE INSTANCE (a threaded index — NOT `_file`: distinct anonymous modules share the
  # `<unknown-file>` fallback file yet must stay SEPARATE defs for priority resolution), then emit one
  # wide def per module in ASCENDING index order. Ascending index = reverse-module order (topDefs is
  # `pushedRev`), which is the order nixpkgs collects defs in (last module first) — load-bearing for
  # list-typed freeform values, order-independent for scalars/attrsets.
  #
  # Within a module the unmatched paths are DISJOINT, so its subtree is assembled in one pass: depth-1
  # keys (the wide-freeform hot path) build via `listToAttrs` — O(width) — and the deeper keys
  # (undeclared UNDER a declared group) fold via `recursiveUpdate`. That fold is O(deep-entries ×
  # subtree-width) (each `recursiveUpdate` copies its LHS), fine only because deeper freeform is BOTH
  # rare AND narrow on the den surface — a WIDE nested freeform group would want the same listToAttrs
  # treatment, but no consumer needs it. A depth-1 head and a deeper head can never collide within one
  # module (a key undeclared HERE is captured whole and never descended; a deeper key rode a DECLARED
  # group), so the two partitions union cleanly.
  buildModuleUnmatched =
    entries:
    let
      flat = filter (u: length u.path == 1) entries;
      deep = filter (u: length u.path > 1) entries;
      flatAttrs = listToAttrs (
        map (u: {
          name = head u.path;
          inherit (u) value;
        }) flat
      );
      deepAttrs = foldl' (acc: u: recursiveUpdate acc (setAttrByPath u.path u.value)) { } deep;
    in
    recursiveUpdate flatAttrs deepAttrs;

  # Group the entries by module ONCE (`builtins.groupBy`, which keeps each group in list order), then
  # read each module's group in ASCENDING index order (= reverse-module order) and build its subtree
  # once: linear in |unmatched| and in the module count, which is not bounded. A `foldl'` group-by
  # would not be: with no O(1) cons/insert, accumulating per-module lists (`++`) or subtrees (`//`)
  # copies the growing value each step (measured: 27× CPU / 52× alloc at a 4× width step, hidden from
  # a thunk count because the copies are lazy). A builtin grouping copies nothing.
  # `withIndex` keeps each module's `modIndex` on its record, for the nested walk's declaration
  # addresses (`declAtsOfGroup`); the freeform fold's own call takes the bare record.
  coalesceUnmatched =
    withIndex: moduleCount: unmatched:
    let
      byModule = builtins.groupBy (u: toString u.modIndex) unmatched;
    in
    concatMap (
      i:
      let
        entries = byModule.${toString i} or [ ];
      in
      # An inline `if`, not `optional`: this runs per module, and the curried call costs two thunks each.
      if entries != [ ] then
        [
          (
            if withIndex then
              {
                file = (head entries).file;
                value = buildModuleUnmatched entries;
                modIndex = i;
              }
            else
              {
                file = (head entries).file;
                value = buildModuleUnmatched entries;
              }
          )
        ]
      else
        [ ]
    ) (prelude.genList (i: i) moduleCount);

  # ── module classification: the reference's `unifyModuleSyntax`, key list for key list ─────────
  # STRUCTURED iff the module carries `config` or `options` — nothing else makes it structured. A
  # structured module admits exactly `structuredKeys` (the reference's `attrsToRemove`, verbatim, plus
  # this engine's `__pureModule`, `__reservedKeys` and `__keyEq`); any other top-level key is REFUSED BY NAME, naming every surplus
  # key and the file, whatever `check` says. `_module` is such a key, as in the reference: beside
  # `config`/`options` it is refused, because `_module` is a CONFIG path (`config._module`) and two
  # sites in one module would be two definitions with no order between them. `meta` is folded into
  # config as `meta`.
  # Otherwise the module is SHORTHAND: `shorthandMetaKeys` (the reference's `shorthandAttrsToRemove`,
  # verbatim, plus `_module` and `__pureModule`) are metadata, `require` joins `imports`
  # (`importsOf`), and every other key is config. The shorthand arm copies the module only when a
  # metadata key is present.
  #
  # The deliberate departures, each listed under README "Known byte-mode boundaries":
  #   * `_class` is stripped and never checked — this engine has no `class` parameter, which is the
  #     reference's `class = null`.
  #   * `disabledModules` is a module key in both forms, as in the reference, and never config: the
  #     collection reads it (`removal`, beside `moduleClosure`).
  #   * THE REFUSALS FIRE ON EACH DOOR'S FIRST READ OF A MODULE, as the reference's
  #     `unifyModuleSyntax` does. Both throws live in `moduleSyntaxChecked`, in this order, and it is
  #     read at exactly two sites: `declarationStratum`'s entries and `lint`'s `rootPushed`. The first
  #     is the engine's first read of every flattened entry: `evalModuleTree` forces it through
  #     `declarationGuard` before any config, and `declaredOptions` and `substructure.declares` read it
  #     directly. So a declaration-only read refuses exactly as a config read does, and a warm trace
  #     over a refused module set refuses with it. `configOf` only classifies. A reserved name in a
  #     scoped module (`reservedHits`) refuses before the surplus test, so a structured module gets
  #     the owner's text rather than the generic surplus remedy.
  #
  # COST. The clean path pays one call per entry: `moduleSyntaxChecked` returns the ENTRY it was handed,
  # the predicate is `?` tests written inline (not a call to `isStructured`), `e._file` and the key
  # names are read only inside the throws, and a structured entry pays one `removeAttrs` compared
  # against `{ }`.
  structuredKeys = [
    "_class"
    "_file"
    "key"
    "disabledModules"
    "imports"
    "options"
    "config"
    "meta"
    "freeformType"
    "__pureModule"
    "__reservedKeys"
    "__keyEq"
  ];
  shorthandMetaKeys = [
    "_class"
    "_file"
    "key"
    "disabledModules"
    "require"
    "imports"
    "freeformType"
    "_module"
    "__pureModule"
    "__reservedKeys"
    "__keyEq"
  ];
  # The keys this engine reads off the RECORD of a `__functor` module, before applying it (see
  # `reservedHits`), published as data (moduleSyntax.functorRecord) so a library riding a key there
  # can refuse an engine that would never read it.
  functorRecordKeys = [
    "__reservedKeys"
    "__keyEq"
    "__moduleKey"
  ];
  # The reader's own structuring test, published as data (moduleSyntax.structuring, lib/default.nix)
  # so a consumer's structured/shorthand guard reads the rule this engine enforces instead of
  # restating it.
  structuringKeys = [
    "config"
    "options"
  ];
  configOf =
    e:
    # `e.content` read in place: a `let` for it is a thunk per entry, which only the two arms that copy the module need
    if e.content ? config || e.content ? options then
      # nixpkgs' `addMeta`: the module's `meta` is one more definition beside its `config`, never laid over it, so a
      # `config` that is a property (`mkMerge`, `mkIf`) or that defines `meta` itself keeps both
      if e.content ? meta then
        let
          m = e.content;
        in
        {
          _type = "merge";
          contents = [
            (m.config or { })
            { inherit (m) meta; }
          ];
        }
      else
        e.content.config or { }
    else if
      e.content ? _file
      || e.content ? key
      || e.content ? _class
      || e.content ? disabledModules
      || e.content ? require
      || e.content ? imports
      || e.content ? freeformType
      || e.content ? _module
      || e.content ? __pureModule
      || e.content ? __reservedKeys
      || e.content ? __keyEq
    then
      # A shorthand module's `_module` is config like any other key: stripped with the
      # metadata keys and restored. A structured module's top-level `_module` is refused by
      # `moduleSyntaxChecked`, so the structured arm above never reads it.
      let
        m = e.content;
        s = builtins.removeAttrs m shorthandMetaKeys;
      in
      if m ? _module then s // { inherit (m) _module; } else s
    else
      e.content;
  optionsOf = m: m.options or { };
  # nixpkgs' `internalModule` declares four `_module` options. This engine reads `args` and
  # `freeformType` itself and takes `specialArgs` at its door, so a module defining `specialArgs` is
  # refused by name. `check` is the option it is in nixpkgs, declared per evaluation, so a module
  # defining it is merged with the door's `mkDefault` and honoured at this level only. Every other
  # `_module` sub-key stays a config path, met by the realizer like any other: a declared one
  # merges, an undeclared one is unmatched.
  moduleOwnKeys = [
    "args"
    "freeformType"
    "check"
    "specialArgs"
  ];
  # The engine's own declaration of each of those keys, as nixpkgs' `internalModule` declares it,
  # carrying exactly what that engine's `mergeOptionDecls` reads of a declaration: which of
  # `default`, `example`, `description` and `apply` it states. Whether a declared type merges with
  # its own is the boundary's question (`interface.moduleOwnTypeAdmits`).
  moduleOwnDecls = {
    args.description = true;
    check = {
      default = true;
      description = true;
    };
    freeformType = {
      default = true;
      description = true;
    };
    specialArgs.description = true;
  };
  # ── THE ENGINE'S OWN `_module` RECORDS, SERVED ─────────────────────────────────
  # nixpkgs' `internalModule` declares the four keys in every evaluation, so its `options`, a
  # module's `options` argument and `getSubOptions` hold their records. They stay out of
  # `allOptions` (the warm identity walk, the docs and lint read that tree) and are added where an
  # evaluated record is served, over the values the module-visible `config._module` holds
  # (`moduleConfig`), so `options._module.<k>.value` and `config._module.<k>` are one value. The file
  # is the one that states them here, the name nixpkgs gives its own. The descriptions are nixpkgs'
  # text verbatim (`module-own-text.nix`): the docs walker renders them, and documentation is held to
  # nixpkgs' values (ADR-0039).
  moduleOwn =
    let
      # The four declarations at the root, built once per lib instance: no field reads the evaluation, so
      # every served `_module` record shares one type value per key and its `description` is computed once.
      # A nested tree's set differs only in `args`' `internal`.
      decls = {
        args = {
          type = strategies.lazyAttrsOf strategies.raw;
          description = (import ./module-own-text.nix).args;
        };
        check = {
          type = leaves.bool;
          internal = true;
          default = true;
          description = "Whether to check whether all option definitions have matching declarations.";
        };
        freeformType = {
          type = strategies.nullOr strategies.optionType;
          internal = true;
          default = null;
          description = (import ./module-own-text.nix).freeformType;
        };
        # nixpkgs' states no type: its record's `unspecified` is the fixup every untyped declaration gets
        specialArgs = {
          readOnly = true;
          internal = true;
          description = (import ./module-own-text.nix).specialArgs;
        };
      };
    in
    rec {
      file = "lib/modules.nix";
      options =
        prefix:
        if prefix == [ ] then
          decls
        else
          decls
          // {
            args = decls.args // {
              internal = true;
            };
          };
      # The four records over `own`, the evaluation's `optionDefs.moduleOwn`, added to a served tree. A
      # module re-declaring a key states fields beside the engine's own, as nixpkgs merges the two
      # (`moduleOwnRedeclared` has judged the pair), and its files follow the engine's in `declarations`,
      # as nixpkgs' reversed module list puts its own module first. A `submodule`-typed `_module` leaf
      # is one option, and nixpkgs serves that record alone.
      serve =
        prefix: own: served:
        let
          user = served._module or { };
          record =
            k: d:
            let
              lk = prefix ++ [
                "_module"
                k
              ];
              u = user.${k} or { };
              o = own.${k};
            in
            {
              _type = "option";
            }
            // d
            // u
            // {
              # the engine's stated type (a re-declaration's has been judged to merge with it), else the
              # re-declaration's, else nixpkgs' `fixupOptionType` default; a served `u` states the
              # fixup for an untyped re-declaration, which must not displace the engine's own
              type = d.type or u.type or strategies.unspecified;
              loc = lk;
              __toString = _: showOption lk;
              declarations = [ file ] ++ (u.declarations or [ ]);
              declarationPositions = [
                (builtins.unsafeGetAttrPos k (options prefix))
              ]
              ++ (u.declarationPositions or [ ]);
              definitionsWithLocations = o.defs;
              definitions = map (x: x.value) o.defs;
              files = map (x: x.file) o.defs;
              isDefined = o.defs != [ ];
              highestPrio = o.prio;
              inherit (o) value;
              options = [ ];
              valueMeta = throw "gen-merge: the option `${showOption lk}' does not answer `valueMeta': it is the reference engine's v2-merge metadata, whose records carry that engine's own type objects and evaluations";
            };
        in
        if isOptLeaf user then
          served
        else
          served
          // {
            _module = user // mapAttrs (k: _: record k (options prefix).${k}) moduleOwnDecls;
          };
      # The same four declarations on a declarations-only tree, whose records are declarations whose
      # evaluated keys refuse by name (`unansweredOptionKeys`), so the publications agree on the declared
      # key set.
      stamp =
        prefix: stamped:
        let
          user = stamped._module or { };
        in
        if isOptLeaf user then
          stamped
        else
          stamped
          // {
            _module =
              user
              // mapAttrs (
                k: _:
                let
                  lk = prefix ++ [
                    "_module"
                    k
                  ];
                  u = user.${k} or { };
                in
                {
                  _type = "option";
                }
                // (options prefix).${k}
                // u
                // unansweredOptionKeys
                // {
                  options = [ ];
                  loc = lk;
                  __toString = _: showOption lk;
                  declarations = [ file ] ++ (u.declarations or [ ]);
                }
              ) moduleOwnDecls;
          };
      # THE DEFINITIONS OF `_module.args`, AS NIXPKGS' OPTION LISTS THEM. nixpkgs states
      # three of them in modules of its own, at its collection's top level: `submoduleWith`'s placeholder
      # first, its position's `{ _module.args.name = last loc; }` after the type's modules, and
      # `internalModule`'s `{ extendModules; moduleType; }` last. Its collection is breadth-first and an
      # option reads its definitions reversed, so a module below the top level precedes the internal
      # module, a seed definition sits between it and the position's, and a type module the
      # evaluation's top level holds sits between the position's and the placeholder's. Where nixpkgs
      # locates the type's modules (`setDefaultModuleLocation`, a `root` here) they sit one level down,
      # ahead of the internal module. This engine states none of the three as a module: `name` is a key
      # (`positionArgsAt`), the internal set is one binding a module's definition merges over
      # (`engine`), and a nested tree over definitions collects no placeholder, which its position
      # always outranks. The record lists them where nixpkgs' would. A top-level module is classified
      # as `declAnchorOf` classifies it.
      definitions =
        {
          flat,
          modList,
          callM,
          pushed,
          root,
          positioned,
          holds,
          nOwn,
          name,
          internal,
        }:
        let
          nTop = length modList;
          nFlat = length flat;
          topPlain =
            !(removal.removes flat modList)
            && all (e: nodeKeyOf e == null) (
              prelude.genList (builtins.elemAt flat) (if nTop < nFlat then nTop else nFlat)
            );
          graph =
            let
              graph0 = removal.closeKept flat (removal.rootOrder root (moduleTop callM modList).roots);
            in
            alignedGraph "the `_module.args' definitions" flat (
              if length graph0 == length flat then graph0 else (a3.refinedGraph root flat callM modList).graph
            );
          k = length (root.nests.modules or [ ]);
          # the top level's own decision, where the collection removed nothing: the record its
          # first kept entry carries (a level decided on the slow branch), else the level kept whole
          top0 = if flat == [ ] || removal.removes flat modList then null else head flat;
          # a top-level module's authored index, read through the root's order (`rootOrder`), as
          # `declAnchorOf`'s `i`
          idx =
            fi:
            if top0 != null && top0 ? kept then
              (
                if fi >= length top0.kept then
                  null
                else
                  let
                    p = (builtins.elemAt top0.kept fi).p;
                  in
                  if p + k < nTop then p + k else p + k - nTop
              )
            else if top0 != null || topPlain then
              (
                if fi >= nTop then
                  null
                else if fi + k < nTop then
                  fi + k
                else
                  fi + k - nTop
              )
            else
              let
                g = builtins.elemAt graph fi;
              in
              if g.importer.key == "" then g.i else null;
          stated = concatLists (
            prelude.imap0 (
              fi: e:
              let
                m0 = pushDownProperties e.attrs._module;
              in
              if e.attrs ? _module && m0 ? args then
                [
                  {
                    i = idx fi;
                    file = e._file;
                    value = m0.args;
                  }
                ]
              else
                [ ]
            ) pushed
          );
          deep = filter (d: d.i == null) stated;
          top = filter (d: d.i != null && !(holds && d.i == nTop - 1)) stated;
          own = filter (d: d.i < nOwn) top;
          seed = filter (d: d.i >= nOwn) top;
          def = d: { inherit (d) file value; };
        in
        map def (reverse deep)
        ++ (if root != null then map def (reverse own) else [ ])
        ++ [
          {
            inherit file;
            value = internal;
          }
        ]
        ++ map def (reverse seed)
        ++ optional positioned {
          file = "<unknown-file>";
          value.name = name;
        }
        ++ (if root != null then [ ] else map def (reverse own))
        ++ optional (positioned || holds) {
          file = namePlaceholder._file;
          value = namePlaceholder._module.args;
        };
      # A key's surviving definitions as nixpkgs' option reads them: discharged, override-filtered,
      # each `{ file; value; }`, with the priority that survived (`null` for none, nixpkgs' 9999).
      winners =
        defs:
        let
          w = filterOverrides (concatMap (d: dischargeIn d.file d.value) defs);
        in
        {
          defs = map (x: { inherit (x) file value; }) w;
          # A retained lift can precede the authored winners, but carries no rank.
          prio =
            if w == [ ] then
              9999
            else
              (head w).priority or (
                let
                  rest = filter (d: d ? priority) (tail w);
                in
                if rest == [ ] then 9999 else (head rest).priority
              );
        };
    };
  # The option names this engine serves in an evaluation's option tree beside the declared ones,
  # read off the two constructors that serve them over a tree declaring nothing: `moduleOwn.serve`
  # (`_module`, every evaluation) and `interface.freeformSubOptions` (`_freeformOptions`, a freeform
  # submodule's `getSubOptions`). Names only, so no evaluation runs and no record is forced; the
  # freeform type stands in for any, since the constructor reads only whether there is one. Written
  # out per shape: a shared helper binding costs one more thunk at every load.
  engineOptionNames = {
    submodule = attrNames (interface.freeformSubOptions (p: moduleOwn.serve p { } { }) null [ ]);
    freeformSubmodule = attrNames (
      interface.freeformSubOptions (
        p: moduleOwn.serve p { } { }
      ) (strategies.lazyAttrsOf strategies.raw) [ ]
    );
  };
  # The base module argument names this engine supplies to a module before any caller key: the keys of
  # `declArgs` and `baseArgs` below, over every shape (positioned or not, an engine built with `lib` or
  # without), sorted. A type may refuse a caller's value only for one of these (`refusingSubmodule`):
  # a key outside them is no argument the evaluation supplies. The literals stay written out
  # per shape (each is a thunk on every evaluation's hot path), so `ci/tests/nixpkgs-protocol.nix`
  # `test-baseArgNames-is-every-key-the-engine-supplies` holds this list to the arguments a module receives.
  baseArgNames = [
    "_class"
    "_prefix"
    "config"
    "lib"
    "name"
    "options"
    "specialArgs"
  ];
  # The declarations of an engine-owned `_module.<k>` an evaluation's modules state, in authored order,
  # each `{ file; decl; }`. A `_module` group declares them as `options._module.<k>` leaves
  # (`sitesAt`). A `submodule`-typed `_module` leaf declares them inside its submodule, which nixpkgs
  # merges with its own `_module` options, so they are read off the leaf type's sub-options, one
  # merged record named by the files that declared the leaf (`interface.moduleLeafSubOptions`). A
  # record nixpkgs has already judged against its own declarations carries `judged`.
  # A gen `submodule` leaf's sub-options are read off its DECLARATIONS (the stratum-1 fold over its
  # own modules and arguments, `declarationsOf`), never its served records: a served record states `unspecified` for a
  # declaration that states no type (`serveOptions`, nixpkgs' `fixupOptionType`), which an explicit
  # `type = unspecified` cannot be told from, and the judge asks what was declared. A nixpkgs leaf is
  # judged by nixpkgs (`interface.moduleLeafSubOptions`).
  moduleLeafSubOptions =
    t: loc:
    if t ? carries && t ? nests then
      {
        judged = false;
        # no `nests.instance`: the engine's own `_module` declaration, built on this engine's instance, is
        # the leaf's last declaration (nixpkgs' `internalModule`), so this engine's `lib` serves it
        options = declarationsOf {
          prefix = loc;
          inherit (t.nests) specialArgs;
          modules = t.nests.modules ++ [ namePlaceholder ];
        };
      }
    else
      interface.moduleLeafSubOptions moduleOwnDecls t loc;
  moduleOwnSites =
    sitesAt: prefix: allOptions: leafSub: k:
    let
      m = allOptions._module;
      leafFiles = map (s: s.file) (sitesAt (prefix ++ [ "_module" ]));
      sub = if leafSub != null then leafSub else moduleLeafSubOptions m.type (prefix ++ [ "_module" ]);
    in
    if !(isOptLeaf m) then
      if m ? ${k} && !(isOptLeaf m.${k}) then
        [
          {
            file = concatStringsSep ", " (
              prelude.unique (
                map (s: s.file) (
                  concatMap (
                    n:
                    sitesAt (
                      prefix
                      ++ [
                        "_module"
                        k
                        n
                      ]
                    )
                  ) (attrNames m.${k})
                )
              )
            );
            decl = m.${k};
          }
        ]
      else
        sitesAt (
          prefix
          ++ [
            "_module"
            k
          ]
        )
    else if (m.type.name or null) != "submodule" || (sub.options.${k} or null) == null then
      [ ]
    else
      [
        {
          file = concatStringsSep ", " leafFiles;
          decl = sub.options.${k};
          inherit (sub) judged;
        }
      ];
  # A module re-declaring an engine-owned `_module.<k>`, judged as nixpkgs' `mergeOptionDecls` judges
  # it where the engine's own declaration takes part: refused by name when a declared type does not
  # merge with the engine's own, or when a declaration states a field the engine's own states
  # (`moduleOwnDecls`). Between two modules' declarations the guard of every redeclaration holds:
  # two `apply`s are refused, as nixpkgs refuses that pair (`bothHave`).
  #
  # Of what an accepted re-declaration may carry, nixpkgs reads `apply` and `readOnly` into a value,
  # and at `specialArgs` (which declares no type of its own) a `type`. This engine runs `apply` where
  # it reads the key itself (`moduleArgs`, `freeform`, `moduleOwnSpecialArgs`), a `type` at
  # `specialArgs` there too, and `readOnly` here: nixpkgs' own module defines `args`, and both its
  # own `freeformType` default and a re-declaration's `default` count as definitions, so a second one
  # refuses; at `specialArgs` the engine's is the only definition a module can make. At `check` the
  # engine runs neither, so a re-declaration carrying one is refused by name, never dropped. An owned
  # key declared as a group of options would be the parent of options its own type cannot carry, and
  # is refused as nixpkgs refuses it.
  moduleOwnRedeclared =
    {
      sites,
      loc,
      pushed,
      freeformDeclared,
    }:
    k:
    let
      own = moduleOwnDecls.${k};
      files = concatStringsSep ", " (map (s: s.file) sites);
      group = filter (s: !isOptLeaf s.decl) sites;
      # A record nixpkgs has judged against its own declarations already (`judged`) states theirs too.
      unjudged = filter (s: !(s.judged or false)) sites;
      unread =
        filter (f: any (s: s.decl ? ${f} && (f != "readOnly" || s.decl.readOnly)) sites)
          {
            args = [ ];
            freeformType = [ ];
            check = [
              "apply"
              "readOnly"
            ];
            specialArgs = [ ];
          }
          .${k};
      defined =
        if !(any (s: s.decl.readOnly or false) sites) then
          [ ]
        else if k == "args" then
          map (p: p._file) (
            filter (p: p.attrs ? _module && (pushDownProperties p.attrs._module) ? args) pushed
          )
          ++ map (s: s.file) (filter (s: s.decl ? default) sites)
        else if k == "freeformType" then
          map (c: c._file) freeformDeclared
        else
          [ ];
    in
    if group != [ ] then
      throw "gen-merge: the option `${showOption loc}' is the engine's own, and its type does not support nested options, so it cannot be the parent of `${
        concatStringsSep "', `" (map (n: showOption (loc ++ [ n ])) (attrNames (head group).decl))
      }'; declared in ${files}"
    else if
      !all (s: interface.moduleOwnTypeAdmits k s.decl.type) (filter (s: s.decl ? type) unjudged)
      || any (f: any (s: s.decl ? ${f}) unjudged) (attrNames own)
    then
      throw "gen-merge: the option `${showOption loc}' in ${
        concatStringsSep ", " (map (s: "`${s.file}'") sites)
      } is already declared by the engine's own `_module' options"
    else if unread != [ ] then
      throw (
        "gen-merge: `${showOption loc}' is read only from `evalModuleTree { check = …; }'"
        + ", so a module's ${
          concatStringsSep ", " (map (f: "`${f}'") unread)
        } on it would not run; declared in ${files}"
      )
    else if defined != [ ] then
      throw "gen-merge: the option `${showOption loc}' is read-only, but it is defined more than once (the engine defines it too); defined in ${concatStringsSep ", " (prelude.unique defined)}"
    else
      null;
  # An accepted re-declaration's `apply`, the last one stated (the ordered fold), or the identity.
  moduleOwnApply =
    sites:
    let
      a = filter (s: s.decl ? apply) sites;
    in
    if a == [ ] then x: x else (prelude.last a).decl.apply;
  # The `_module.args` of an evaluation whose modules declare `options._module`: the modules' own
  # sets merged (`mergeModuleArg`), with the position's `name` (`positionNameOf`) where the
  # evaluation is positioned, as nixpkgs' `submoduleWith` defines it there, and then mapped by an
  # accepted `apply` (`moduleOwnApply`). So the `name` its modules receive is the applied set's.
  moduleOwnArgs =
    positioned: prefix: sites: pushed:
    let
      stated = builtins.zipAttrsWith mergeModuleArg (moduleArgSetsOf prefix pushed);
    in
    moduleOwnApply sites (
      if positioned && !(any overridden pushed) then
        stated // { name = positionNameOf prefix stated pushed; }
      else
        stated
    );
  # The `_module.specialArgs` a module reads where its evaluation's modules declare `options._module`:
  # the caller's set, as nixpkgs' `internalModule` defines it, merged through a re-declared `type`
  # (the last one stated, the ordered fold) and mapped by an accepted `apply`. Only the read changes:
  # the arguments every module is applied to stay the caller's set, as in nixpkgs.
  moduleOwnSpecialArgs =
    loc: sites: specialArgs:
    let
      typed = filter (s: s.decl ? type) sites;
    in
    moduleOwnApply sites (
      if typed == [ ] then
        specialArgs
      else
        mergeOption loc { inherit ((prelude.last typed).decl) type; } [
          {
            file = "<gen-merge>";
            value = specialArgs;
          }
        ]
    );
  moduleDefOf =
    file: attrs:
    if !(attrs ? _module) then attrs else moduleRest file attrs (pushDownProperties attrs._module);
  moduleRest =
    let
      # the two keys this engine reads itself; `check` stays a config path (`moduleOwnKeys`)
      readKeys = [
        "args"
        "freeformType"
      ];
    in
    file: attrs: m:
    if !isAttrs m then
      throw "gen-merge: `_module' must be an attribute set, and this one is ${builtins.typeOf m}; defined in ${file}"
    else if m ? specialArgs then
      throw "gen-merge: `_module.specialArgs' is set by the caller, never by a module: pass it as `evalModuleTree { specialArgs = …; }'; defined in ${file}"
    else if builtins.removeAttrs m readKeys == { } then
      builtins.removeAttrs attrs [ "_module" ]
    else
      attrs // { _module = builtins.removeAttrs m readKeys; };
  moduleSyntaxChecked =
    e:
    let
      m = e.content;
    in
    if e.reserved or null != null && isAttrs m && reservedHits e != [ ] then
      throw "${e.reserved.names.${head (reservedHits e)}} (module `${e._file}')"
    else if
      m ? _type
      && !(m._type == "module" || m._type == "if" || m._type == "override" || m._type == "merge")
    then
      throw "gen-merge: Expected a module, but found a value of type ${builtins.toJSON m._type}, while trying to load a module into `${e._file}'. A module is an attribute set, a function returning one, or a path to either.${
        if m._type == "configuration" then
          " If you really mean to import this configuration, instead please only import the modules that make up the configuration."
        else
          ""
      }"
    else if (m ? config || m ? options) && builtins.removeAttrs m structuredKeys != { } then
      throw "gen-merge: module `${e._file}' has an unsupported attribute `${head (attrNames (builtins.removeAttrs m structuredKeys))}'. A module carrying a top-level `config' or `options' reads only the module keys; move ${concatStringsSep ", " (attrNames (builtins.removeAttrs m structuredKeys))} into its explicit `config', or drop `config'/`options' and write every configuration key at the top level."
    else if (e.m0.__keyEq or null) ? onDistinct && e.m0.__keyEq.onDistinct != "refuse-on-conflict" then
      throw "gen-merge: module `${e._file}' publishes the key comparison's `onDistinct' as ${builtins.toJSON e.m0.__keyEq.onDistinct}. The one value this engine reads is \"refuse-on-conflict\": state it, or drop `onDistinct' to keep this engine's meeting path."
    else if
      (m ? __keyEq || (e.m0.__keyEq or null) != null) && !(m ? key) && !((e.m0.__keyEq or null) ? key)
    then
      throw "gen-merge: module `${e._file}' publishes a key comparison (`__keyEq') but no `key'. The comparison decides between two occurrences of one key, so a module without a key has nothing for it to decide: give the module its `key', or remove `__keyEq'."
    else if isAttrs m then
      e
    else
      throw "gen-merge: module `${e._file}' is a function whose result is ${builtins.typeOf m}, not an attribute set. A module function is applied once, to the module arguments, and must return the module itself; a function that returns another function (`a: b: { … }`) is not a module.";
  # THE RESERVATION SCOPE (`__reservedKeys`). A module carrying
  # `__reservedKeys = { names = { <name> = <refusal text>; … }; exempt = [ <attribute path> … ]; }`
  # reserves those names in every module it IMPORTS, through every route the collector follows
  # (nested `imports`, `require`, function and functor modules read after application, paths). The
  # marked module's own top level is not checked: a library marking a module checks that level
  # itself, so each write meets one door. The scope is an inherited attribute (`reserved`) along the
  # import edge, as `_file` is, so it belongs to a module's FIRST occurrence in import order: a module
  # already reached outside any scope is not re-checked when a scoped module imports it again. A
  # nested `__reservedKeys` replaces the inherited one for its own closure. A module carrying every
  # `exempt` path is not checked (gen-schema exempts the kind shape its `inherits` alias reads). The
  # content is plain data supplied by the library that owns the names; gen-merge names no kind and no
  # formal. A reserved name is never a module key, so one key read serves both forms; only a property
  # root (`mkIf c { … }` as a whole module) needs the push-down. A malformed marker is refused by
  # name on the first module it scopes, never read as an empty reservation.
  #
  # TWO CARRIERS, one scope. The marker is read off the module's content, and else
  # off the RECORD of a `__functor` module, its unapplied value: `{ __functor = …; __reservedKeys = …; }`
  # scopes the closure of what the functor returns. The record is the carrier for a module another
  # evaluator may also read: nixpkgs applies a functor and reads only its result, so the marker never
  # reaches the module it collects, where a content-level `__reservedKeys` is an unsupported attribute
  # (structured) or a configuration key (shorthand).
  reservedHits =
    let
      hasAttrPath =
        p: v: p == [ ] || (isAttrs v && v ? ${head p} && hasAttrPath (builtins.tail p) v.${head p});
      reservedHits =
        e:
        let
          m = e.content;
          r = e.reserved;
          names = r.names or null;
          exempt = r.exempt or [ ];
        in
        if
          isAttrs names
          && all builtins.isString (builtins.attrValues names)
          && builtins.isList exempt
          && all (p: builtins.isList p && all builtins.isString p) exempt
        then
          (
            if exempt != [ ] && all (p: hasAttrPath p m) exempt then
              [ ]
            else
              filter (k: names ? ${k}) (attrNames (if m ? _type then pushDownProperties (configOf e) else m))
          )
        else
          throw "gen-merge: module `${e._file}' is imported under a malformed `__reservedKeys': ${
            if !(isAttrs r) then
              "it is a ${builtins.typeOf r}"
            else if !(isAttrs names) then
              (if r ? names then "its `names' is a ${builtins.typeOf names}" else "it has no `names'")
            else if !(all builtins.isString (builtins.attrValues names)) then
              "its `names.${
                head (filter (k: !(builtins.isString names.${k})) (attrNames names))
              }' is not a refusal text"
            else
              "its `exempt' is not a list of attribute paths"
          }. The key is { names = { <name> = <refusal text>; … }; exempt = [ <attribute path> … ]; }: `names' maps each reserved name to the text its refusal throws, and the optional `exempt' lists attribute paths (lists of strings) that exempt a module carrying them all.";
    in
    reservedHits;
  importsOf =
    let
      isStructured = m: m ? config || m ? options;
      # `imports` bound only where the module states it: a module stating none pays no thunk for it
      importsOf =
        m:
        if m ? require && !(isStructured m) then
          m.require
          ++ (
            if m ? imports then
              (
                let
                  i = m.imports;
                in
                if isList i then i else [ i ]
              )
            else
              [ ]
          )
        else if m ? imports then
          let
            i = m.imports;
          in
          if isList i then i else [ i ]
        else
          [ ];
    in
    importsOf;
  topFreeformOf = m: m.freeformType or null;

  # ── WHAT AN EVALUATION DERIVES FROM ITS MODULE CLOSURE, AS FUNCTIONS OF `flat` ────────────────
  # The evaluation body binds each of these over its own `flat`; a reader OUTSIDE the body (the
  # published `options`' stamp, the tree-as-a-type's freeform datum) applies the same function to
  # the `flat` the body publishes. One definition, two applications, so the two cannot disagree, and
  # no evaluation result carries a field only those readers need: a field on the body is paid by
  # every child evaluation (the hub perf-bench's deepSubmodule alloc row prices it).
  #
  # Config attrsets (shorthand-aware), config-root properties pushed to keys. Every config read
  # forces this for every entry, so it is where the module-syntax refusals fire.
  #
  # Each is spelled as the per-entry function the body maps, never as a wrapper over the list: a
  # call per evaluation is an environment per evaluation, which the same row prices.
  pushedEntry =
    { _file, ... }@e:
    {
      inherit _file;
      # A plain structured config is already the result of both projections.
      attrs =
        if
          (e.content ? config || e.content ? options) && !(e.content ? meta || e.content ? config._type)
        then
          e.content.config or { }
        else
          pushDownProperties (configOf e);
    };
  # Each module's options root, beside the file that declared it and its position in the fold.
  declEntry =
    i:
    { _file, content, ... }:
    {
      idx = i;
      file = _file;
      # `optionsOf` in place: the field is a thunk either way, and the call an environment per module
      options = content.options or { };
    };
  # The freeform declarations by KEY, value unforced: a top-level `freeformType` and each module's
  # `_module.freeformType`, one entry per contribution.
  topFreeformEntry = e: {
    inherit (e) _file;
    type = topFreeformOf e.content;
  };
  hasTopFreeform = e: e.content ? freeformType;
  moduleFreeformEntries =
    p:
    # An inline `if`, not `optional`: this runs per module entry, and the curried call costs two thunks each.
    if p.attrs ? _module && (pushDownProperties p.attrs._module) ? freeformType then
      [
        {
          inherit (p) _file;
          type = (pushDownProperties p.attrs._module).freeformType;
        }
      ]
    else
      [ ];
  # The resolved freeform type (the body's `freeform` states the rule it follows).
  resolvedFreeform =
    freeformDeclared:
    let
      candidates = filter (c: c.type != null) freeformDeclared;
      winners = filterOverrides (concatMap (c: dischargeIn c._file c.type) candidates);
    in
    if winners == [ ] then
      null
    else
      mergeTypeDefs "the freeform type" (
        map (w: {
          inherit (w) file;
          inherit (w) value;
        }) winners
      );
  # nixpkgs' `types.optionType.merge`, read over an AUTHORED list (first module first): one
  # definition is its own type, several merge through the declaration type-merge
  # (`mergeDeclaredTypes`, the last authored deciding) and are rebuilt over every definition's module
  # set located at its file (`fixupModuleSets`, as `optionType.merge` calls `fixupOptionType`), and a
  # pair that does not merge is refused by name, its files in authored order. The freeform winners
  # arrive authored. `types.optionType`'s fold is handed its definitions last module first, as every type's merge is, and reverses them
  # before calling this (lib/types.nix), so both readers fold one list one way.
  mergeTypeDefs =
    what: defs:
    if length defs == 1 then
      (head defs).value
    else
      let
        declaredTypes = map (d: d.value) defs;
        decided = mergeDeclaredTypes declaredTypes;
      in
      if decided ? merged then
        fixupModuleSets {
          upTo = decided;
          inherit declaredTypes;
          prior = map (d: {
            inherit (d) file;
            decl.type = d.value;
          }) defs;
        }
      else
        throw "gen-merge: ${what} is defined with types that do not merge (${declaredRefusalText decided}); defined in ${
          concatStringsSep ", " (map (d: d.file) defs)
        }";

  # ── source-class classifier (design spec §0.3 / §3) ────────────────────────
  # Tag a module with the CLASS of its PRE-application source. The class is decided on `m0` (before
  # `callM`), because `callM` applies function and `__functor` modules with the WHOLE
  # `specialArgs // extra` set — nixpkgs application semantics, which byte-mode keeps — so any function
  # module can reach `config` regardless of its visible formals, and the post-application content is
  # always a plain attrset that no longer reveals whether config was reachable.
  #
  # Consequently `builtins.functionArgs` CANNOT prove a function module clean: `args@{ genSchema, ... }:
  # args.config` reports only `genSchema` yet the `@`-binding captures the full argument set, and a bare
  # lambda (`args: args.config`) reports `{ }` — either reads `config` despite its visible formals. So a
  # function module is DIRTY BY DEFAULT; `pureModule` is the author's explicit clean assertion (§5).
  #
  # WHY CLEANLINESS IS DECLARED, NOT DERIVED (ADR-0013: a dependence fact is derived unless derivation
  # is proven impossible, and the proof names what would have to change). "This module reads no
  # fixpoint value" is a dependence fact, and under the whole-set application above it is sealed
  # inside a closure: which attributes of its argument a function body reads is not observable before
  # it runs, and after `callM` the content no longer shows whether `config` was reachable. So the
  # classifier takes the conservative verdict, and the only clean verdict a function can get is the
  # one its author DECLARES with `pureModule` — trusted, never checked.
  # WHAT WOULD HAVE TO CHANGE for the fact to become derivable: apply a function module with ONLY its
  # named formals (`intersectAttrs (functionArgs m) args`) instead of the whole set. A hidden read —
  # `args@{ … }: args.config`, or a bare lambda — then fails loudly (`attribute 'config' missing`)
  # instead of silently seeing `config`, so the formals become the complete read set: a module whose
  # formals name no fixpoint-derived argument is clean BY DERIVATION, and `pureModule` is checked
  # rather than trusted. The price is nixpkgs application parity for `args@`-capturing and bare-lambda
  # modules in whatever scope adopts it, which is why the whole-set application stands.
  #   • attrset (no `__functor`, no `__pureModule`)  → "attrset"   — no body, cannot read anything.
  #   • path                                          → import it, classify the RESULT.
  #   • `__pureModule`-marked wrapper                 → "marked-pure" — tags THIS entry only; the
  #                                                     module's own `imports` classify independently.
  #   • everything else (functions, bare lambdas,     → "dirty".
  #     `__functor` attrsets without the marker)
  classifyModule =
    m0:
    if builtins.isPath m0 then
      classifyModule (import m0)
    else if isAttrs m0 then
      if m0 ? __pureModule then
        "marked-pure"
      else if m0 ? __functor then
        "dirty"
      else
        "attrset"
    else
      "dirty";

  # pureModule (design spec §3 / §5) — the author's clean-module assertion. Wraps a function module in
  # the marker attrset `classifyModule` reads BEFORE `callM` applies it (`callM` applies `__functor`
  # attrsets, so a bare function's cleanliness would be invisible post-application). Contract (§5): the
  # wrapped function reads ONLY its declared formals and EVERY formal resolves from `specialArgs` — the
  # engine TRUSTS the marker. HAZARD (non-local): a formal is unsafe if another module can shadow its
  # NAME into `_module.args`, making it fixpoint-derived rather than specialArgs-sourced — a lying marker
  # then reuses stale values silently (README §pureModule spells out the blast radius). The marker is a
  # DECLARED dependence fact because the engine cannot derive it; the argued impossibility, and the
  # named-formals application that would make it derivable, are stated at `classifyModule`. The tag
  # classifies this wrapper's own content entry marked-pure; entries reached through the module's
  # `imports` classify independently.
  pureModule = f: {
    __pureModule = true;
    __functor = self: f;
  };

  # ── THE MODULE GRAPH (arm F) ────────────────────────────────────────────────────
  # Module imports are graph edges and a module is a node; a diamond is two edges into one node, so a
  # module imported twice contributes once by construction. Node identity is nixpkgs' key rule, split
  # into two namespaces: an explicit `key` and a path module's identity (its own `key`, else its path)
  # share the group `key` (a key that spells a path IS that path's module), and an anonymous module is the group `anon`, keyed
  # `<importer's id>:anon-<n>` (1-based; the importer is the tree itself at the top level). The anon
  # rule is compositional, since an anonymous module under a shared node is itself shared, and
  # injective, since a minted id is length-prefixed. An explicit key spelled like an anonymous one
  # stays apart from it, where nixpkgs merges the two: a named byte-mode boundary (README).
  #
  # A module is identified by its applied result's `key`; a path module without one by its path, as
  # nixpkgs' `unifyModuleSyntax` (`key = toString m.key or key`, the path for a path module). A lambda
  # carries no identity (ADR-0034): the key is data read off the applied result.
  #
  # THE CLOSURE KEYS BY A LOCAL SPELLING OF THAT IDENTITY, and mints only when the graph is read. The
  # merge path needs identity to decide which occurrence is a node and never reads a node, so it pays
  # no minted id: `moduleKeyOf` spells the group as the first character (`k` for the key group, `a`
  # for an anonymous module) and an anonymous module as `a<importer's spelling>:<n>`, the top-level
  # importer spelled `""` and `<n>` 0-based. It is injective by the same argument: the first character separates the
  # groups, and an anonymous spelling reads back as its importer's spelling and `<n>` (digits after
  # the last `:`). So it is a bijection with the minted ids within one tree, and `moduleNodeId` is the
  # map, applied by the family alone (`moduleFamily`).
  #
  # THE SPELLING IS CONTEXT-FREE, deliberately. A string path `"${input}/modules/x.nix"` carries the
  # context of the store path it names, and a key is an identity (it becomes an attribute name and an
  # id segment, both of which refuse a context-carrying string uncatchably). Discarding it is sound
  # here because the context only records that the key's text names a store path the key already
  # holds as text: the spelling is the path, the same as the equivalent path value's `toString`.
  moduleKeyOf =
    importer: i: m0: m:
    if builtins.isPath m0 || isPathString m0 then
      "k" + builtins.unsafeDiscardStringContext (toString (m.key or m0))
    else if (m0.__moduleKey or null) != null then
      "k" + builtins.unsafeDiscardStringContext (toString m0.__moduleKey)
    else if isAttrs m && m ? key then
      "k" + builtins.unsafeDiscardStringContext (toString m.key)
    else
      "a" + importer.key + ":" + toString i;

  # A tree's closure's top: the tree as importer, holding the tree's own module list (`roots`, its
  # import edges, a module named twice included).
  moduleTop =
    let
      # THE IDENTITY-KEYED CLOSURE, the graph's own: one level of it is the modules one importer names,
      # each applied through the caller's `callM`, as the element the closure keys (`moduleKeyOf`).
      # `importer` and `i` locate the element for its minted id; `next` is its imports' elements. It is
      # built only where the graph is read (the family) or where the warm path needs a node's origin; the
      # merge path collects by `moduleClosure` below, which keeps the same order and the same nodes.
      moduleLevel =
        callM: importer: mods:
        prelude.imap0 (
          i: m0:
          let
            m = callM m0;
            self = {
              key = moduleKeyOf importer i m0 m;
              inherit
                importer
                i
                m0
                m
                ;
              next = moduleLevel callM self (importsOf m);
            };
          in
          self
        ) mods;
      moduleTop =
        callM: mods:
        let
          top = {
            key = "";
            roots = moduleLevel callM top mods;
          };
        in
        top;
    in
    moduleTop;

  # ── THE MERGE PATH'S COLLECTION: the same closure, over entries ──────────────────────────────────
  # `moduleClosure specialArgs callM root mods` — every module a tree reaches, one entry `{ m0; _file; content; }` per
  # node, in the closure's order: breadth-first, the first occurrence reached winning. `flat` IS this
  # list, so the module set folded equals the node set minted.
  #
  # An anonymous module never shares a node: its identity is its importer's and its position, and an
  # importer is expanded once. So the only occurrences that can lose are keyed and path ones, and
  # the merge path spells a node key for those alone (`nodeKeyOf`, the key group of `moduleKeyOf`),
  # strictly, where a level holds one. A level with none keeps every entry. A PLAIN LIST, with no
  # path, no module naming `imports`, `require`, `key` or `disabledModules` and no record naming its
  # node (`__moduleKey`, a node key `nodeKeyOf` reads), is its own closure,
  # and most trees are one (a submodule's own module and its definitions): it is collected as its
  # entries alone. Any other list is walked, and then filtered by `removal`.
  #
  # `_file` is an INHERITED attribute along the import edge that reached the node FIRST (Knuth 1968):
  # the importer's resolved file flows down, and a node's own attribution overrides it. Precedence,
  # most specific first: a raw path leaf's own `_file` (the applied `m`; `m._file or m0` falls through
  # to the path for a non-attrset), else its path string (nixpkgs' `unifyModuleSyntax`: `toString
  # m._file or file`), then the entry's own `_file` (pre-application `m0`, then the applied `m`), then
  # the importer's file, then `"<unknown-file>"` at the root (nixpkgs' `unknownModule`, the label
  # `evalModules` gives an anonymous top-level module). Every arm is a string: a `_file` given as a
  # path value is `toString`ed at this one origin, so an inherited child's file is a string because its
  # importer's is (nixpkgs' `toString m._file or file`). So content passed through an unattributed
  # wrapper (`setDefaultModuleLocation F m` = `{ _file = F; imports = [ m ]; }`) is attributed to its
  # IMPORT site `F`, as nixpkgs'
  # `collectStructuredModules` threads `parentFile`. A path module is never attributed to its
  # importer: its own `_file` (a function path module's applied result included), else its path.
  # `_file` stays a thunk, forced only when a file surface is read. An
  # entry's source class is decided on the PRE-application `m0` (design spec §3) where it is read
  # (`srcClassOf`), so collecting a module pays nothing for it.
  #
  # The reservation scope (`reserved`, see `reservedHits`) rides the same edge: an entry carries it
  # only when its importer is scoped, from the importer's own `__reservedKeys` or else the importer's
  # `reserved`. `moduleEntries` takes the importer ENTRY (null at the root) rather than its file, and
  # an off-scope entry is the same three-field record as before, with no `reserved` field: the
  # off-scope path allocates nothing per entry (measured on the hub perf bench, whose
  # `deepSubmodule` alloc gate rejects one added argument or let slot here).
  moduleEntries =
    callM: importer: mods:
    map (
      m0:
      let
        m = callM m0;
      in
      if importer == null then
        {
          inherit m0;
          _file =
            if builtins.isPath m0 || isPathString m0 then
              toString (m._file or m0)
            else
              toString (m0._file or (m._file or "<unknown-file>"));
          content = m;
        }
      else if
        (importer.m0.__reservedKeys or (importer.content.__reservedKeys or (importer.reserved or null)))
        == null
      then
        {
          inherit m0;
          _file =
            if builtins.isPath m0 || isPathString m0 then
              toString (m._file or m0)
            else
              toString (m0._file or (m._file or importer._file));
          content = m;
        }
      else
        {
          inherit m0;
          _file =
            if builtins.isPath m0 || isPathString m0 then
              toString (m._file or m0)
            else
              toString (m0._file or (m._file or importer._file));
          content = m;
          reserved = importer.m0.__reservedKeys or (importer.content.__reservedKeys or importer.reserved);
        }
    ) mods;
  # A node key is an attribute name, which may carry no string context: a path module's store path
  # (or a key computed from one) names its node, and the context is not part of the name.
  # THE RECORD-CHANNEL KEY: a `__functor` module may name its NODE on its
  # record (`__moduleKey`), read before it is applied, and this engine never forces the result's `key`
  # to identify it. Its REFERENCE key is `__keyEq.key` where the record states one (the result's `key`
  # is then the foreign evaluator's own), else the result's `key`; a `disabledModules` item names a
  # record node by its result's `key` (`removal`, nixpkgs' `moduleKey`).
  nodeKeyOf =
    { m0, content, ... }:
    # a path module's key read by presence: `toString`'s argument is then a variable for one stating none
    if builtins.isPath m0 || (builtins.isString m0 && builtins.substring 0 1 m0 == "/") then
      if content ? key then
        "k" + builtins.unsafeDiscardStringContext (toString content.key)
      else
        "k" + builtins.unsafeDiscardStringContext (toString m0)
    else if (m0.__moduleKey or null) != null then
      "k" + builtins.unsafeDiscardStringContext (toString m0.__moduleKey)
    else if isAttrs content && content ? key then
      "k" + builtins.unsafeDiscardStringContext (toString content.key)
    else
      null;
  # THE MERGE PATH MEETS BY A KEY'S MEETING: nixpkgs dedups by the reference
  # key, and two occurrences may share it under two node keys (two declaration nodes of one mark), so
  # the merge path cannot meet by node key. A key `<meeting>#<refinement>` meets every key sharing
  # `<meeting>`. A record states its meeting apart (`__keyEq.meeting`; its reference key, `__keyEq.key`
  # or else the result's `key`, must be `<meeting>#<refinement>`), so its key, which may read the declaration it keys, is
  # demanded only where another occurrence shares its meeting (`a3.refineOf`); a record stating no
  # meeting meets by its result's `key`, as a plain module does. The stated meeting is trusted: a
  # record whose key it does not prefix is refused only where it meets. A key with no `#` is its
  # own meeting (`k<key>`); a meeting is spelled `m<meeting>`, so the two never meet. The arms are
  # `nodeKeyOf`'s, spelled inline, because a call per entry allocates an environment per entry.
  meetKeyOf =
    let
      parts = "k(.*)${builtins.fromJSON "\"\\u0023\""}(.*)";
      meetOf =
        n:
        # the match unbound: a key with no refinement, nearly every key, pays no thunk for it
        if builtins.match parts n == null then n else "m" + builtins.head (builtins.match parts n);
    in
    { m0, content, ... }:
    if builtins.isPath m0 || (builtins.isString m0 && builtins.substring 0 1 m0 == "/") then
      meetOf (
        if content ? key then
          "k" + builtins.unsafeDiscardStringContext (toString content.key)
        else
          "k" + builtins.unsafeDiscardStringContext (toString m0)
      )
    else if (m0.__moduleKey or null) != null && (m0.__keyEq.meeting or null) != null then
      "m" + builtins.unsafeDiscardStringContext (toString m0.__keyEq.meeting)
    else if isAttrs content && content ? key then
      meetOf ("k" + builtins.unsafeDiscardStringContext (toString content.key))
    else
      null;
  # THE KEY COMPARISON (`__keyEq = { subject; decide; }`).
  # `keyedDrop w x` decides an occurrence `x` whose node key the kept entry `w` already holds: `false`
  # drops it. Where neither publishes `__keyEq`, nixpkgs' key rule holds and `x` is dropped. Where
  # either does, the pair is decided, the same in both orders (ADR-0022) wherever both publish one
  # symmetric `decide`, since the kept entry's is applied: only one publishing is refused,
  # `decide w.subject x.subject` true is the one module, and false or a non-boolean is
  # refused by name; a throw inside `decide` propagates. Two occurrences of one spelled path are the one
  # file, so they keep nixpkgs' rule and neither content is read; two different path files sharing an
  # in-file key, or a path sharing its key with a content module, are decided like any other pair. The key is read off the node key, because a path's content
  # need carry no `key`. Bound here, never per level: `moduleLevels` runs once per level of every tree.
  # Every other dropped occurrence is a different module, which the reference loads before it drops it,
  # so it is decided by `removal.walk.lost`.
  isPathModule = m0: builtins.isPath m0 || isPathString m0;
  # ONE binding, so a tree that never meets a refined key pays one thunk.
  # An occurrence's REFINEMENT is its reference key's text after its last `#`. Two occurrences of one
  # meeting whose refinements differ are two keys; both compose, each under the meeting refined by its
  # refinement (`<meeting>#<refinement>`, the reference key itself), and an occurrence equal to an
  # earlier one of its refined key is decided against THAT one (`keyedDrop`). Read only where two
  # occurrences meet.
  a3 = rec {
    # built from its JSON escape: a `#` inside a string would break the purity scan's strip premise
    sep = builtins.fromJSON "\"\\u0023\"";
    # A record's reference key (`__keyEq.key`, else its result's `key`) is forced here only (at a
    # meeting), and it must be `<meeting>#<refinement>`, or a plain key equal to it would never meet it.
    refineOf =
      e:
      let
        record = (e.m0.__moduleKey or null) != null;
        n =
          if !record then
            nodeKeyOf e
          # a record stating its reference key (`__keyEq.key`) is read by it, never by its result's `key`,
          # which is the foreign evaluator's and may differ from it
          else if (e.m0.__keyEq.key or null) != null then
            "k" + builtins.unsafeDiscardStringContext (toString e.m0.__keyEq.key)
          else if isAttrs e.content && e.content ? key then
            "k" + builtins.unsafeDiscardStringContext (toString e.content.key)
          else
            null;
        s = if n == null then null else builtins.match "k(.*)${sep}(.*)" n;
        meeting = e.m0.__keyEq.meeting or null;
      in
      if s == null then
        (
          if record && meeting != null then
            throw "gen-merge: module `${e._file}' states the meeting '${meeting}', and its key is not '${meeting}${sep}<refinement>'. A record's key comparison meets every occurrence of its key's mark-free part: state the key that part names, or no meeting."
          else
            null
        )
      else if record && meeting != null && builtins.head s != meeting then
        throw "gen-merge: module `${e._file}' states the meeting '${meeting}', and its key '${
          builtins.substring 1 (builtins.stringLength n) n
        }' is not '${meeting}${sep}<refinement>'. A record's key comparison meets every occurrence of its key's mark-free part: state the key that part names, or no meeting."
      else
        builtins.elemAt s 1;
    distinctAt = w: x: refineOf w.e != null && refineOf x.e != null && refineOf w.e != refineOf x.e;
    refinedKeyOf = k: e: k + sep + refineOf e;
    # a level's occurrences decided distinct, first per refined key; built only where a meeting is
    # decided distinct
    distinctFirst =
      seen: first: at:
      listToAttrs (
        concatMap (
          x:
          let
            w = seen.${x.k} or first.${x.k};
          in
          if x.k != null && (seen ? ${x.k} || first.${x.k}.p != x.p) && distinctAt w x then
            [
              {
                name = refinedKeyOf x.k x.e;
                value = x;
              }
            ]
          else
            [ ]
        ) at
      );
    noRefined = _: [ { } ];
    # THE GRAPH: the identity-keyed closure spells a collided node key refined for EVERY occurrence, the
    # first included, so its ids do not depend on import order. `C`: the node keys `flat` holds twice.
    collidedOf =
      flat:
      prelude.filterAttrs (_: v: length v > 1) (
        builtins.groupBy (k: k) (
          concatMap (
            e:
            let
              k = nodeKeyOf e;
            in
            if k == null then [ ] else [ k ]
          ) flat
        )
      );
    levelC =
      C: callM: importer: mods:
      prelude.imap0 (
        i: m0:
        let
          m = callM m0;
          k0 = moduleKeyOf importer i m0 m;
          self = {
            key =
              if C ? ${k0} then
                refinedKeyOf k0 {
                  content = m;
                  inherit m0;
                }
              else
                k0;
            inherit
              importer
              i
              m0
              m
              ;
            next = levelC C callM self (importsOf m);
          };
        in
        self
      ) mods;
    topR =
      C: callM: mods:
      let
        top = {
          key = "";
          roots = levelC C callM top mods;
        };
      in
      top;
    # The kept graph of a collection is the unrefined closure, except where that closure is SHORTER
    # than `flat` (two constructions of one node key, which the unrefined closure dedups and nothing
    # else shortens): then it is this one, refined. Each graph reader spells the test inline, so a tree
    # with no such pair never forces this binding. `{ top; graph; }`.
    refinedGraph =
      root: flat: callM: mods:
      let
        t = topR (collidedOf flat) callM mods;
      in
      {
        top = t;
        graph = removal.closeKept flat (removal.rootOrder root t.roots);
      };
  };
  # `chain null`: the refined-key maps of x's level (head) and of every shallower level (tail), built
  # only where a meeting is decided distinct.
  keyedDrop =
    let
      keqOf = e: e.content.__keyEq or (e.m0.__keyEq or null);
      keyedDrop =
        class: callM: chain: w: x:
        let
          k1 = builtins.substring 1 (builtins.stringLength x.k) x.k;
          key = if builtins.substring 0 1 x.k == "m" then k1 + a3.sep + a3.refineOf x.e else k1;
        in
        if isPathModule x.e.m0 && isPathModule w.e.m0 && toString x.e.m0 == toString w.e.m0 then
          false
        else if builtins.substring 0 1 x.k == "m" && a3.distinctAt w x then
          # (a3) two keys of one meeting: x is decided against the first occurrence of its own refined
          # key, in this level or a shallower one, and kept where it is that first
          let
            rk = a3.refinedKeyOf x.k x.e;
            rs = chain null;
            here = builtins.head rs;
            shallower = builtins.filter (d: d ? ${rk}) (builtins.tail rs);
          in
          if shallower != [ ] then
            keyedDrop class callM a3.noRefined (builtins.head shallower).${rk} x
          else if here.${rk}.p == x.p then
            true
          else
            keyedDrop class callM a3.noRefined here.${rk} x
        else if keqOf w.e == null && keqOf x.e == null then
          removal.walk.lost class callM x.e
        else if keqOf w.e == null || keqOf x.e == null then
          throw "gen-merge: modules `${w.e._file}' and `${x.e._file}' share the key '${key}', and only `${
            if keqOf w.e != null then w.e._file else x.e._file
          }' publishes a key comparison (`__keyEq'). One key is one declaration: publish the comparison on both, or give them different keys."
        else
          let
            same = (keqOf w.e).decide (keqOf w.e).subject (keqOf x.e).subject;
          in
          if same == true then
            removal.walk.lost class callM x.e
          else if same == false then
            throw "gen-merge: modules `${w.e._file}' and `${x.e._file}' share the key '${key}' and are not equal under its key comparison (`__keyEq'). One key is one declaration: give them different keys, or import one of them."
          else
            throw "gen-merge: the key comparison (`__keyEq.decide') of key '${key}' returned ${builtins.typeOf same}, not a boolean. `decide' answers whether two occurrences of one key are one module: true or false.";
    in
    keyedDrop;
  # Whether an entry names a node key: `nodeKeyOf e != null`, with a record answered by its `__moduleKey`'s presence
  # (`nodeKeyOf` reads a non-path record's `__moduleKey` first, and a path has none), so no record's key text is built
  # to answer it. A level reads that text only once it is keyed, in `first` (`meetKeyOf`), as a record's reference key
  # is read only at a meeting. Every other entry is asked by `nodeKeyOf`, whose text forces a path's or a content
  # `key`'s as nixpkgs' `unifyModuleSyntax` does.
  # `nodeKeyOf`'s arms are spelled in place over the same destructured entry (a call per entry allocates an environment
  # per entry), its record arm answered by the first test; the key text is still built and compared, so it forces what
  # `nodeKeyOf` forces. Its path test is a hot site of the leaf predicates' law: `isPathString` spelled in place.
  namesNodeKey =
    { m0, content, ... }:
    (m0.__moduleKey or null) != null
    || (
      if builtins.isPath m0 || (builtins.isString m0 && builtins.substring 0 1 m0 == "/") then
        (
          if content ? key then
            "k" + builtins.unsafeDiscardStringContext (toString content.key)
          else
            "k" + builtins.unsafeDiscardStringContext (toString m0)
        ) != null
      else
        # `content ? key` is total (false on a value that is not an attribute set), so it is the record test
        content ? key && ("k" + builtins.unsafeDiscardStringContext (toString content.key)) != null
    );
  # Whether a keyed level holds exactly one entry naming a node key. The level's head decides the scan, so no level is
  # copied once per entry: a keyed head whose successor visibly names a key (a content `key` or a `__moduleKey`, read
  # by presence alone; `filter`'s path forces both texts in `first`) answers at once, with no copy of a long keyed
  # level; any other keyed head scans its tail once; an unkeyed head is scanned by index and stops at the second keyed
  # entry, so no entry past it has its key text built twice (once here, once in `meetKeyOf`).
  loneKeyed =
    l:
    if namesNodeKey (head l) then
      !(
        length l > 1
        && ((builtins.elemAt l 1).content ? key || ((builtins.elemAt l 1).m0.__moduleKey or null) != null)
      )
      && !(any namesNodeKey (tail l))
    else
      let
        n = length l;
        go =
          i: c:
          if i == n then
            c == 1
          else if namesNodeKey (builtins.elemAt l i) then
            c == 0 && go (i + 1) 1
          else
            go (i + 1) c;
      in
      go 1 0;
  moduleLevels =
    let
      # THE SEAL-DECIDED FOLD (`__keyEq.onDistinct = "refuse-on-conflict"`, the one value; `moduleSyntaxChecked`
      # refuses any other). One binding, never per level: a level allocates none of it, and an evaluation one thunk.
      keyFold = rec {
        composes = e: ((e.m0.__keyEq or null).onDistinct or null) == "refuse-on-conflict";
        # A distinct construction is kept unless its record's `conflicts` says it collides with a kept one, which
        # is refused by name.
        refusesOn =
          r: x:
          (x.e.m0.__keyEq.onDistinct or null) == "refuse-on-conflict"
          && composes r.e
          && x.e.m0.__keyEq.conflicts r.e.m0.__keyEq.subject x.e.m0.__keyEq.subject;
        sameConstructionIn =
          class: callM: r: x:
          if composes r.e then
            let
              same = r.e.m0.__keyEq.decide r.e.m0.__keyEq.subject x.e.m0.__keyEq.subject;
            in
            if builtins.isBool same then
              same
            else
              throw "gen-merge: the key comparison (`__keyEq.decide') of `${x.e._file}' returned ${builtins.typeOf same}, not a boolean."
          else if a3.distinctAt r x then
            false
          else
            !(keyedDrop class callM a3.noRefined r x);
      };
      moduleLevels =
        class: callM: seen: level:
        if level == [ ] then
          [ ]
        # a level naming no node key drops nothing and meets nothing: it is its own kept list, binds none of the
        # keyed level's `at`, `first`, `opt` and `kept`, and hands `seen` on unchanged
        else if !(any namesNodeKey level) then
          level
          ++ moduleLevels class callM seen (
            concatMap (
              { content, ... }@e:
              # an entry stating neither `imports` nor `require` imports nothing (`importsOf` is `[ ]`), so no walk is
              # built for it and nothing is bound per entry (nixpkgs 6d6a008, d55f650)
              if !(content ? imports || content ? require) then
                [ ]
              else if e ? dis then
                removal.walk.keptEntries e.dis callM e (importsOf content)
              else
                moduleEntries callM e (importsOf content)
            ) level
          )
        else
          let
            at = prelude.imap0 (p: e: {
              inherit p e;
              k = meetKeyOf e;
            }) level;
            # `listToAttrs` keeps a name's FIRST occurrence: the level's first entry per node key
            first = listToAttrs (
              concatMap (
                x:
                if x.k == null then
                  [ ]
                else
                  [
                    {
                      name = x.k;
                      value = x;
                    }
                  ]
              ) at
            );
            # A record publishing `__keyEq.onDistinct = "refuse-on-conflict"` (gen-schema's kinds and plain bases;
            # never an aspect core) is decided against EVERY construction its key has kept, in collection order, by
            # its `decide`: equal to one of them is that construction reached again and is dropped; otherwise its
            # `conflicts` against a kept one is refused by name, and a construction distinct from all is kept.
            # `seen."~"` carries a key's kept constructions into deeper levels.
            opt =
              builtins.foldl'
                (
                  acc: x:
                  # the collision pre-check FIRST: a lone first holder (no deeper holder, first in its level) is
                  # kept without a fold step and without reading its record; it is the level's `first`, which every
                  # later occurrence of its key reads as a rep
                  if x.k == null || (!(seen ? ${x.k}) && first.${x.k}.p == x.p) then
                    acc
                  else if !((x.e.m0.__keyEq.onDistinct or null) == "refuse-on-conflict") then
                    acc
                  else
                    let
                      # the level's first holder of the key is a rep too where it does not compose (a plain module or
                      # a record stating the key without opting in), so the pair is decided, never skipped
                      rs =
                        acc.reps.${x.k} or (
                          ((seen."~" or { }).${x.k} or (if seen ? ${x.k} then [ seen.${x.k} ] else [ ]))
                          ++ (if !(seen ? ${x.k}) && first.${x.k}.p != x.p then [ first.${x.k} ] else [ ])
                        );
                      dup = any (r: keyFold.sameConstructionIn class callM r x) rs;
                      clash = if dup then [ ] else builtins.filter (r: keyFold.refusesOn r x) rs;
                    in
                    if clash != [ ] then
                      throw "gen-merge: modules `${(builtins.head clash).e._file}' and `${x.e._file}' share the key '${
                        builtins.substring 1 (builtins.stringLength x.k) x.k
                      }' and are two constructions its key comparison (`__keyEq') refuses to compose. One key is one declaration: give them different keys, or import one of them."
                    else
                      {
                        reps = acc.reps // {
                          ${x.k} = if dup then rs else rs ++ [ x ];
                        };
                        keep = acc.keep // {
                          ${toString x.p} = !dup;
                        };
                      }
                )
                {
                  reps = { };
                  keep = { };
                }
                at;
            # A level holding ONE keyed entry and reached with nothing seen drops nothing: every unkeyed entry is
            # kept, and the keyed one is its key's first holder (`meetKeyOf` names a key only where `nodeKeyOf`
            # does), so the level is its own kept list without the per-entry tests. The scan stops at the second
            # keyed entry.
            kept =
              if seen == { } && loneKeyed level then
                level
              else
                let
                  keep = filter (
                    x:
                    x.k == null
                    || (
                      if !(seen ? ${x.k}) && first.${x.k}.p == x.p then
                        true
                      else if (x.e.m0.__keyEq.onDistinct or null) == "refuse-on-conflict" then
                        opt.keep.${toString x.p} or true
                      else if seen ? ${x.k} || first.${x.k}.p != x.p then
                        keyedDrop class callM (
                          _: [ (a3.distinctFirst seen first at) ] ++ (seen."" or (_: [ ])) null
                        ) (seen.${x.k} or first.${x.k}) x
                      else
                        true
                    )
                  ) at;
                in
                # the level's decision rides its first kept entry, for a later walk of the
                # environment to re-apply along (`removal.closure` over `{ flat; }`); only this, the slow branch, records
                map (
                  x:
                  if x.p == (head keep).p && !(x.e ? dis) then
                    x.e
                    // {
                      inherit at seen first;
                      kept = keep;
                    }
                  else
                    x.e
                ) keep;
          in
          kept
          # the EARLIEST holder of a node key stays its holder (`first // seen`): a later level's first of
          # a key is itself decided against it, and must never replace it. The
          # refined-key chain under "" is this level's, which already holds every shallower one.
          ++
            moduleLevels class callM
              (
                first
                // seen
                // {
                  # one lazy attribute: the deeper levels' reps are forced only where a later occurrence collides
                  "~" = (seen."~" or { }) // opt.reps;
                  "" = _: [ (a3.distinctFirst seen first at) ] ++ (seen."" or (_: [ ])) null;
                }
              )
              (
                concatMap (
                  { content, ... }@e:
                  if e ? dis then
                    removal.walk.keptEntries e.dis callM e (importsOf content)
                  # an entry stating neither `imports` nor `require` imports nothing, so no walk is built for it
                  else if !(content ? imports || content ? require) then
                    [ ]
                  else
                    moduleEntries callM e (importsOf content)
                ) kept
              );
    in
    moduleLevels;
  # `root.collected`, where present, is read INSTEAD of `mods`: every caller builds it as `mods` rotated by the
  # own-module count (`childTree`). A root whose `collected` is not that permutation of `mods` drops or invents
  # modules silently, so a caller holding other modules (a re-evaluation) passes no `collected`.
  #
  # `moduleClosureWith class`: the collection under an evaluation's stated `class`, which only the removal walk's load
  # check reads (`removal.walk.checked`). `moduleClosure` is its null specialisation, bound once, so a tree stating no
  # class applies the collection to its four arguments and pays nothing per evaluation for a class it never states.
  moduleClosure = moduleClosureWith null;
  moduleClosureWith =
    class: specialArgs: callM: root: mods:
    let
      plain =
        if root ? collected then moduleEntries callM root root.collected else moduleEntries callM root mods;
    in
    if
      all (m0: !(builtins.isPath m0 || (builtins.isString m0 && builtins.substring 0 1 m0 == "/"))) mods
      && all (
        e:
        !(
          # published as `moduleSyntax.closure` (lib/default.nix), spelled here as `?` tests: a list read
          # here costs a thunk per module entry, and a let slot for it one per evaluation
          e.content ? disabledModules
          || e.content ? imports
          || e.content ? key
          || e.content ? require
          || (e.m0.__moduleKey or null) != null
        )
      ) plain
    then
      plain
    else
      removal.closure specialArgs class callM root mods plain;

  # ── MODULE REMOVAL (`disabledModules`): the reference's `collectModules`, in the one collection ──────
  # The reference loads every OCCURRENCE of the import tree (`collectStructuredModules`, no dedup),
  # gathers every occurrence's `disabledModules`, resolves each item to a module key, and then closes
  # the tree with each occurrence whose key is named dropped, its imports with it (`filterModules`).
  # Here the first-occurrence walk (`moduleLevels`) is the collection, and removal is one more
  # predicate on its levels:
  #   - the walk's result `u` is the collection unless one of its modules states `disabledModules`;
  #   - otherwise the occurrences are walked (`occurrences`), every one is load-checked as the
  #     reference loads it (`checked`), the key set is gathered from all of them (`keysOf`), and the
  #     levels are walked again over the entries whose key is not named (`keptEntries`).
  # A LOSING occurrence that is not the same file is a different module, so the clean walk decides it
  # in `lost`: it is load-checked with its imports, and where one of them states `disabledModules` it
  # stays in `u`, so `u` states it and the collection is walked again, where it loses.
  #
  # THE NAME COMPARISON MINTS NOTHING (ADR-0034). A module's reference key is the spelling this engine
  # already identifies it by: a path's string (its own `key` where it states one) or a set's `key` is
  # `moduleKeyOf`'s key group with its `k` stripped, and an anonymous module is
  # `<importer's key>:anon-<n>` (1-based, the top importer `""`), the coordinates `moduleCoords` mints
  # from, spelled over keys rather than ids. So a name compares two spellings of one coordinate. The
  # one point where two modules share a spelling, an explicit key written `:anon-<n>` beside anonymous
  # module n, is one module in the reference too, and it is decided here as the reference decides it.
  # Matching is string equality on the context-free spelling, so an item whose key is not a string
  # names nothing (the reference's `elem 123 [ "123" ]`).
  #
  # The removal's entries carry `nk` (their reference key) and `dis` (the key set), so a reader that
  # pairs the collection with the identity-keyed closure filters it by the same set (`closeKept`), and
  # a clean collection is told apart by its head alone. ONE top-level binding (one load thunk); the
  # first collection that walks forces its seven attributes, and the walk's own helpers are one of
  # them (`walk`), built only where a module states `disabledModules` or loses its key.
  removal =
    let
      # The closure from a start set: ONE `genericClosure`, a FIFO work list, so it is breadth-first,
      # imports are yielded in declaration order and the first occurrence reached wins, as nixpkgs'
      # `filterModules`. A losing occurrence takes its imports with it. The done-set is the finite set of
      # node keys, so a keyed or path import cycle closes (nixpkgs overflows there: a named byte-mode
      # boundary). Data that mints fresh keys without bound is non-well-founded and still diverges.
      closeModules =
        startSet:
        builtins.genericClosure {
          inherit startSet;
          operator = e: e.next;
        };
    in
    rec {
      # THE ROOT'S LEVEL. nixpkgs hands each own module of a once-declared type through
      # `setDefaultModuleLocation`, a wrapper at the head of the tree's top level that names no definition:
      # its two effects are the file its import inherits (the root's `_file`) and the level
      # it sits at. A breadth-first queue whose head is k wrappers, each importing one own module, is the
      # same queue, once the top level is popped, as one starting with the top level's other modules and
      # then the k own modules: so the level is an ORDER of the top level, read after each module's
      # coordinate is assigned, and mints no node. k is the count of the type's own modules, read off the nesting
      # record a located root carries (`nests`, `childTree`), so building the root allocates no count. The merge
      # path's collection reads the root's `collected`, the same rotation built where the two halves are still apart;
      # a reader of the indexed, authored list (the graph, the anchors, the removal walk) rotates it here. Bound in
      # this record and not at the top level (one load thunk less): every reader pairs it with `closeKept` on the
      # same list.
      rootOrder =
        root: xs:
        let
          k = length (root.nests.modules or [ ]);
          l = length xs;
        in
        if k == 0 then
          xs
        else
          prelude.genList (i: prelude.elemAt xs (if i + k < l then i + k else i + k - l)) l;
      # the reference's `checkModule`, in its words
      classOk =
        class: e:
        class == null
        || (e.content._class or null) == null
        || e.content._class == class
        || throw "gen-merge: The module `${e._file}` (class: ${builtins.toJSON e.content._class}) cannot be imported into a module evaluation that expects class ${builtins.toJSON class}.";
      # The collection of a module list whose top level is `plain`. Every argument of a call here is a
      # variable, `none` and `statesNone` included, since a literal there is a thunk per call: the
      # walk's result is the one binding the clean path pays.
      none = { };
      statesNone = e: !(e.content ? disabledModules);
      closure =
        specialArgs: class: callM: root: mods: plain:
        if isAttrs plain then
          # a later walk of the environment, re-applying along the first walk's decision `flat` (`plain` is the guard's
          # record, handed whole so the call passes no selected argument, or a pass fold's copy of its `closure`):
          # its kept entries in order, each recorded level's decision (`at`, `seen`, `first`, `kept`) on that level's
          # first kept entry. `prev` lists, per level this walk re-applied keyed, the decision's `first` beside this
          # walk's own `level`, so every key a level reads is held as this walk holds it, and every dropped occurrence
          # is decided against this walk's own holder: the same path (`keyedDrop`'s first arm, the one drop a shared
          # decision makes). Any difference walks in full, as base does.
          let
            flat = (plain.closure or plain).flat;
            # an entry stating neither `imports` nor `require` imports nothing, so no walk is built for it
            next = concatMap (
              { content, ... }@e:
              if !(content ? imports || content ? require) then [ ] else moduleEntries callM e (importsOf content)
            );
            fill =
              n: prev:
              {
                at,
                seen,
                first,
                kept,
                ...
              }:
              level:
              if
                map meetKeyOf level == map (x: x.k) at
                # every key the level reads: held as this walk holds it, and a dropped one decided by `keyedDrop`'s first
                # arm, which reads no key comparison
                && all (
                  {
                    p,
                    k,
                    ...
                  }:
                  k == null
                  || (
                    (seen ? ${k}) == any (x: x.first ? ${k}) prev
                    && (
                      !(seen ? ${k}) && first.${k}.p == p
                      || (
                        let
                          x = builtins.elemAt level p;
                          w =
                            if seen ? ${k} then
                              let
                                g = prelude.last (filter (g: g.first ? ${k}) prev);
                              in
                              builtins.elemAt g.level g.first.${k}.p
                            else
                              builtins.elemAt level first.${k}.p;
                        in
                        isPathModule x.m0 && isPathModule w.m0 && toString x.m0 == toString w.m0
                      )
                    )
                  )
                ) at
              then
                # the top level's `kept` is re-emitted only where it dropped: a top level kept whole is read by position
                # (`moduleOwn.definitions`' `idx`), so its copy would be paid by every re-walk and read by none
                map (
                  { p, ... }:
                  if n == 0 && p == (head kept).p && length kept != length at then
                    builtins.elemAt level p // { inherit kept; }
                  else
                    builtins.elemAt level p
                ) kept
                ++ steps (n + length kept) ([ { inherit first level; } ] ++ prev) (
                  next (map ({ p, ... }: builtins.elemAt level p) kept)
                )
              else
                [ { left = true; } ];
            steps =
              n: prev: level:
              if level == [ ] then
                (if n == length flat then [ ] else [ { left = true; } ])
              else if n >= length flat then
                # a level the first walk dropped whole: every occurrence decided against this walk's own holder, by the
                # same path
                (
                  if
                    all (
                      e:
                      let
                        k = meetKeyOf e;
                        g = prelude.last (filter (g: g.first ? ${k}) prev);
                        w = builtins.elemAt g.level g.first.${k}.p;
                      in
                      k != null
                      && builtins.substring 0 1 k == "k"
                      && any (x: x.first ? ${k}) prev
                      && isPathModule e.m0
                      && isPathModule w.m0
                      && toString e.m0 == toString w.m0
                    ) level
                  then
                    [ ]
                  else
                    [ { left = true; } ]
                )
              else if (builtins.elemAt flat n) ? kept then
                fill n prev (builtins.elemAt flat n) level
              else if any namesNodeKey level then
                # kept whole and keyed: a lone keyed level reached with nothing held
                (
                  if prev == [ ] && loneKeyed level then
                    level
                    ++ steps (n + length level) [
                      {
                        first.${meetKeyOf (head (filter namesNodeKey level))}.p = 0;
                        level = filter namesNodeKey level;
                      }
                    ] (next level)
                  else
                    [ { left = true; } ]
                )
              else
                level ++ steps (n + length level) prev (next level);
            u = steps 0 [ ] (
              if root ? collected then moduleEntries callM root root.collected else moduleEntries callM root mods
            );
          in
          # a pass's fold (`plain ? left`) judges the walk itself, so its fallback starts from the fold's own frame and a
          # departing pass adds no call frame to the pass chain
          if plain ? left || builtins.catAttrs "left" u == [ ] && all statesNone u then
            u
          else
            (if class == null then moduleClosure else moduleClosureWith class) specialArgs callM root mods
        else
          let
            u = moduleLevels class callM none plain;
          in
          if all statesNone u then
            u
          else
            let
              occ = walk.occurrences callM (walk.occurrenceLevel callM root mods);
              dis = walk.keysOf (specialArgs.modulesPath or "") occ;
            in
            builtins.seq (walk.checked class occ) (
              moduleLevels class callM { } (walk.keptEntries dis callM root mods)
            );
      # Whether a collection removed anything: every module of a non-empty tree removed, or a removal's
      # entries carrying a non-empty key set.
      removes = flat: mods: if flat == [ ] then mods != [ ] else (head flat).dis or { } != { };
      # The identity-keyed closure from `startSet`, filtered by the key set `flat` was collected with.
      closeKept =
        flat: startSet:
        if flat == [ ] then
          [ ]
        else if (head flat).dis or { } == { } then
          closeModules startSet
        else
          let
            dis = (head flat).dis;
            # a record-keyed node is named by its result's `key`, the one a removal item states and a foreign
            # evaluator keys by; one with no result key is named positionally, as nixpkgs names it
            nk =
              g:
              if (g.m0.__moduleKey or null) != null && g.m ? key then
                builtins.unsafeDiscardStringContext (toString g.m.key)
              else if (g.m0.__moduleKey or null) == null && builtins.substring 0 1 g.key == "k" then
                builtins.substring 1 (builtins.stringLength g.key) g.key
              else
                "${if g.importer.key == "" then "" else nk g.importer}:anon-${toString (g.i + 1)}";
            keep = filter (g: !(dis ? ${nk g}));
          in
          builtins.genericClosure {
            startSet = keep startSet;
            operator = g: keep g.next;
          };
      # The removal's own walk, read only where a module states `disabledModules` or loses its key to a
      # different module: one attribute, so a clean collection builds none of it.
      walk = rec {
        # an item's key, the reference's `isDisabled`'s `moduleKey`, verbatim
        disabledKeyOf =
          modulesPath: file: m:
          if builtins.isString m then
            (if builtins.substring 0 1 m == "/" then m else toString modulesPath + "/" + m)
          else if isConvertible m then
            (
              if m ? key && m.key != toString m then
                throw "gen-merge: Module `${file}` contains a disabledModules item that is an attribute set that can be converted to a string (${toString m}) but also has a `.key` attribute (${m.key}) with a different value. This makes it ambiguous which module should be disabled."
              else
                toString m
            )
          else if isAttrs m && m ? key then
            m.key
          else if isAttrs m then
            throw "gen-merge: Module `${file}` contains a disabledModules item that is an attribute set, presumably a module, that does not have a `key` attribute. This means that the module system doesn't have any means to identify the module that should be disabled. Make sure that you've put the correct value in disabledModules: a string path relative to modulesPath, a path value, or an attribute set with a `key` attribute."
          else
            throw "gen-merge: Each disabledModules item must be a path, string, or a attribute set with a key attribute, or a value supported by toString. However, one of the disabledModules items in `${file}` is none of that, but is of type ${builtins.typeOf m}.";
        # the reference's `isConvertibleWithToString`
        isConvertible =
          x:
          builtins.isString x
          || builtins.isPath x
          || (isAttrs x && (x ? __toString || x ? outPath))
          || builtins.elem (builtins.typeOf x) [
            "null"
            "int"
            "float"
            "bool"
          ]
          || (isList x && all isConvertible x);
        # The key set the occurrences name, `modulesPath` resolving a relative string.
        keysOf =
          modulesPath: occ:
          listToAttrs (
            concatMap (
              e:
              if e.content ? disabledModules then
                concatMap (
                  item:
                  let
                    k = disabledKeyOf modulesPath e._file item;
                  in
                  if builtins.isString k then
                    [
                      {
                        name = builtins.unsafeDiscardStringContext k;
                        value = true;
                      }
                    ]
                  else
                    [ ]
                ) e.content.disabledModules
              else
                [ ]
            ) occ
          );
        # THE OCCURRENCES the reference loads, from a start set: one entry per occurrence, up to two
        # spellings of one module. An occurrence of a file is that file (`f<path>`), whose imports are the
        # same wherever it is reached; a keyed set is one per key, importer and position
        # (`s<key>@<importer>:<i>`), its importer spelled by node (a file, else its key, else its
        # occurrence), so a keyed import cycle closes, where the reference overflows; an anonymous module
        # is its importer's occurrence and its position.
        occurrences =
          callM: start:
          builtins.genericClosure {
            startSet = start;
            operator = e: occurrenceLevel callM e (importsOf e.content);
          };
        occurrenceLevel =
          callM: importer: mods:
          let
            ik = if importer == null then "" else importer.key;
            node =
              if importer == null then
                ""
              else if isPathModule importer.m0 then
                importer.key
              else if isAttrs importer.content && importer.content ? key then
                "s" + builtins.unsafeDiscardStringContext (toString importer.content.key)
              else
                importer.key;
          in
          # Unordered by the root (`rootOrder`), and so nixpkgs' order: nixpkgs gathers `disabledModules`
          # in `collectStructuredModules`, a pre-order walk in AUTHORED order in which an own module's
          # location wrapper holds that module's authored slot. Rotating the occurrences would be wrong.
          prelude.imap0 (
            i: e:
            e
            // {
              key =
                if isPathModule e.m0 then
                  "f" + builtins.unsafeDiscardStringContext (toString e.m0)
                else if isAttrs e.content && e.content ? key then
                  "s" + builtins.unsafeDiscardStringContext (toString e.content.key) + "@${node}:${toString i}"
                else
                  "a${ik}:${toString i}";
            }
          ) (moduleEntries callM importer mods);
        # The reference's load-time checks over occurrences: `unifyModuleSyntax`'s (`moduleSyntaxChecked`)
        # and `checkModule`'s, which reads the evaluation's `class` alone. A caller's `specialArgs._class`
        # is the `_class` argument a module reads, never the class it is held to, so `specialArgs` is not
        # in scope here.
        checked = class: occ: all (e: isAttrs (moduleSyntaxChecked e) && classOk class e) occ;
        # A losing occurrence `e` of the clean walk: loaded with its imports, and kept where one of them
        # states `disabledModules` (see above). The removal's walk (whose entries carry `dis`) has loaded
        # every occurrence already, and drops it.
        lost =
          class: callM: e:
          if e ? dis then
            false
          else
            let
              occ = occurrences callM [ (e // { key = "l"; }) ];
            in
            builtins.seq (checked class occ) (any (o: o.content ? disabledModules) occ);
        # An entry's reference key, its importer's given (`""` at the top).
        nixKeyOf =
          pk: i: e:
          if isPathModule e.m0 then
            builtins.unsafeDiscardStringContext (toString (e.content.key or e.m0))
          else if isAttrs e.content && e.content ? key then
            builtins.unsafeDiscardStringContext (toString e.content.key)
          else
            "${pk}:anon-${toString (i + 1)}";
        # `moduleEntries`, without the entries whose key `dis` names.
        keptEntries =
          dis: callM: importer: mods:
          let
            pk = if importer == null then "" else importer.nk;
            es = prelude.imap0 (
              i: e:
              let
                nk = nixKeyOf pk i e;
              in
              if dis ? ${nk} then [ ] else [ (e // { inherit nk dis; }) ]
            ) (moduleEntries callM importer mods);
          in
          # rotated before the filter, so the count is the authored one; only a located root (never an
          # importing entry) pays for the rotation, the walk's other importers read `es` as it is
          if importer ? nests then concatLists (removal.rootOrder importer es) else concatLists es;
        # The key set an evaluation removed by, off its collection, its modules and its arguments. Collected
        # from a null root even in a nested tree: a key never reads a file, and the one refusal naming one
        # (`disabledKeyOf`) was raised first by `closure`, over the same occurrences.
        keysOfTree =
          specialArgs: callM: flat: mods:
          if flat != [ ] then
            (head flat).dis or { }
          else if mods == [ ] then
            { }
          else
            keysOf (specialArgs.modulesPath or "") (occurrences callM (occurrenceLevel callM null mods));
      };
    };
  # An entry's source class: a hand-built entry states it, a collected one is classified on demand.
  srcClassOf = e: e.srcClass or (classifyModule e.m0);

  # THE TWO COLLECTIONS AGREE, checked node by node where the graph is read (never on a merge):
  # `flat` (the merge path's level walk) and the identity-keyed `genericClosure` are argued to be the
  # same nodes in the same order, and a graph reader pairs them by index, so every index is checked
  # before it is paired: the same group, the same node key on the key group, and the same source
  # shape (a path's string, an attrset's names, else its type). `alignedGraph` returns the graph or
  # refuses by name, naming the first index that disagrees.
  alignedGraph =
    let
      moduleShape =
        m0:
        if builtins.isPath m0 || isPathString m0 then
          "p" + builtins.unsafeDiscardStringContext (toString m0)
        else if isAttrs m0 then
          "a" + concatStringsSep "," (attrNames m0)
        else
          builtins.typeOf m0;
      alignedGraph =
        what: flat: graph:
        let
          n = length flat;
          agrees =
            i:
            let
              e = builtins.elemAt flat i;
              g = builtins.elemAt graph i;
              k = nodeKeyOf e;
            in
            (
              if k == null then
                builtins.substring 0 1 g.key == "a"
              # a node the kept graph spells refined ((a3), `a3.refinedGraph`) agrees by its refinement
              else
                k == g.key
                || (
                  let
                    r = a3.refineOf e;
                  in
                  r != null && g.key == k + a3.sep + r
                )
            )
            && moduleShape e.m0 == moduleShape g.m0;
          bad = filter (i: !(agrees i)) (prelude.genList (i: i) n);
        in
        if length graph != n then
          throw "gen-merge: ${what} reads ${toString (length graph)} module nodes where the tree collected ${toString n}; the two collections of one module set disagree"
        else if bad != [ ] then
          throw "gen-merge: ${what} pairs module node ${toString (head bad)} with a different module than the tree collected there; the two collections of one module set disagree"
        else
          graph;
    in
    alignedGraph;

  # THE FAMILY a minting tree publishes (`nta.modules`): one child per closure entry, grouped by
  # namespace, minted only when the family is read. Its ids come from the identity-keyed closure
  # (`moduleTop`), paired with the merge path's entries by index after `alignedGraph` has checked
  # every index; its content is the merge path's own entry, shared rather than applied again. Each seed
  # addresses its entry's `m0` in the host attribute `definitions`, whose last list is the tree's
  # closure (`knotDefinitions`, after the nested family's lists); each position record
  # discriminates the node by data (`mode = "module"`) and carries what the node
  # answers, off the host's record: its entry and the ids its imports identify to.
  moduleFamily =
    let
      # An element's `nta` coordinates in its tree, and its minted id. An anonymous module's key names
      # its importer's minted id, which is the element that reached it (`importer`), or the tree.
      moduleCoords =
        treeId: e:
        if builtins.substring 0 1 e.key == "k" then
          {
            group = "key";
            key = builtins.substring 1 (builtins.stringLength e.key) e.key;
          }
        else
          {
            group = "anon";
            key = "${
              if e.importer.key == "" then treeId else moduleNodeId treeId e.importer
            }:anon-${toString (e.i + 1)}";
          };
      moduleNodeId =
        treeId: e:
        let
          c = moduleCoords treeId e;
        in
        scope.mintNtaId {
          host = treeId;
          name = "modules";
          inherit (c) group key;
        };
      moduleFamily =
        treeId: defIndex: flat: kg:
        let
          inherit (kg) top;
          graph = alignedGraph "the module family of `${treeId}'" flat kg.graph;
          n = length flat;
          indexed = prelude.genList (
            i:
            let
              g = builtins.elemAt graph i;
            in
            {
              inherit i g;
              e = builtins.elemAt flat i;
              c = moduleCoords treeId g;
            }
          ) n;
          groupOf =
            grp: f:
            listToAttrs (
              concatMap (
                x:
                if x.c.group == grp then
                  [
                    {
                      name = x.c.key;
                      value = f x;
                    }
                  ]
                else
                  [ ]
              ) indexed
            );
          byGroup = f: {
            key = groupOf "key" f;
            anon = groupOf "anon" f;
          };
        in
        {
          roots = map (moduleNodeId treeId) top.roots;
          product = byGroup (x: [
            {
              attr = "definitions";
              def = defIndex;
              at = [
                x.i
                "m0"
              ];
            }
          ]);
          positions = byGroup (x: {
            mode = "module";
            member = null;
            inherit (x.e) _file content;
            srcClass = srcClassOf x.e;
            imports = map (moduleNodeId treeId) x.g.next;
          });
        };
    in
    moduleFamily;

  # ── warm re-eval decision layer (design spec §§1-2) ─────────────────────────
  # The opt-in warm path reuses the previous eval's declared-leaf values/provenance for locs PROVABLY
  # untouched by an edit (an appended module list) and re-merges the rest inside the normal fixpoint.
  # `warmDecide` is the PURE decision half (no splicing): given the flattened module list + the EDITED
  # tail-count + the merged decl tree, it builds the bipartite contribution relation (which declared
  # leaves an edit can perturb), the coarse freeform-reuse flag, and the disabledModules refusal, then
  # hands the relation to gen-memo (`memo.warmDecision`, ADR-0008 item 2) for the reuse DECISION.
  # `mergeTree` consumes the resulting `isClean` to gate per-leaf splicing (spec §2). Testable in
  # isolation through the core seam.

  # Declared LEAVES of ONE option-decl tree — walk to `isOptLeaf` (typed registries / scalar leaves
  # included; untyped groups recurse), each loc beside the DESCRIPTOR declared there. One descent
  # with two views: `declLeafPaths` below is its loc projection (the granularity of both the
  # footprint and the splice gate), and the deprecation report reads the same entries' descriptors.
  # Two descents would be two answers to "which locs are declared leaves" that can drift apart —
  # the same reason the portable-subset lint consumes the engine's own predicates rather than its
  # own copies. Only the SPINE is walked: an entry's `opt` is the descriptor thunk, unforced here.
  # `evalModuleTree`'s `declarationGuard` is the one second descent, and it is deliberate: routing
  # the guard through this list builds and forces a loc per declared leaf that nothing reads, and a
  # boolean walk over the same branches recovers that cost. The price is that the guard's depth is
  # its own; `ci/tests-error.nix` pins it with a key set read three groups down.
  declLeafEntries =
    tree:
    let
      go =
        loc: t:
        concatMap (
          k:
          let
            v = t.${k};
            lk = loc ++ [ k ];
          in
          if isOptLeaf v then
            [
              {
                path = lk;
                opt = v;
              }
            ]
          else if isAttrs v && !(v ? _type) && !(v ? type && v ? outPath && v.type == "derivation") then
            go lk v
          else
            [ ]
        ) (attrNames t);
    in
    go [ ] tree;

  # Declared-leaf locs of ONE option-decl tree — the loc projection of the walk above.
  declLeafPaths = tree: map (e: e.path) (declLeafEntries tree);

  # DEF footprint of one module's config, guided by the merged decl tree — the lint's discharge-based
  # descent (lib/lint.nix `descend`), but recording PATHS, not order-probes: it pushes config-node
  # properties down at each DECLARED-GROUP level and STOPS at a declared leaf (records `onDecl = true`)
  # or an undeclared key (records `onDecl = false` — a freeform contribution). It NEVER forces a leaf
  # value — only the config SPINE (keys), bounded by the module's structural size (spec §2: acceptable,
  # a dirty/edited module re-merges anyway). A def landing on a declared GROUP that is not an attrset
  # (a type error the cold path would throw on) is conservatively recorded as `onDecl` rather than
  # descended, so the footprint stays total.
  moduleDefFootprint =
    allOptions: content:
    let
      descend =
        opts: loc: attrs:
        concatMap (
          k:
          let
            lk = loc ++ [ k ];
            v = attrs.${k};
          in
          if (opts ? ${k}) && !(isOptLeaf opts.${k}) then
            let
              pv = pushDownProperties v;
            in
            if isAttrs pv then
              descend opts.${k} lk pv
            else
              [
                {
                  onDecl = true;
                  path = lk;
                }
              ]
          else if opts ? ${k} then
            [
              {
                onDecl = true;
                path = lk;
              }
            ]
          else
            [
              {
                onDecl = false;
                path = lk;
              }
            ]
        ) (attrNames attrs);
      rootAttrs = moduleDefOf "<gen-merge>" (
        pushDownProperties (configOf {
          inherit content;
          _file = "<gen-merge>";
        })
      );
    in
    descend allOptions [ ] rootAttrs;

  # `warmDecide { flat; editedCount; allOptions }` — the reusability predicate as a footprint pass.
  #   • EDITED  = the tail-`editedCount` entries of `flat` (collectModules is concatMap + flatten
  #               distributes over ++, and the appended list is a strict suffix, so tail-k = the
  #               flattened edited entries — an EDITED attrset module is still edited, its defs re-merge).
  #   • CLEAN   = non-edited entries whose `srcClass` is attrset / marked-pure (config-independent).
  #   • DIRTY   = every other non-edited entry (`srcClass == "dirty"`).
  # The DIRTY FOOTPRINT = the union, over DIRTY ∪ EDITED entries, of decl paths (`declLeafPaths` of the
  # entry's own `options`) and def paths landing on declared leaves (`moduleDefFootprint`). A declared
  # leaf is REUSABLE iff it is OUTSIDE this set (spec §2 — outside it, both the decl set and the def set
  # at the loc come only from CLEAN modules, so the merge inputs are identical to the previous eval).
  # FREEFORM is coarse (soundness-forced, spec §2): reuse the whole prev freeform layer iff (a) NO
  # dirty/edited entry contributes an unmatched (freeform) def path AND (b) NO edited entry contributes
  # a freeformType candidate at EITHER site (top-level `freeformType` or `_module.freeformType`) — an
  # edited freeformType flips the priority-resolved winner and changes EVERY freeform loc while naming
  # none of them. disabledModules on any edited entry ⇒ refuse warm (it would disable a clean base
  # module invisibly to the footprint — the same failure shape). Each footprint record keeps a `reason`
  # for the decision trace (spec §4).
  #
  # An evaluation whose `disabledModules` name any module is declined before this is consulted
  # (`removal.removes`, at `warmActive`), base or edit, so through `evalModuleTree` this refusal is
  # reached by an edited list that names nothing (empty, or no item a string).
  warmDecide =
    {
      flat,
      editedCount,
      allOptions,
      # Same default as `evalModuleTree`'s own `warmFrom ? null` (spec §§1-2): a core-seam caller
      # testing the partition/footprint/freeform halves in isolation (`ci/tests/warm.nix`) need not
      # supply a prior — `verdict`/`isClean` stays an unforced thunk unless read.
      warmFrom ? null,
    }:
    let
      n = length flat;
      headLen = if n > editedCount then n - editedCount else 0;
      editedEntries = drop headLen flat;
      nonEdited = take headLen flat;
      isCleanEntry =
        e:
        let
          c = srcClassOf e;
        in
        c == "attrset" || c == "marked-pure";
      cleanEntries = filter isCleanEntry nonEdited;
      dirtyEntries = filter (e: !(isCleanEntry e)) nonEdited;

      # One entry's footprint + freeform contributions, reason-tagged (`reasonOf kind` — "decl"/"def").
      footOf =
        reasonOf: e:
        let
          # ★ THE SECOND DOOR, and it is a SECOND CALL SITE rather than a second copy of the guard.
          # This walk reads a module's OWN raw `options`, never `allOptions`, so the guard at the
          # `allOptions` fold does not reach it: a declared-but-never-defined misuse is invisible
          # here, because `moduleDefFootprint` below is DEFINITION-driven and never visits a
          # declared-only key. Measured, one fixture, three arms: reading `.warmDecision.remerged`
          # for such a module returns `{ }` silently both at HEAD and with the fold's guard alone,
          # and refuses by name only once this call site is guarded too (ci/tests-error.nix,
          # `test-warm-remerged-declared-only-misuse-refuses-by-name`).
          declPaths = map (p: {
            path = p;
            reason = reasonOf "decl";
          }) (declLeafPaths (validateDeclSubtree [ ] (optionsOf e.content)));
          df = moduleDefFootprint allOptions e.content;
          defPaths = concatMap (
            r:
            if r.onDecl then
              [
                {
                  inherit (r) path;
                  reason = reasonOf "def";
                }
              ]
            else
              [ ]
          ) df;
          free = concatMap (
            r:
            if r.onDecl then
              [ ]
            else
              [
                {
                  inherit (r) path;
                  reason = "freeform-dirty ${e._file}";
                }
              ]
          ) df;
        in
        {
          footprint = declPaths ++ defPaths;
          inherit free;
        };

      dirtyF = map (
        e: footOf (kind: if kind == "decl" then "dirty-decl ${e._file}" else "dirty-def ${e._file}") e
      ) dirtyEntries;
      editedF = map (e: footOf (_kind: "edited-def") e) editedEntries;
      allF = dirtyF ++ editedF;
      footprint = concatMap (x: x.footprint) allF;
      freeContribs = concatMap (x: x.free) allF;

      editedFreeformType = prelude.any (
        e:
        (topFreeformOf e.content != null)
        || ((pushDownProperties ((pushDownProperties (configOf e))._module or { })) ? freeformType)
      ) editedEntries;
      reuseAllFreeform = freeContribs == [ ] && !editedFreeformType;
      disabledRefusal = prelude.any (e: e.content ? disabledModules) editedEntries;

      # ── bipartite contribution relation (design spec §2.1) — the FACT gen-memo decides over ──────
      # Nodes: one per dirty/edited ENTRY (`"entry:<n>"` — cannot collide with a JSON array string,
      # which always starts with `[`), and one per declared-leaf LOCATION it touches (the injective
      # `builtins.toJSON path` id — a dot-join collides `["a.b"]."c"` with `["a"]."b.c"`, spec §2.1
      # OQ-4). Edge: `dependencies(locationId) = [contributing entry ids]`, `dependencies(entryId) =
      # []` — the CALLER-BUILT MODE contract (gen-memo `lib/graph-view.nix`): a location's
      # dependency lists the entries that CONTRIBUTE a decl/def there (`footprint`, above), so
      # gen-graph's reverse index/`dependentsOf` walked from a dirty/edited entry lands exactly on
      # the locations it can perturb — the same set `footprintPaths` used to name directly.
      inherit (import ./contribution-relation.nix prelude allF) entryNodes depMap;
      # `nodes` carries BOTH id families, but this justification binds only the LOCATION family:
      # gen-graph's `_reverseIndex` iterates `nodes` as the "from" side of `edges`, so a location
      # absent from `nodes` never contributes a reverse edge and its dirtiness would go unindexed.
      # Entry ids are carried for the plane's contract (the CALLER-BUILT MODE contract above), not
      # for discrimination: dropping them left all 507 gate cells inert, while dropping location
      # ids reds 17/22 warm cells. `dependencies` answers both families from the ONE map — an entry
      # id is never a `depMap` key, so `or [ ]` correctly answers `[]` for it too.
      accessor = {
        nodes = seeds ++ (attrNames depMap);
        dependencies = nid: depMap.${nid} or [ ];
      };
      seeds = map (e: e.id) entryNodes;
      # gen-memo DECIDES reuse over the FACT above (ADR-0008 item 2 — one incremental plane).
      # `prior = warmFrom` is never forced on the cold path: this whole `verdict` binding stays an
      # unforced thunk chain unless `.isClean` is read, and the cold path never reads it
      # (`warmActive`'s `&&` short-circuits on `warmFrom == null` before `decision` is touched).
      verdict = memo.warmDecision accessor warmFrom seeds;
    in
    {
      inherit
        footprint
        freeContribs
        reuseAllFreeform
        disabledRefusal
        ;
      # `identitiesHeld` is the plane's THIRD decision (see gen-memo `lib/warm.nix`): given the two
      # per-instance identity maps this engine builds from `warmFrom.config` and the new `config`, it
      # admits with an empty moved set or refuses by name. It is carried through here rather than
      # reached for separately so gen-memo is asked once, on one record, for one warm evaluation.
      inherit (verdict) isClean identitiesHeld;
      modules = {
        clean = map (e: e._file) cleanEntries;
        dirty = map (e: e._file) dirtyEntries;
        edited = map (e: e._file) editedEntries;
      };
    };

  # THE EMPTY-DEFINITION RULE, and it is gen's own. With no surviving definition the type gets to
  # supply a value before this is an error, and only a type declaring none is an error. A container is
  # empty-able — `attrsOf`/`lazyAttrsOf` → `{ }`, `listOf` → `[ ]`, `nullOr` → `null`, and a
  # `submodule` or tree → its own fold over no definitions (nixpkgs' `base.config`) — while every
  # leaf (and `raw`/`anything`/`deferredModule`/`either`) declares no empty value and still throws.
  #
  # Two distinct ways to arrive with nothing, and both land here: an option that was never defined at
  # all, and an option every one of whose definitions was discharged away — `mkIf false` as the sole
  # def. `whenEmpty` is what separates "a container nobody added to", which is legitimately empty,
  # from "a value nobody supplied", which is a mistake. `{ }` is "declares none" and `{ value = null; }`
  # is a declared null; one field cannot carry both, so the answer is a record and not a value.
  #
  # The value read is the one nixpkgs reads: the `emptyValue` of the record nixpkgs KEEPS at the
  # position (`interface.keptEmpty`). A record stating a module set is rebuilt over it, so its rebuild's
  # field is read and a `//` the rebuild drops is dropped; any other record's own field is read, so a
  # `//` over it is honoured. Below a root that states no module set the rebuild reaches nothing and the
  # record written is read, its own field: `threadedAs`' `whenEmpty` asks the accessor, whose answer an `evAt`
  # accessor reads off its root and the bridge's states, and this position-free read
  # answers everywhere else (the called fold). `whenEmpty` alone answers only for a record that
  # states no foreign field, the engine's own bound records.
  whenEmptyOf = interface.keptEmpty;
  emptyValueOr =
    type: err:
    let
      empty = whenEmptyOf type;
    in
    if empty ? value then empty.value else throw err;
  # Whether `emptyValueOr` would yield rather than throw — lets the realizer decline to short-circuit an
  # undefined option so the ONE empty-value site stays inside the fold.
  # a record nixpkgs may rebuild (it states a module set) is answered by the fold's own site, which reads
  # the rebuild's empty value, or the record written where its root states no module set
  hasEmptyValue = type: type != null && (interface.rebuildsRecord type || (whenEmptyOf type) ? value);

  # The refusal of a declared `type` that is not one (ADR-0025 item 1): nixpkgs aborts on it at the
  # declaration's use, uncatchably, and an unjudged fold returns the definition unchecked. Asked
  # only on the arms where the engine would otherwise fold against it (`interface.typeDefect`).
  declaredTypeRefusal =
    loc: type:
    "gen-merge: option `${showOption loc}' declares a `type' that ${interface.typeDefect type}";
  elementTypeRefusal =
    loc: type:
    "gen-merge: option `${showOption loc}' is folded through an element type that ${interface.typeDefect type}";

  # DID THIS TYPE BRING A FOLD OF ITS OWN? On gen's record the presence test IS the question:
  # `mergeDefs` is there exactly when the type folds its own definitions, and a leaf simply has none.
  # On a FOREIGN record presence stopped answering it — the protocol boundary publishes a leaf fold
  # for every type it exports, so past that point every completed type has one — which is why the
  # boundary also derives a marker recording whose fold it is, and why that arm is read there rather
  # than here. A type with no fold of its own falls through to this engine's own leaf fold, which is
  # where a leaf belonged in the first place: taking the other branch for it would cost a fresh
  # `typeDefs` list and a second entry into the same fold, for the same value.
  ownFold =
    type:
    if type == null then
      null
    else if
      !(type ? typeMergeRel)
      && type ? mergeDefs
      && (type.merge or { }) ? v2
      && interface.rebuildsRecord type
      && (type.check.isV2MergeCoherent or false)
    then
      interface.importedFold type
    # A fold of its own is folded under a `check` a foreign wrapper rewrote over it, which the
    # import half answers (`interface.checkedFold`). gen-types' `rewritesCheck` is
    # restated inline for cost: a call here is an environment on every fold. The construction door
    # holds this spelling to the protocol (`lib/default.nix`). A `check` on a record carrying no
    # witness is a foreign one, which judges each definition before the record's own fold, conjoined
    # with a stated `admits`, as the import half judges a record stating none (`interface.importedFold`'s
    # `checksDefs` arm, restated inline for cost; a gen leaf's curried one rides beside `verify` and its
    # completion stamp, and a threaded foreign container's on the fold `interface.threadedForeign`
    # built around it).
    else if
      type ? mergeDefs
      && !(
        type ? _checkWitness
        && type ? check
        && (
          type.check != type._checkWitness
          ||
            (type ? split || type ? choose || type ? nests || type ? mergeDefs.completed)
            && !(type ? verify)
            && (type.mergeDefs.completed._checkWitness or null) != type._checkWitness
        )
      )
    then
      if
        type ? _checkWitness
        || !(type ? check)
        || type ? verify && type ? __typeSelf
        || type ? __threadedForeign
        || type ? __openForeign
      then
        type.mergeDefs
      else
        (
          if type ? admits then
            interface.checkedFold (type // { check = v: type.check v && type.admits v; })
          else
            interface.checkedFold type
        )
          type.mergeDefs
    # A FOREIGN RECORD JUDGED BY ITS OWN `check`: `interface.importedFold`'s `checksDefs` arm over `interface.checkedFold`,
    # restated so that its refusal prints what it rejected. Change the three together. Only here is a value known to be
    # read, and an abort in the text could not be caught where the refusal can (ADR-0025 item 1): this function is called
    # by the four spine folds alone (`ci/tests/definition-values.nix` holds it), and each has read every value it folds.
    # The fast path's test reads each; on the others the discharge reads a bare value, and the strip
    # (`w ? orderStated`), or the scan where no order marker stands, an override's content. An order marker's own
    # content alone is unread, and it alone carries a `priority`. A fold an outside caller runs is the import door's,
    # whose refusal names the files.
    else if
      type ? check
      && type ? merge
      && !(
        type ? verify
        || type ? admits
        || type ? _checkWitness
        || type ? __meetJoin
        || type ? mergeDefs
        || (type.merge ? v2)
      )
      # null for a record with no `merge` to call, which the arm below folds; otherwise it is `type.merge`
      && interface.importedRawFold type != null
    then
      (
        loc: defs:
        let
          bad = filter (d: !(type.check d.value)) defs;
        in
        if bad == [ ] then
          type.merge loc defs
        else
          throw "gen-merge: a definition for option `${showOption loc}' is not of type `${
            if builtins.isString (type.description or null) then type.description else interface.nameOf type
          }'${
            # the three names a membership test makes up for its path: its text is dropped, so this spares the work, and the
            # values would be as safe to print. An option given one of them loses its values here, never its refusal
            if
              loc != [ ] && (head loc == "<definition>" || head loc == "<stock>" || head loc == "<base>")
              || builtins.catAttrs "priority" bad != [ ]
            then
              ", in ${concatStringsSep ", " (map (d: "`${d.file}'") bad)}"
            else
              ". Definition values:${
                # no part of a line makes a thunk, however many definitions there are: a union's membership test pays for a
                # text it drops
                builtins.concatStringsSep "" (
                  map (
                    { file, value, ... }:
                    "\n- In `${file}': ${
                      # only what any reader of the message can carry: one that is not UTF-8 breaks a tool that writes it as JSON.
                      # The length is asked first, so the match never meets a long string, and by `substring`, since an operand of
                      # `<=` is a thunk. On these characters `toJSON` escapes `\` and `"` alone
                      if
                        builtins.isInt value
                        || builtins.isBool value
                        || value == null
                        ||
                          builtins.isString value
                          && builtins.substring 200 1 value == ""
                          && builtins.match "[ -~]*" value != null
                      then
                        builtins.toJSON value
                      else
                        "<a ${builtins.typeOf value}>"
                    }"
                  ) bad
                )
              }"
          }"
      )
    else
      interface.importedFold type;

  # The fold a type merges by WITHOUT a definition check: nixpkgs' raw `merge`, which it calls only at
  # the freeformType site. A gen type's own fold is the same at every site; a foreign one is checked
  # at option sites (`ownFold`) and unchecked here, and an imported record whose fold is checked
  # carries the unchecked one on it as `mergeDefs.unchecked`. A type with no fold of its own (a gen
  # leaf, a bare `mkType`, a foreign record stating neither `merge` nor `check`) folds by `mergeLeaf`,
  # because that is the fold the option site already gives it (`ownFold`'s `null` falls through to
  # it), so the same type folds the same at every site. For a gen leaf it is also nixpkgs' answer:
  # handed the same type, nixpkgs' freeform site folds by the `leafFold` the export publishes, which
  # agrees with `mergeLeaf`. `interface.nix` `metWith`'s hold states the same fold over its own bindings,
  # so a change here is a change there.
  rawFold =
    type:
    if type ? mergeDefs then
      type.mergeDefs.unchecked or type.mergeDefs
    else
      let
        imported = interface.importedRawFold type;
      in
      if imported == null then mergeLeaf else imported;

  # ── the merge fold (shared by evalModuleTree options + the collection strategies) ──
  # Public (loc,type,rawDefs) contract — NON-short-circuiting, and the pre-kernel fold's value on every
  # input whose type is a type, so every existing consumer of the exported `mergeDefs` escape hatch
  # (spec §1 item 6) is unchanged there; a non-type where a fold demands its element is refused by
  # name (`elementTypeRefusal`), where the pre-kernel fold took it for a leaf.
  # The opt-in fixed-input path is `mergeDefsWith true`, reached ONLY through the evalModuleTree knob.
  #
  # This is the VALUE-ONLY fold — the hot path the structural strategies (attrsOf/listOf/submodule
  # per-element merges) and the escape hatch ride. It allocates NO provenance: the always-on channel
  # (A2 spec §1) is produced by the rich fold inside `mergeOptionWith` below
  # for the top-level DECLARED options, so a config's thousands of structural sub-merges pay nothing
  # for a channel they never surface. The two folds share `mergeLeaf`; their discharge/priority/verify
  # spines are deliberately kept parallel (the provenance suite's value assertions + the oracle guard
  # against drift), because routing the structural hot path through the rich `{ value; prov }` record
  # measurably regresses the collection workloads (a per-element record thrown away unread).
  #
  #   rawDefs :: [{ file; value }]   (value may carry mkMerge/mkIf/mkOverride/mkOrder)
  # Discharge properties → filterOverrides (min-priority wins) → sortProperties (order pass) →
  # dispatch: a structural type owns its combine via `.merge`; a leaf (gen-types checker, no
  # `.merge`) merges by mergeLeaf then `verify`.
  # ★ THE THREE PASSES RUN IN THAT ORDER AND MAY NOT BE REORDERED — `sortProperties` overwrites the
  # ORDER axis onto defs whose OVERRIDE priority `filterOverrides` has already consumed (the full
  # argument is at lib/priority.nix `sortProperties`). Everything downstream of the sort reads
  # `file`/`value` and never `priority`.
  # With `coreShortCircuit` it additionally honours the fixed-input core marker (spec §2.5), checked
  # BEFORE discharge:
  #   • SOLE core def at this loc  → return its `values` directly, skipping discharge/fold/verify —
  #     by contract already the full-merge output, so the result is byte-identical where the core is
  #     correct (a WRONG core surfaces here as a divergent value; the gate teeth catch it).
  #   • core def + ANY other def   → conservative fall-through: unwrap each core marker to its
  #     `values` as a plain def and run the normal spine (correctness over the skip). Byte-identical
  #     to a config that had supplied `values` in place of the marker.
  mergeDefs = mergeDefsWith false false false;
  # The fold over definitions a position's passes have ALREADY RESOLVED: a step-free container's element
  # (`nullOr`, `either` in `./types.nix`), whose position is its container's, so the option-level
  # `mergeDefsWith` that called the container has discharged, filtered and sorted them once. nixpkgs
  # discharges properties once per option position and hands the step-free container's element the
  # resolved definitions (`nullOr`'s merge is `elemType.merge loc defs`), so a value left inside a winning
  # override, `mkForce (mkIf false m)`'s `mkIf false m`, is the element's to fold or refuse, never
  # discharged a second time: at a module it is an inert definition, at a leaf it is refused by type. It
  # is the fast path's body taken unconditionally: the element's own fold, else the leaf fold, the
  # `emptyValueOr` arm, and the `verify` and `admits` judgements.
  mergeDefsResolved = mergeDefsWith false false true;
  # The CARRYING fold, nixpkgs' `merge.v2` beside its throwing `merge`: a leaf's refusal is returned as
  # `{ __genHeadError.message; }`, unthrown. Only a `nullOr` chain bound at an option's threaded step enters it
  # (`threadedAsWith`, whose step throws what the chain hands up); every other caller folds through `mergeDefs`,
  # whose leaf throws where it judges, so no container, door or caller's fold ever holds the refusal value.
  mergeDefsCarrying = mergeDefsWith true false false;
  # The value fold as published: a caller's definition records are projected to `{ file; value; }`, the shape the
  # spine hands a fold, before they reach it. The spine reads only those two fields of an input record, so the
  # projection is the identity on its answer, and `mergeDefsWith`'s property-free fast path, which hands the engine's
  # own records on whole, never hands a fold a field the caller added. The engine's own callers keep `mergeDefs`.
  mergeDefsPublished =
    loc: type: defs:
    mergeDefs loc type (map (d: { inherit (d) file value; }) defs);
  # The same spine over a SUBSET of a position's definitions, whose fold the caller completes later
  # with the rest. Its result is a definition again: the merged winners under the
  # priority that selected them, so that folding it with the remaining definitions is the fold over
  # all of them (filterOverrides is a fold of the (priority, values) monoid, and a partial fold stays in
  # it only while it keeps its priority). At the default priority the wrapper is the identity and is not
  # written. With no winners the result is the monoid's identity, a definition that discharges to nothing
  # (`mkIf false`): an empty value at the default priority would beat a later `mkDefault`. One discharge
  # and one priority pass, shared by the value and its priority.
  mergeDefsPartial =
    loc: type: rawDefs:
    let
      discharged = concatMap (d: dischargeIn d.file d.value) rawDefs;
      r = filterOverridesRich discharged;
      winners = r.winners;
      sorted =
        if
          any (w: (w.value._type or null) == "order" && (w.value ? content || w.value ? priority)) winners
        then
          sortProperties winners
        else
          winners;
      typeDefs = map (
        w:
        if w ? orderStated then
          {
            inherit (w) file value;
            priority = w.orderPriority;
          }
        else
          { inherit (w) file value; }
      ) sorted;
      fold = ownFold type;
      result =
        if fold != null then
          fold loc typeDefs
        else if type ? verify || interface.typeDefect type == null then
          mergeLeaf loc sorted
        else
          throw (elementTypeRefusal loc type);
      checked =
        if type != null && type ? verify then
          (
            let
              e = type.verify result;
            in
            if e == null then
              result
            else
              throw "gen-merge: a definition for option `${showOption loc}' is not of the expected type: ${e.message or e}"
          )
        # A record's `admits` is read here where the fold `ownFold` ran carries no witness of a guard of it: not a
        # fold completed under this record's witness (`mergeDefs.completed`) whose completion holds
        # this record's own `admits` and fold (an import's checked fold is one exactly when the door that completes
        # the import has named it, `readsMintedNode`), and not a check
        # a wrapper rewrote (`importedFold` checks that one per definition). A `//` copy restating
        # `admits`, or rewriting the fold record it took, keeps a witness of a fold that never closed over what it
        # states, so both slots are compared. `attrs`, `deferredModule` and `optionType` guard
        # their folds with `refusingOutside` and carry that witness, the constant itself, so an intact one's
        # `admits` is read once.
        # The two slots are bound as formals and compared with the record's operand on the left, as one
        # `intersectAttrs` per side compared them, so the guard keeps those verdicts and that forcing order.
        else if
          type != null
          && type ? admits
          && !(
            type ? _checkWitness
            && (
              type.check != type._checkWitness
              || type ? split
              || type ? choose
              ||
                (type.mergeDefs.completed._checkWitness or null) == type._checkWitness
                &&
                  (
                    { admits, mergeDefs, ... }:
                    ({ completed, ... }: (k: k == builtins.intersectAttrs k completed) { inherit admits mergeDefs; })
                      mergeDefs
                  )
                    type
            )
          )
          && !(all (d: type.admits d.value) typeDefs)
        then
          refusingOutside (interface.nameOf type) type.admits null loc typeDefs
        else
          result;
    in
    if winners == [ ] then
      {
        _type = "if";
        condition = false;
        content = { };
      }
    else if r.highestPrio == defaultPriority then
      checked
    else
      {
        _type = "override";
        priority = r.highestPrio;
        content = checked;
      };
  # Whether a definition survives discharge — nixpkgs' `isDefined = defsFinal != [ ]`, decided by
  # discharge alone because `filterOverrides` never empties a non-empty list. The `? _type` fast
  # path is nixpkgs' own: a value with no property marker cannot discharge to nothing.
  isDefinedValue =
    let
      inherit (priority) dischargeProperties;
      isDefinedValue = v: !(v ? _type) || dischargeProperties v != [ ];
    in
    isDefinedValue;
  isDefinedBy = defs: any (d: isDefinedValue d.value) defs;
  # A list of property-free definitions is its own answer: every pass maps it to itself (a value that is no property
  # discharges to itself at the default priority, so the override pass keeps every one, and with no order marker the
  # sort is the identity), as `addressedDefs` answers it on the key walk's side. Such a list is folded and judged
  # directly, so the passes' bindings are never allocated. A definition stating its own `priority` (an order the
  # enclosing fold resolved) takes the passes, which drop the field unless this level's sort states one, so it never
  # reaches a fold that reads its records. The records the fast path hands on whole are the engine's own; a caller's,
  # which may carry any field, are projected where they enter (`mergeDefsPublished`). With `resolved`
  # (`mergeDefsResolved`) every list takes this arm: the caller's position has run the passes once already.
  #
  # Each arm folds and judges in this binding's own body, the judgement written out in both. Every
  # container's element fold reaches this spine, so a judgement made in a function of its own would hold
  # one more evaluator call frame at every level a nested fold descends, and a chain of step-free
  # containers would meet the evaluator's call-depth limit well short of the length nixpkgs serves. The
  # two copies are one text with `mergeDefsPartial`'s and `mergeOptionWith`'s checks, except that a
  # carrying fold (`carry`, `mergeDefsCarrying`) returns a leaf's refusal where they throw it. `verify`'s
  # refusal is a reason: a string, or a vocabulary primitive's lazy `{ message; __toString; }`, so its
  # text is read as `e.message or e`, and is built only where the refusal is thrown.
  mergeDefsWith =
    carry: coreShortCircuit: resolved: loc: type: rawDefs:
    if resolved || !coreShortCircuit && all (d: !(d.value ? _type) && !(d ? priority)) rawDefs then
      let
        sorted = rawDefs;
        typeDefs = rawDefs;
        fold = ownFold type;
        result =
          if sorted == [ ] then
            emptyValueOr type "gen-merge: option `${showOption loc}' has no definitions after priority resolution"
          else if fold != null then
            fold loc typeDefs
          # The element twin of `mergeOptionWith`'s door: a container demands its element's fold here,
          # and a value that is not a type lands on this arm. No caller of this fold means "untyped" by
          # `null`, so null is judged with the rest.
          else if type ? verify || interface.typeDefect type == null then
            mergeLeaf loc sorted
          else
            throw (elementTypeRefusal loc type);
      in
      if type != null && type ? verify then
        (
          let
            e = type.verify result;
          in
          if e == null then
            result
          else if carry then
            {
              __genHeadError.message = "gen-merge: a definition for option `${showOption loc}' is not of the expected type: ${e.message or e}";
            }
          else
            throw "gen-merge: a definition for option `${showOption loc}' is not of the expected type: ${e.message or e}"
        )
      # A record's `admits` is read here where the fold `ownFold` ran carries no witness of a guard of it: not a
      # fold completed under this record's witness (`mergeDefs.completed`) whose completion holds
      # this record's own `admits` and fold (an import's checked fold is one exactly when the door that completes
      # the import has named it, `readsMintedNode`), and not a check
      # a wrapper rewrote (`importedFold` checks that one per definition). A `//` copy restating
      # `admits`, or rewriting the fold record it took, keeps a witness of a fold that never closed over what it
      # states, so both slots are compared. `attrs`, `deferredModule` and `optionType` guard
      # their folds with `refusingOutside` and carry that witness, the constant itself, so an intact one's
      # `admits` is read once.
      # The two slots are bound as formals and compared with the record's operand on the left, as one
      # `intersectAttrs` per side compared them, so the guard keeps those verdicts and that forcing order.
      else if
        type != null
        && type ? admits
        && !(
          type ? _checkWitness
          && (
            type.check != type._checkWitness
            || type ? split
            || type ? choose
            ||
              (type.mergeDefs.completed._checkWitness or null) == type._checkWitness
              &&
                (
                  { admits, mergeDefs, ... }:
                  ({ completed, ... }: (k: k == builtins.intersectAttrs k completed) { inherit admits mergeDefs; })
                    mergeDefs
                )
                  type
          )
        )
        && !(all (d: type.admits d.value) typeDefs)
      then
        refusingOutside (interface.nameOf type) type.admits null loc typeDefs
      else
        result
    else
      let
        coreDef = head rawDefs;
        soleCore = coreShortCircuit && length rawDefs == 1 && isCoreValue coreDef.value;
        normalized =
          if coreShortCircuit then
            map (d: if isCoreValue d.value then d // { value = d.value.values; } else d) rawDefs
          else
            rawDefs;
        discharged = concatMap (d: dischargeIn d.file d.value) normalized;
        winners = filterOverrides discharged;
        # The order pass, gated exactly as nixpkgs gates it: the overwhelming majority of locs carry no
        # order marker, and for them the sort is the identity permutation, so the scan buys the fast
        # path its skip. Everything after this point consumes `sorted`, never `winners`. The test is
        # `isOrderMarker`'s body inline, at all three twins: `or null` answers a non-attrset, and the
        # call's argument thunk per winner is not paid.
        sorted =
          if
            any (w: (w.value._type or null) == "order" && (w.value ? content || w.value ? priority)) winners
          then
            sortProperties winners
          else
            winners;
        typeDefs = map (
          w:
          if w ? orderStated then
            {
              inherit (w) file value;
              priority = w.orderPriority;
            }
          else
            { inherit (w) file value; }
        ) sorted;
        fold = ownFold type;
        result =
          if sorted == [ ] then
            emptyValueOr type "gen-merge: option `${showOption loc}' has no definitions after priority resolution"
          else if fold != null then
            fold loc typeDefs
          # The element twin of `mergeOptionWith`'s door: a container demands its element's fold here,
          # and a value that is not a type lands on this arm. No caller of this fold means "untyped" by
          # `null`, so null is judged with the rest.
          else if type ? verify || interface.typeDefect type == null then
            mergeLeaf loc sorted
          else
            throw (elementTypeRefusal loc type);
      in
      if soleCore then
        coreDef.value.values
      else if type != null && type ? verify then
        (
          let
            e = type.verify result;
          in
          if e == null then
            result
          else if carry then
            {
              __genHeadError.message = "gen-merge: a definition for option `${showOption loc}' is not of the expected type: ${e.message or e}";
            }
          else
            throw "gen-merge: a definition for option `${showOption loc}' is not of the expected type: ${e.message or e}"
        )
      # A record's `admits` is read here where the fold `ownFold` ran carries no witness of a guard of it: not a
      # fold completed under this record's witness (`mergeDefs.completed`) whose completion holds
      # this record's own `admits` and fold (an import's checked fold is one exactly when the door that completes
      # the import has named it, `readsMintedNode`), and not a check
      # a wrapper rewrote (`importedFold` checks that one per definition). A `//` copy restating
      # `admits`, or rewriting the fold record it took, keeps a witness of a fold that never closed over what it
      # states, so both slots are compared. `attrs`, `deferredModule` and `optionType` guard
      # their folds with `refusingOutside` and carry that witness, the constant itself, so an intact one's
      # `admits` is read once.
      # The two slots are bound as formals and compared with the record's operand on the left, as one
      # `intersectAttrs` per side compared them, so the guard keeps those verdicts and that forcing order.
      else if
        type != null
        && type ? admits
        && !(
          type ? _checkWitness
          && (
            type.check != type._checkWitness
            || type ? split
            || type ? choose
            ||
              (type.mergeDefs.completed._checkWitness or null) == type._checkWitness
              &&
                (
                  { admits, mergeDefs, ... }:
                  ({ completed, ... }: (k: k == builtins.intersectAttrs k completed) { inherit admits mergeDefs; })
                    mergeDefs
                )
                  type
          )
        )
        && !(all (d: type.admits d.value) typeDefs)
      then
        refusingOutside (interface.nameOf type) type.admits null loc typeDefs
      else
        result;

  # The definitions a position's fold reads, after the three passes in `mergeDefsWith`'s order: what the
  # whole-value judgement (`lib/types.nix` `verifyValue`) judges, so a marker is discharged before it is
  # judged and a lower-priority definition is never judged at all.
  settledDefs =
    rawDefs:
    # property-free definitions are their own answer, as at `mergeDefsWith`'s fast path
    if all (d: !(d.value ? _type) && !(d ? priority)) rawDefs then
      rawDefs
    else
      let
        winners = filterOverrides (concatMap (d: dischargeIn d.file d.value) rawDefs);
      in
      map (w: { inherit (w) file value; }) (
        if
          any (w: (w.value._type or null) == "order" && (w.value ? content || w.value ? priority)) winners
        then
          sortProperties winners
        else
          winners
      );

  # ── A NESTED POSITION, AND THE REPORT MODE IT CARRIES ─────
  # One record per nested tree a declared option's value holds (`nestedGroups`' `positionsOf`, and a
  # container node's own `container` group): its `key` (the position path within the option), the
  # `address` of its seed definitions, the `loc` the placing fold receives, and its `mode`. The mode is
  # a property of the SITE, decided from the fact the rich fold dispatches on: a position whose walk
  # record is a container step is `"container"`. Otherwise `positionMode` decides it: a
  # tree typed directly on the option (`key == [ ]`) whose type states `.reported`, in an evaluation
  # whose report is carried, evaluates REPORTED, inheriting the host's strictness —
  # `mergeOptionWith`'s `mode.carried && type ? mergeDefs.reported` arm. Everywhere else (every
  # container element, every freeform-plane position) it is `"called"`: the child evaluates in the
  # CALLED mode of the member it evaluates under (`nests.calledMode`, read where `childTree` drives
  # the child), as each nesting type's called form does. So each position is reached in exactly one
  # mode, and it is the mode its fold reads.
  positionMode =
    hostMode: type: key:
    if key == [ ] && hostMode.carried && type ? mergeDefs.reported then
      {
        carried = true;
        inherited = hostMode.strict;
      }
    else
      "called";

  # ── THE CALLED FOLD REFUSES ─────────────────────────────────────────────
  # A nesting type declares its tree; it does not evaluate it. Every evaluating field is a named
  # refusal where it is CALLED (the 2-arity `mergeDefs` and its `.reported`), naming the field and
  # the loc: the tree is a child of the one evaluation that holds it, and an evaluation reads it
  # through the fold's threaded sibling. The exported foreign `merge` does not refuse; it bridges.
  # The empty value is not a refusal: an evaluation's
  # own type reads it as that evaluation's on-demand `type` child (C, OQ6 (c′)), and a free-standing
  # type, which no gen evaluation holds, off the bridge's one root evaluation (B).
  calledNestingRefusal =
    type: field: loc:
    "gen-merge: `${type}'${
      if loc == null then "" else " at option `${showOption loc}'"
    }: its called `${field}' does not evaluate the nested tree: a nested tree is a child of the one evaluation that holds it (`evalModuleTree'), read through its fold's threaded sibling, and no second evaluation is made for it";

  # THE `name` EVERY NESTED TREE STATES, AS NIXPKGS' `submoduleWith` STATES IT: its merge adds
  # `{ _module.args.name = last loc; }` to each evaluation over its base's `mkOptionDefault "‹name›"`,
  # so the position's name is a `config` value a module can override and a caller's `specialArgs.name`
  # outranks. A nested tree over definitions at a position (the positioned knots,
  # `knotChildPositioned` and `knotRootPositioned`) carries this value as the `name` key of the
  # argument sets its modules are applied to (`baseArgs`, and `declArgs` on the declaration plane);
  # it enters a merge, as one priority-100 definition, only in `positionNameOf`, when a module states
  # `name`. `moduleArgs` zips the modules' own sets alone, except where a module declares
  # `options._module`, whose `apply` nixpkgs runs over the set holding `name` (`moduleOwnArgs`). A nested tree over no definitions
  # (a child with an empty seed, and the export's empty value, `emptyTreeAt`), and every nesting
  # type's declarations, read the placeholder module `namePlaceholder` instead. The
  # first always outranks the second, so a child never carries both. A key and not a module, because
  # the module's collection is what costs.
  positionArgsAt = loc: {
    name = if loc == [ ] then "" else prelude.last loc;
  };
  # `_module.args` merges as nixpkgs' `lazyAttrsOf raw` (`moduleArgs` in `evalModuleTreeWith`): one
  # argument's definitions are discharged and priority-filtered, and MORE THAN ONE WINNER REFUSES BY
  # NAME, naming the argument and every winning file in nixpkgs' definition order, the record's.
  mergeModuleArg =
    name: defs:
    # One property-free definition is its own winner, decided before any binding is
    # allocated: gen-schema's instance inlet sets an argument once on every instance.
    if tail defs == [ ] && !(priority.isProperty (head defs).value) then
      (head defs).value
    else
      let
        winners = filterOverrides (concatMap (d: dischargeIn d._file d.value) defs);
        # Each file once, in nixpkgs' definition order (the fold order reversed, as the record lists
        # them); a file carrying several definitions (an `mkMerge` inside one module) says how many.
        files =
          ws:
          let
            fs = reverse (map (w: w.file or w._file) ws);
          in
          concatStringsSep ", " (
            map (
              f:
              let
                n = length (filter (x: x == f) fs);
              in
              if n == 1 then f else "${f} (${toString n} definitions)"
            ) (prelude.unique fs)
          );
      in
      if length winners == 1 then
        (head (sortProperties winners)).value
      else if winners == [ ] then
        throw "gen-merge: module argument `${name}' (`_module.args.${name}') is used but every definition of it is disabled; defined in ${files defs}"
      else
        throw "gen-merge: module argument `${name}' (`_module.args.${name}') is defined multiple times, and a module argument must be unique; defined in ${files winners}";

  # Whether a pushed module's WHOLE `_module.args` outranks the engine's own definitions of it
  # (`internalModule`'s, a position's `name`), which nixpkgs' option holds at the default priority:
  # a property one of whose parts sits above it, as `mkForce { … }` does. The parts are read off the
  # property tree's STRUCTURE, as `dischargeIn` reads them but with an `mkIf`'s condition forced only
  # above such a part (`mkIf c (mkForce { … })`, where nixpkgs' override pass needs it), so `mkIf c
  # { … }` forces nothing and a condition reading an argument reaches its fixpoint. A module stating no
  # property there is decided by `?` alone, which allocates nothing: a `_module` that is not itself a
  # property holds its `args` as stated, so it is read with no call. The walk (`least`) is a local of
  # the property branch, so no binding is paid where no property is stated; `moduleArgSetsOf`'s `top`
  # holds its twin, and an edit to one is owed to the other.
  overridden =
    p:
    p.attrs ? _module
    && (
      if p.attrs._module ? _type then
        (pushDownProperties p.attrs._module).args or null
      else
        p.attrs._module.args or null
    )
      ? _type
    && (
      let
        # the least priority of a whole definition's parts above the default, or the default, read off
        # the property tree's structure: an `mkIf`'s condition is forced only above such a part
        least =
          v:
          if !(priority.isProperty v) then
            defaultPriority
          else if v._type == "if" then
            (
              let
                t = least v.content;
              in
              # a non-Boolean condition is refused as `dischargeIn` refuses it (nixpkgs' text), never a type error
              if !(t < defaultPriority) || v.condition == false then
                defaultPriority
              else if v.condition == true then
                t
              else
                throw "‘mkIf’ called with a non-Boolean condition"
            )
          else if v._type == "merge" then
            foldl' (
              n: c:
              let
                t = least c;
              in
              if t < n then t else n
            ) defaultPriority v.contents
          else
            foldl' (n: d: if d.priority < n then d.priority else n) defaultPriority (dischargeIn null v);
      in
      least (
        if p.attrs._module ? _type then
          (pushDownProperties p.attrs._module).args or null
        else
          p.attrs._module.args or null
      ) < defaultPriority
    );
  # Each module's `_module.args`, one set of `{ _file; value; }` definitions per definition that stays,
  # as nixpkgs' option reads them: its override pass runs over each module's WHOLE definition, the
  # engine's own among them at the default, before its `lazyAttrsOf` merges keys. Only the definitions at
  # the highest priority (`top`) stay: where a module outranks the engine's own (`overridden`), the forced
  # ones; otherwise those at the default, so `mkDefault { … }` drops, outranked by the engine's own. A
  # property's definitions are read off its structure as `overridden` reads them: the condition of an
  # `mkIf` over no forced part stays on each definition (`mkIf c { q }` keeps `q = mkIf c 1` by key).
  # `top` is decided only when a module states `_module.args`. Pay per use: `filter` calls its predicate
  # without allocating a thunk, so a module stating no `_module` costs nothing here, and one stating no
  # `_module.args` costs its `m` alone. A definition that is not an attribute set is refused as nixpkgs'
  # `lazyAttrsOf raw` refuses it, at the evaluation's `prefix`, where it would otherwise meet `mapAttrs`.
  moduleArgSetsOf =
    prefix: pushed:
    let
      stating = filter (p: p.attrs ? _module) pushed;
      top =
        if any overridden stating then
          foldl' (
            n: p:
            if
              (
                if p.attrs._module ? _type then
                  (pushDownProperties p.attrs._module).args or null
                else
                  p.attrs._module.args or null
              )
                ? _type
            then
              let
                # the least priority of a whole definition's parts above the default, or the default, read off
                # the property tree's structure: an `mkIf`'s condition is forced only above such a part
                least =
                  v:
                  if !(priority.isProperty v) then
                    defaultPriority
                  else if v._type == "if" then
                    (
                      let
                        t = least v.content;
                      in
                      if !(t < defaultPriority) || v.condition == false then
                        defaultPriority
                      else if v.condition == true then
                        t
                      else
                        throw "‘mkIf’ called with a non-Boolean condition"
                    )
                  else if v._type == "merge" then
                    foldl' (
                      n: c:
                      let
                        t = least c;
                      in
                      if t < n then t else n
                    ) defaultPriority v.contents
                  else
                    foldl' (n: d: if d.priority < n then d.priority else n) defaultPriority (dischargeIn null v);
              in
              (
                let
                  t = least (
                    if p.attrs._module ? _type then
                      (pushDownProperties p.attrs._module).args or null
                    else
                      p.attrs._module.args or null
                  );
                in
                if t < n then t else n
              )
            else
              n
          ) defaultPriority stating
        else
          defaultPriority;
    in
    concatMap (
      p:
      let
        m = pushDownProperties p.attrs._module;
      in
      if !(m ? args) then
        [ ]
      else if !(priority.isProperty m.args) then
        # a property-free `args` is its own push-down, so the list holds it as stated
        (
          if top != defaultPriority then
            [ ]
          else if isAttrs m.args then
            [
              (mapAttrs (_: value: {
                inherit (p) _file;
                inherit value;
              }) m.args)
            ]
          else
            throw "gen-merge: A definition for option `${
              showOption (
                prefix
                ++ [
                  "_module"
                  "args"
                ]
              )
            }' is not of type `lazy attribute set of raw value'. TypeError: Definition values:${
              showDefLine { file = p._file; } ": ${prelude.renderValue m.args}"
            }"
        )
      else
        let
          # the definitions at `top`, each a value to push down by key
          at =
            v:
            if !(priority.isProperty v) then
              (
                if top != defaultPriority then
                  [ ]
                else if isAttrs v then
                  [ v ]
                else
                  throw "gen-merge: A definition for option `${
                    showOption (
                      prefix
                      ++ [
                        "_module"
                        "args"
                      ]
                    )
                  }' is not of type `lazy attribute set of raw value'. TypeError: Definition values:${
                    showDefLine { file = p._file; } ": ${prelude.renderValue v}"
                  }"
              )
            else if v._type == "if" then
              (
                let
                  xs = at v.content;
                in
                # above the default only forced parts stay, and whether one does is the condition
                if xs == [ ] then
                  [ ]
                else if top < defaultPriority then
                  (
                    if v.condition == true then
                      xs
                    else if v.condition == false then
                      [ ]
                    else
                      throw "‘mkIf’ called with a non-Boolean condition"
                  )
                else
                  map (priority.mkIf v.condition) xs
              )
            else if v._type == "merge" then
              concatMap at v.contents
            else
              map (d: d.value) (filter (d: (d.priority or null) == top) (dischargeIn null v));
        in
        map (
          v:
          if isAttrs v then
            mapAttrs (_: value: {
              inherit (p) _file;
              inherit value;
            }) (pushDownProperties v)
          else
            throw "gen-merge: A definition for option `${
              showOption (
                prefix
                ++ [
                  "_module"
                  "args"
                ]
              )
            }' is not of type `lazy attribute set of raw value'. TypeError: Definition values:${
              showDefLine { file = p._file; } ": ${prelude.renderValue v}"
            }"
        ) (at m.args)
    ) stating;

  # A positioned evaluation's `name`, as nixpkgs' `submoduleWith` resolves it: the position's
  # `last loc` is one priority-100 definition beside whatever the modules state. A module stating
  # none leaves the position's value itself, read without building the merge; one that states some
  # merges its definitions with the position's (`mergeModuleArg`), so `mkForce` wins, `mkDefault`
  # yields, and a plain definition refuses as defined twice. `stated` is the evaluation's
  # `moduleArgs`, which holds no position definition. The position's definition folds first, so the
  # refusal reads it last, after the seeds, labelled `<unknown-file>` where the record places it.
  # Where a module's whole set outranks the position (`overridden`), only that set's own `name`
  # stands, and with none the read is refused as any undefined argument's.
  positionNameOf =
    prefix: stated: pushed:
    if any overridden pushed then
      stated.name or (throw "gen-merge: module argument `name' is not defined")
    else if stated ? name then
      mergeModuleArg "name" (
        [
          {
            _file = "<unknown-file>";
            value = (positionArgsAt prefix).name;
          }
        ]
        ++ builtins.catAttrs "name" (moduleArgSetsOf prefix pushed)
      )
    else
      (positionArgsAt prefix).name;

  declarationStratum = declarationStratumWith false redeclareDecl null;
  declarationSpine = declarationStratumWith false spineRedeclare null;
  declarationSpinePositioned = declarationStratumWith true spineRedeclare null;
  # The guard's leaf: the LAST of a loc's k declarations, which is what a fold keeping the later
  # operand answers, so no step is folded. Its arity is `redeclareDecl`'s (sitesAt, loc, the loc's
  # declarations); the merge of k leaves is a leaf by construction, so the spine needs no merged
  # record. Every declaration was forced by the leaf/group test before this is asked.
  spineRedeclare = _: _: prelude.last;

  # THE STAGED DECLARATION PASSES, the declaration guard's path when its spine did
  # not resolve. Pass 0 is the guard's poisoned fold, `s0`. A node whose WHNF did not resolve there
  # (`pending`) is re-tried at pass k with `options` bound to pass k-1's declarations, stamped as
  # `declarationsOf` stamps them, so a pass reads only the settled output of strictly earlier passes
  # (ADR-0016 ruling 7, ADR-0033) and a node resolves at the least pass its reads allow. A pending node
  # must resolve to a LEAF: one resolving to a group is an option's presence moving with `options`.
  # A pass folds twice. The ADMISSION fold, where the pending nodes are tried, binds `options` and the
  # module arguments of the view below it, so a module's own declaration reads the arguments earlier passes
  # settled (`with utils;`). The VIEW fold, which the next pass reads, binds the
  # module arguments too, to the `_module.args` that the previous view fold's modules define, so a later
  # pass reads an earlier pass's declarations with the descriptors their own arguments build (nixpkgs'
  # `doRename` copying a target type that reads `utils`). Every value a fold reads is still a strictly
  # earlier pass's. Pass 0's view fold binds no argument, and it differs from `s0` only by publishing the
  # arguments it defines.
  # The pending nodes are tried once, at a constant pass G, and a pass's view fold is built only when a
  # later pass reads it: a node costs the passes its reads reach, so G is free on a node resolving
  # earlier. No count of the tree's leaves or arguments bounds the passes a resolvable node needs (the
  # hops can run through the elements of one argument), and a cycle reads down all G passes, so G stays
  # under the evaluator's call depth: a cycle refuses by name rather than overflowing the stack. What no
  # pass resolves, the groups and the residue (a node whose WHNF throws at pass G), is not refused here: it is
  # returned as `pending`, each node beside its own refusal, forced outside `tryEval` when it is raised (a
  # group's at pass 0, where its own demand reads the poison, a residue node's at pass G), so a read that
  # resolved does not hide the node's own error. The evaluation decides each by its resolution levels
  # (`allOptions`): a node declared against nixpkgs' grammar may read its own evaluation at declaration time
  # (ADR-0033, extended), and every other raises its refusal unchanged.
  # The root's key set is forced outside `tryEval` too: a module whose option key set or `imports`
  # read a refused argument refuses there, as the guard's spine always did. A module that catches a
  # stamped-view refusal can take another shape on the value side, where it reaches Nix's recursion
  # abort uncatchably; that is the guard's standing price for a module that catches it (ADR-0008 §3),
  # now reached at any pass rather than only at pass 0. One binding, because a top-level binding is a
  # load thunk the hub perf-bench prices.
  stagedDeclarations =
    stratum: args: s0:
    let
      prefix = args.prefix;
      pendingIn =
        p: t:
        concatMap (
          n:
          let
            v = t.${n};
            w = builtins.tryEval (
              !(isAttrs v) || v ? _type || (v ? type && v ? outPath && v.type == "derivation")
            );
          in
          if !w.success then
            [ (p ++ [ n ]) ]
          else if w.value then
            [ ]
          # a group whose every node reaches WHNF holds no pending node: one tryEval for the subtree
          else if (builtins.tryEval (spine v)).success then
            [ ]
          else
            pendingIn (p ++ [ n ]) v
        ) (attrNames t);
      # forces the nodes the recursion would, in the same order, and stops at the first throw; named by a symbol the
      # library already interns (interface.nix's `spine` row field), so the hub's load pays no new symbol
      spine =
        t:
        all (
          v: !(isAttrs v) || v ? _type || (v ? type && v ? outPath && v.type == "derivation") || spine v
        ) (builtins.attrValues t);
      refuse =
        t: p:
        builtins.seq (isOptLeaf (getAttrByPath p t.options)) (
          throw "gen-merge: the declaration of `${showOption (prefix ++ p)}' resolved in no pass"
        );
      # Pass n's view: `options` stamped from pass n-1's view fold, and the module arguments that fold
      # publishes (pass 0's view fold binds no argument and reads the poison).
      # where the evaluation is unlocated, the passes' environment is the guard's, and pass 0's
      # decision is the guard's own walk's: every pass re-applies along it (`closure` on the view)
      go =
        n:
        if n == 0 then
          (
            if (s0.closure or null) != null && !s0.closure.located then
              {
                options = null;
                args.moduleArgs = { };
                inherit (s0) closure;
              }
            else
              {
                options = null;
                args.moduleArgs = { };
              }
          )
        else
          let
            prev = stratum (args // { optionsView = go (n - 1); });
          in
          if (s0.closure or null) != null && !s0.closure.located then
            {
              options = stampOptions prev.sitesAt prefix prev.options;
              args = prev;
              inherit (s0) closure;
            }
          else
            {
              options = stampOptions prev.sitesAt prefix prev.options;
              args = prev;
            };
      # G = 300: no count of the tree bounds the passes a resolvable read needs, so G is a constant, and a cycle
      # reads down all G passes. A pass costs at least 8 call frames (9 where the evaluator counts attribute
      # selections), plus one per frame the reader holds and the module collection's walk down to the reader,
      # so the descent's depth is G times a per-pass cost the declaration sets. Where that exceeds the
      # evaluators' default call depth of 10000, the cycle aborts on the call-depth channel instead of the
      # infinite-recursion one.
      sk = stratum (args // { optionsView = go 300; });
      tried = map (p: {
        inherit p;
        w = builtins.tryEval (
          let
            v = getAttrByPath p sk.options;
          in
          !(isAttrs v) || v ? _type || (v ? type && v ? outPath && v.type == "derivation")
        );
      }) pending0;
      grouped = map (x: x.p) (filter (x: x.w.success && !x.w.value) tried);
      left = map (x: x.p) (filter (x: !x.w.success) tried);
      pending0 = pendingIn [ ] s0.options;
    in
    if pending0 == [ ] then
      throw "gen-merge: the declaration guard's spine did not resolve, and no declaration node is unresolved"
    else if grouped == [ ] && left == [ ] then
      true
    else
      rec {
        pending =
          map (p: {
            path = p;
            refuse = refuse s0 p;
          }) grouped
          ++ map (p: {
            path = p;
            refuse = refuse sk p;
          }) left;
        # whether a node states a type gen constructs: an option whose own type `interface.foreignValueMeta.own` answers, or a group
        # holding one; a member that is not an attribute set states none
        own =
          v:
          isAttrs v
          && (
            if isOptLeaf v then
              isAttrs (v.type or null) && interface.foreignValueMeta.own v.type
            else if v ? _type || (v ? type && v ? outPath && v.type == "derivation") then
              false
            else
              prelude.any own (builtins.attrValues v)
          );
        # the placer: each pending path of `t` replaced by its slot, `slots` a list of `{ path; v; }` in `pending`'s
        # order. The slot's own thunk sits at the leaf, so reading the node adds no call frame to the read
        spliced =
          t: slots:
          let
            fill =
              t: q: v:
              if tail q == [ ] then
                t // { ${head q} = v; }
              else
                t // { ${head q} = fill (t.${head q} or { }) (tail q) v; };
          in
          foldl' (t: x: fill t x.path x.v) t slots;
      };

  # The documentation placeholder, one module shared by every nesting type: the child over no
  # definitions and the declarations (`substructure.declares`) read it.
  namePlaceholder = {
    _file = "<unknown-file>";
    _module.args.name = mkOptionDefault "‹name›";
  };
  # nixpkgs' `noCheckForDocsModule`: a documentation evaluation (`substructure.declares`, nixpkgs' `getSubOptions`)
  # lists it just before `namePlaceholder`, so its published set holds it last as nixpkgs' does, and reads a module
  # set without its definitions, so nothing in it is checked.
  noCheckForDocsModule = {
    config._module.check = mkForce false;
    _file = "<built-in module that disables checks for the purpose of documentation generation>";
  };
  # The two name modules as nixpkgs' `submoduleWith` lists them in a published module set (`typeOver`),
  # with no `_file`, so a declaration reusing the set locates them as nixpkgs' does.
  # `namePlaceholder` keeps its own: inside an evaluation a root labels every unlabelled top-level module.
  namePlaceholderModule = {
    _module.args.name = mkOptionDefault "‹name›";
  };
  positionModule = loc: { _module.args.name = (positionArgsAt loc).name; };

  # ── THE NESTED TREE'S DOOR ───────────────────────────────────────────
  # One ROOT evaluation of a nesting SITE's tree — the site is `{ position; nests; loc; defs; }` —
  # in the mode `m` (`{ carried; inherited; }`). It is the call a nesting type's called form made,
  # field for field, built from what the type states as data: its module set plus one entry per
  # seed definition, the placing fold's `loc` as the prefix, and its own arguments, with `name`
  # carried by the positioned knot (`positionArgsAt`, resolved by `positionNameOf`).
  # It is the export BRIDGE's child (item 7, OQ11 (d)), where no gen evaluation holds the tree: one
  # root evaluation per nested tree, as many as the called form made. It is a MERGE, so with no
  # definition it is still the tree at `loc`, named by it, as nixpkgs' `submoduleWith` merges `[ ]`;
  # the tree over none, with `nests.empty`'s arguments, is the type's EMPTY VALUE
  # alone, which every empty value folded through the bridge reads, `emptyTreeAt` below
  # (`interface.emptyAccessor`, item 4). It is a ROOT evaluation, so the trees it holds are its own
  # children.
  # It is driven on a root knot, never a partial one, whatever `nests.partial` says: a partial fold's value
  # is definitions a later gen fold completes, and nothing folds a foreign evaluation's value again, so
  # the export bridge's ROOT serves the full fold. Only the root: a partial tree
  # nested below it is a child of this evaluation, selected by its own type in `childTree`, and stays partial,
  # because its reader is the gen fold that consumes it (a guard carrier under a mounted aspect tree), so a
  # nixpkgs consumer at depth 1 or more reads its definitions.
  nestedTreeAt =
    let
      # The strict bridge driver is shared by all positions on this surface.
      knotRootPositioned = knotRoot // {
        positioned = true;
        mode = "projection";
        drive = driveKnotMinting "projection";
      };
      nestedTreeAt =
        m: site:
        # the bridge's child carries how many of its modules are the site's definitions on its own knot, read only
        # where its `_module.args` record is: a field of the request would be paid by every evaluation
        evalModuleTreeWith
          (
            (
              if site.verify or false then
                (
                  if site.nests.__stockSurface or false then
                    site.nests.root or (knotRoot // { stock = true; })
                  else
                    knotRoot
                )
                // {
                  positioned = true;
                }
              else if site.nests.__stockSurface or false then
                (site.nests.root or (knotRoot // { stock = true; }))
                // {
                  positioned = true;
                  mode = "projection";
                  inherit (knotRootPositioned) drive;
                }
              else
                knotRootPositioned
            )
            // (
              if site ? open then
                {
                  seeds = length site.defs;
                  inherit (site) open;
                }
              else if site.verify or false then
                {
                  seeds = length site.defs;
                  verify = true;
                }
              else
                { seeds = length site.defs; }
            )
          )
          m.carried
          m.inherited
          (
            {
              modules = site.nests.modules ++ map site.nests.entry site.defs;
              prefix = site.loc;
              inherit (site.nests) specialArgs check coreShortCircuit;
            }
            // (
              if site ? __openRoot then
                {
                  root = site.__openRoot // {
                    nests = site.nests;
                    collected = map site.nests.entry site.defs ++ site.nests.modules;
                  };
                }
              else
                { }
            )
            // (if (site.nests.class or null) == null then { } else { inherit (site.nests) class; })
            // (if site.nests ? instance then builtins.intersectAttrs instanceSlot site.nests else { })
          );
    in
    nestedTreeAt;
  # The door's EMPTY VALUE: the tree over no definitions at no position, named by the placeholder,
  # as nixpkgs' `emptyValue` is `base.config`.
  emptyTreeAt =
    m: site:
    (
      if !(site.verify or false) then
        closedTree (
          (site.nests.root or knotRoot)
          // {
            mode = "projection";
            drive = driveKnotMinting "projection";
          }
        )
      else if site.nests.__stockSurface or false then
        closedTree (site.nests.root or (knotRoot // { stock = true; }))
      else
        closedRoot
    )
      m.carried
      m.inherited
      (
        {
          modules = site.nests.modules;
          inherit (site.nests) coreShortCircuit;
          inherit (site.nests.empty) prefix specialArgs check;
        }
        // (if (site.nests.class or null) == null then { } else { inherit (site.nests) class; })
        // (if site.nests ? instance then builtins.intersectAttrs instanceSlot site.nests else { })
      );

  # ── THE ENGINE'S THREADED TWIN ───────────────────────────────────────────
  # The CALLED fold over the type whose fold is its threaded form, bound to the evaluation's
  # accessor `ev` (`{ position; containerNodes; child; }`). So the discharge, priority, order and
  # `verify` spine is the called fold's own — one text, not a second copy that could drift from it —
  # and a type carrying no sibling (a leaf, a foreign fold, a fold nothing nests under) folds
  # exactly as it does called: that is the twin's PRESENCE ARM (gate C3). The type is first HOMED,
  # where it is bound to its position (`interface.homedAt`): a recognised foreign container becomes
  # gen's own, and an unrecognised one declaring a gen nesting element threads through its own
  # `substSubModules` rebuild, or is refused by name before any fold is taken
  # (`interface.threadedForeign`).
  #
  # The bound record states exactly what the spine reads of a type that brings a fold: the fold,
  # the empty value and `verify` (the rest is read only where no fold is brought), so binding it
  # copies none of the type's other fields. A nesting type's reporting twin rides beside its
  # threaded fold (`.reported`, which the rich fold selects on), and its EMPTY value is its threaded
  # fold over no definitions through its accessor's empty view (`interface.emptyAccessor`): the
  # child at this position with an empty seed, never the type's own `whenEmpty`, which for a
  # free-standing type is the bridge's root evaluation (item 1).
  threadedAs = threadedAsWith 0;
  threadedAsStep = threadedAsWith 2;
  # `carry`: 0; 1, a position a carrying chain reaches (`mergeDefsThreadedCarrying`); 2, an option's step. A `nullOr`
  # bound with carry > 0 folds its element through the carrying fold, so the element's refusal is handed up as its
  # value, as nixpkgs' `nullOr` hands its element's `headError` up; at the step it is thrown, where nixpkgs'
  # `mergeDefinitions` throws it. The fold is `nullOr`'s threaded one written from its record's own `split`, so a
  # construction carries nothing for it; null, and null beside a value, are the record's own fold's. A record
  # stating `verify` judges the fold's value itself, so it is never bound through it.
  threadedAsWith =
    carry: ev: type:
    if isAttrs type && type ? mergeDefs.threaded then
      let
        mergeDefs =
          if type.mergeDefs ? threadedReported then
            let
              # the strict and reporting folds owe the record's check where a wrapper rewrote it
              # (`interface.rewroteCheck` restated inline for cost), and under the provenance test
              # below, as the check branch does
              rewrote =
                type ? _checkWitness
                && type ? check
                && (
                  type.check != type._checkWitness
                  ||
                    !(type ? verify)
                    && (type ? split || type ? choose || type ? nests || type ? mergeDefs.completed)
                    && (type.mergeDefs.completed._checkWitness or null) != type._checkWitness
                );
            in
            {
              __functor =
                _:
                if rewrote then
                  interface.checkedFold (
                    if type.check ? __verifyProjection then type // { check = type.check.__verifyProjection; } else type
                  ) (type.mergeDefs.threaded ev)
                else if
                  type ? _checkWitness
                  && type ? check
                  && type ? nests
                  && type.mergeDefs != (type.mergeDefs.completed.mergeDefs or null)
                then
                  interface.checkedFold type (type.mergeDefs.threaded ev)
                else
                  type.mergeDefs.threaded ev;
              # `reported` is the record's own reporting fold, which the reporting caller reads: a rewritten check is
              # judged over it, and a rewritten fold alone keeps it raw, since it then serves nixpkgs' value
              reported =
                if rewrote then
                  s:
                  interface.checkedFold (
                    if type.check ? __verifyProjection then type // { check = type.check.__verifyProjection; } else type
                  ) (type.mergeDefs.threadedReported ev s)
                else
                  type.mergeDefs.threadedReported ev;
            }
          # A `check` a foreign wrapper rewrote is carried onto the threaded fold HERE, before the
          # record is re-bound to the fields below, which do not include it.
          # gen-types' `rewritesCheck`, restated inline for cost; the construction door holds the
          # spelling to the protocol (`lib/default.nix`).
          else if
            type ? _checkWitness
            && type ? check
            && (
              type.check != type._checkWitness
              ||
                (type ? split || type ? choose || type ? nests || type ? mergeDefs.completed)
                && !(type ? verify)
                && (type.mergeDefs.completed._checkWitness or null) != type._checkWitness
              # a nesting fold is the record's own only while it is the fold the record was completed with
              # (the completion's tie): a `//` copy rewriting `threaded`, or replacing the fold whole, owes the
              # record's own check per definition
              || type ? nests && type.mergeDefs != (type.mergeDefs.completed.mergeDefs or null)
            )
          then
            (
              if type.check ? __verifyProjection then
                interface.checkedFold (type // { check = type.check.__verifyProjection; }) (
                  type.mergeDefs.threaded ev
                )
              else
                interface.checkedFold type (type.mergeDefs.threaded ev)
            )
          # a `check` on a record carrying no witness is a foreign one, judged before the threaded fold as
          # `ownFold` judges it before the called one; a threaded foreign container's
          # already rides on the fold `interface.threadedForeign` built
          else if
            !(type ? _checkWitness || type ? __threadedForeign || type ? __openForeign)
            && type ? check
            && !(type ? verify && type ? __typeSelf)
          then
            (
              if type ? admits then
                interface.checkedFold (type // { check = v: type.check v && type.admits v; })
              else
                interface.checkedFold type
            )
              (type.mergeDefs.threaded ev)
          else if carry > 0 && !(type ? verify) && (type.mergeDefs.container or null) == "nullOr" then
            (
              loc: defs:
              let
                elements = type.split loc defs;
                e = head elements;
                # `loc`, not `e.loc`: the position adds no step (`types.nix` `nullOr`)
                r = mergeDefsThreadedCarrying ev loc e.type e.defs;
              in
              if elements == [ ] || e.type == null then
                type.mergeDefs.threaded ev loc defs
              else if carry == 2 && r ? __genHeadError then
                throw r.__genHeadError.message
              else
                r
            )
          else
            type.mergeDefs.threaded ev;
        # the record nixpkgs keeps at this position: below a root its fix-up does not rebuild, the one written
        # here. The root is asked only for a record the rebuild would reach, by asking the accessor's `child` with the
        # accessor itself (`evAt`), which reads the root's type off the key walk's position records, so a position read
        # with a definition pays nothing for it
        whenEmpty =
          # presence first (a nesting record, or one stating gen's word, which `keptEmpty`'s rebuild branch asks), so a
          # record no rebuild reaches pays no call; every foreign field is read by `interface` (C-1)
          if type ? __openEmpty then
            if type.__openEmpty.reached && ev.child ev then
              type.__openEmpty.rebuilt
            else
              interface.importedEmpty type
          else if !(type ? nests || type ? whenEmpty) || !(interface.rebuildsRecord type) then
            whenEmptyOf type
          # every accessor answers, by one read: an evaluation's (`evAt`) reads its root off the key walk, the bridge's
          # states it (`rootRebuilds`; the export's `false`). The record written is read by its own field: a record
          # stating a module set states `emptyValue` (the boundary mints it), so `importedEmpty` is that read
          else if !(ev.child ev) then
            interface.importedEmpty type
          else if type ? nests then
            { value = type.mergeDefs.threaded (interface.emptyAccessor ev) [ ] [ ]; }
          else
            whenEmptyOf type;
      in
      if type ? verify then
        {
          inherit mergeDefs whenEmpty;
          inherit (type) verify;
        }
      else
        { inherit mergeDefs whenEmpty; }
    else
      type;
  # Under `lazyAttrsOf`'s fold (`ev.under`, set by that fold alone), a position the key walk made a
  # CONTAINER NODE (`containerAt`) is not folded inline: it is read off that node,
  # whose own fold is this one at the same `loc`, over the same definitions.
  # Applied to its fold once, at the two bindings below, so a call allocates what a twin spelled out does.
  threadedWith =
    let
      threadedUnder =
        ev:
        let
          read = (ev.child { inherit (ev) position; }).value;
        in
        {
          mergeDefs = _: _: read;
          whenEmpty.value = read;
        };
      # `bound` is `threadedAs` or a carrying binding, applied once where the fold is named, so a position pays the
      # environment of `threadedAs` alone
      threadedWith =
        bound: fold: ev: loc: type:
        let
          t = interface.homedAt "evalModuleTree" loc type;
        in
        fold loc (
          if
            (
              if ev.under or false then
                containerAt loc t
              else
                (ev.exactAt or null) != null && unionNodeAt ev loc t
            )
          then
            threadedUnder ev
          else if
            ev ? emptyChild
            && t ? nests
            && (t.mergeDefs.completed or null) != null
            && t.nests != (t.mergeDefs.completed.nests or null)
          then
            bound (
              ev
              // {
                child =
                  site: ev.child (if isAttrs site && site ? nests then site // { inherit (t) nests; } else site);
                emptyChild =
                  site: ev.emptyChild (if isAttrs site && site ? nests then site // { inherit (t) nests; } else site);
              }
            ) t
          else
            bound ev t
        );
    in
    threadedWith;
  mergeDefsThreaded = threadedWith threadedAs mergeDefs;
  # The threaded twin of `mergeDefsCarrying`.
  mergeDefsThreadedCarrying = threadedWith (threadedAsWith 1) mergeDefsCarrying;
  # The threaded twin of `mergeDefsPartial`: the same accessor rule, folding partially.
  mergeDefsThreadedPartial = threadedWith threadedAs mergeDefsPartial;
  # The fold's half of the walk's container-node rule (`keyWalk`): a container `containerAt` holds
  # at an exact container's element (`exactAt`, never the walk's own root), other than an
  # attribute-keyed one (`keyedOverAt`), is read off its node.
  # Asked only of a marked element (`types.exactThread`), so an unmarked fold calls nothing here.
  unionNodeAt =
    ev: loc: t:
    ev.containerNodes or false
    && ev.position != [ ]
    && ev.exactAt == ev.position
    && isAttrs t
    && !(keyedOverAt loc t)
    && containerAt loc t;
  # An ATTRIBUTE-KEYED container of gen's own (`lazyAttrsOf`, or an `attrsOf` whose element is not
  # itself keyed over-approximately, or a stock one re-homed as one) at an exact container's element
  # is keyed OVER-APPROXIMATELY in the enclosing group: its candidate keys are the attribute names of
  # its definitions, already forced to WHNF by the exact container above, so keying them forces
  # nothing nixpkgs does not. An `attrsOf` over an element that would itself key over-approximately
  # is a container node instead, one per element of the exact container above, which is the unit
  # nixpkgs merges: that element's keys are its definitions' data, read when the element is. One
  # predicate, read by the walk (`keyWalk`) and the fold (`unionNodeAt`).
  keyedOverAt =
    let
      keyedOverMemberAt = throughNullOr keyedOverAt;
      keyedOverAt =
        loc: t:
        !(t ? choose || t ? __threadedForeign || t ? __openForeign)
        && (
          ((t.mergeDefs.container or null) == "lazyAttrsOf" && t ? carries.element)
          || (
            (t.mergeDefs.container or null) == "attrsOf"
            && t ? carries.element
            && !(keyedOverMemberAt loc t.carries.element)
          )
        );
    in
    keyedOverAt;
  # An element's predicate, looked through `nullOr`, which adds no step: would it key
  # over-approximately (`keyedOverAt`), or is it a container (`containerAt`)? Over any other element
  # an `attrsOf` keys over-approximately itself: an element that is a container is then a node in the
  # over-approximating regime, one per inner element, read by the fold through the element's own mark
  # (`interface.mayFoldNested`), so no lazy unit is minted twice.
  # Here and in `containerAt`, `keyWalk` and `unionKeys`, a container is told by what it CARRIES: a
  # record NAMED `nullOr` or `attrsOf` stating no `carries.element` (a foreign one re-homing does not
  # recognise) reads as any foreign record does.
  # Bound once per predicate (the two bindings below): a walk that passed `pred` at every step would
  # allocate one more env per step than a walk written out per predicate.
  throughNullOr =
    pred:
    let
      go =
        loc: t0:
        let
          m = interface.homedAt "evalModuleTree" loc t0;
        in
        if isAttrs m && (m.mergeDefs.container or null) == "nullOr" && m ? carries.element then
          go loc m.carries.element
        else
          pred loc m;
    in
    go;
  # THE FOLD'S HALF OF THE CONTAINER NODE, at gen's `defineType` door (generalized,
  # ADR-0039). The walk mints a node under every over-approximating container
  # that adds a step (`keyWalk`); WHAT it minted at a position is the evaluation accessor's
  # (`containerNodeAt`), never re-decided from this record. So every container built
  # through the door reads its node at its own threaded entry, below the walk's own root, wherever
  # the walk minted one, whoever calls its fold: a consumer's fold threads the accessor it was given,
  # extended by its step, and needs nothing else. The walk reads a record's container status off its
  # fold (`mergeDefs.container`), which a `//` copy carries with the fold it takes, so a renamed record
  # and a record whose fold is rewritten read to the walk as the fold the guard's `self` runs.
  # A nested tree and a leaf are never nodes, so their folds are not wrapped: a nested tree's fold
  # gains only the record it was completed with (below), and a leaf has none. The guard reads
  # attribute presence only, because every type built pays it.
  readsMintedNode =
    self: t:
    # AN IMPORT'S CHECKED FOLD IS TIED HERE, ONCE, to the record this door completes over it: the import door builds
    # it over that record's check and leaves its completion open (`completed = null`, interface.nix's import arm),
    # and only that open slot is filled, so a fold carried from another record by `//` (its completion named, or
    # removed) is never certified as this one's
    if t ? mergeDefs.unchecked && (t.mergeDefs.completed or false) == null then
      t
      // {
        mergeDefs = t.mergeDefs // {
          completed = self;
        };
      }
    else if !(isAttrs t) || !(t ? mergeDefs.threaded) then
      t
    # A NESTING FOLD IS TIED ONCE, by the door that completes its constructor's record: a
    # submodule's fold closes over the `admits` its record states, so it carries the record it was completed
    # with as a container's does. A nesting fold holding a completion already keeps it, and is never re-tied:
    # a fresh fold record per door would let `==` of two doored copies walk the cycle through `completed`.
    else if t ? nests then
      # a witnessed record arriving with no completion on its fold took that fold by `//` (the constructor's own
      # record reaches this door unwitnessed), so the door does not tie it, as a container's door does not
      if t ? split || t ? choose || t.mergeDefs ? completed || t ? _checkWitness then
        t
      else
        t
        // {
          mergeDefs = t.mergeDefs // {
            completed = self;
          };
        }
    else if !(t ? split || t ? choose) then
      t
    else
      t
      // {
        mergeDefs = t.mergeDefs // {
          # THE FOLD CARRIES THE WITNESS OF THE RECORD IT WAS COMPLETED WITH: a record's
          # `check` is its own exactly when its constructor's fold enforces the domain the check is derived
          # from, so the witness that licenses skipping the check is the fold's as much as the check's. Tied
          # here, at the door, to the record this door completes; a fold arriving under another record's
          # witness, or completed already under a record that is not this one (a `//` copy that took a
          # fold, with or without a witness of its own), keeps what it states, so no door re-ties a fold it
          # did not complete. A record arriving with no witness over a fold that states none (a
          # constructor's, a derivation's cut) is the fold's own. The fold holds that record itself, a
          # variable and not a thunk, under a name decided as the fold record is built, and readers read
          # `mergeDefs.completed._checkWitness`; so a deep force of a fold record forces its type.
          # A record stating `verify` declares its domain there, and every site judges that `verify`
          # on the merged value, so the per-fold sites never owe it the per-definition `check` (its
          # one-definition projection, which would refuse a merged-value refinement split across
          # definitions).
          ${
            if
              t ? _checkWitness && (t.mergeDefs.completed._checkWitness or null) != t._checkWitness
              || !(t ? _checkWitness) && t.mergeDefs ? completed
            then
              null
            else
              "completed"
          } =
            self;
          threaded =
            ev:
            if (ev.containerNodes or false) && ev.position != [ ] then
              loc: defs:
              let
                minted = containerNodeAt ev;
              in
              if !(containerAt loc self) || minted == null then
                t.mergeDefs.threaded ev loc defs
              else if !(builtins.isBool minted) then
                throw (accessorUnansweredRefusal loc self)
              else if minted then
                (ev.child { inherit (ev) position; }).value
              else
                throw (containerReadAsTreeRefusal loc self)
            else
              t.mergeDefs.threaded ev;
        };
      };
  # What the key walk minted at the fold's position, as the accessor states it (`evAt`): `true` a
  # container node, `false` another child (a nested tree), `null` nothing.
  containerNodeAt =
    ev:
    ev.child {
      inherit (ev) position;
      __genMergeMinted = true;
    };
  # The fold's type is a container, and the walk keyed its position as a nested tree: the record states
  # a nested tree's `nests` over a container's fold, which no constructor builds. Refused by name
  # where reading a container's value off a tree's record would abort uncatchably (ADR-0025 item 1).
  containerReadAsTreeRefusal =
    loc: t:
    "gen-merge: `evalModuleTree': option `${showOption loc}': its type `${t.name or "<container>"}' folds as a container, but the key walk keyed this position as a nested tree, so the two read the type's structure differently; a type record copied with `//' to state a nested tree (`nests') over a container's fold reads as a nested tree to the walk. Build the type through the constructor of the fold it states";
  # The accessor a container's fold was handed does not answer what the walk minted (`containerNodeAt`
  # read neither `null` nor a bool): a consumer container's threaded fold rebuilt or narrowed the site
  # record its element's accessor passes to `child`. Refused by name where reading the answer would
  # abort uncatchably (ADR-0025 item 1).
  accessorUnansweredRefusal =
    loc: t:
    "gen-merge: `evalModuleTree': option `${showOption loc}': its type `${t.name or "<container>"}' folds as a container, but the evaluation accessor its fold was handed does not state what the key walk minted here: a container's threaded fold above it rebuilt or narrowed the site its accessor's `child' receives. Extend the accessor it was handed (`ev // { position = …; }`) and pass `child' its site whole";

  # The evaluation's accessor at one group of a node of the one evaluation: a nested tree is read through the reading node's own record, as its `nested` child at the
  # group and the fold's position, never through an identifier.
  # `host`: the reading node's `reader` and its `result`, whose `_nested.positions` are the walk's
  # own records by group, from which its `nested` children are minted. The accessor answers three
  # questions: its child at a position (`child { position; }`); asked with `minted`, WHAT the walk
  # minted there (`containerNodeAt`), read off those records and never re-derived from a type:
  # `true` a container node, `false` another child, `null` nothing; and, asked with `positions`, the
  # group's records themselves, which an `attrsOf` of nested trees at the root folds instead of
  # splitting its definitions again (`types.nix` `attrsOfWith`). One field answers
  # all three, so an accessor record costs nothing for the second or the third.
  # Asked with an ACCESSOR (a site stating `containerNodes`: this one, or one copied from it at a deeper position), does
  # nixpkgs' fix-up REBUILD the record at its position (`threadedAs`' `whenEmpty`): does the ROOT of the
  # position's group state a module set? Where it states none the record is the one written there. A container node's root is its
  # own position record's group's. Other positions use the walk's record where present. An open group still
  # supplies its root type for a missing child. Only a missing group defaults to rebuilt (`true`).
  # The freeform group has no root to ask: nixpkgs
  # fixes up no freeform type (`interface.isOptionRoot`), whose record is the value `optionType.merge` already kept
  # (one declaration) or rebuilt (several; `mergeTypeDefs` mirrors it), so every position on its plane holds the
  # record written there. It is read off records the walk already holds, so the accessor carries
  # nothing for it, and a position read with a definition never asks.
  # Recover the declaring group even where a foreign call has no position in its parent.
  openGroup =
    host: arg:
    if arg == "container" then
      (host.reader.getHostAt "positions").group
    else
      let
        name = if arg ? read then arg.name else arg;
        steps = if name == "freeform" then [ ] else (import ./safe-route.nix) name;
      in
      (builtins.foldl' (t: k: t.u.${k}) host.result._nested.trie steps).g.positions.group;
  evAt = host: arg: {
    position = [ ];
    containerNodes = true;
    child =
      site:
      if site ? __genMergeMinted then
        let
          r =
            ((import ./positions.nix).at host.result._nested.positions (
              if !(arg ? read) then arg else arg.name
            )).${builtins.toJSON site.position} or null;
        in
        if r == null then null else r.mode == "container"
      else if site ? positions then
        if arg ? positions then
          arg.positions
        else
          (import ./positions.nix).at host.result._nested.positions (if !(arg ? read) then arg else arg.name)
      else if site ? containerNodes then
        # the group's fields bound as formals: the root test is asked of a variable, so a read allocates no thunk
        (
          {
            name ? (if !(arg ? read) then arg else arg.name),
            type,
            ...
          }:
          name != "freeform" && (type == null || interface.rebuildsRecord type)
        )
          (
            if arg == "container" then
              (host.reader.getHostAt "positions").group
            else
              (((import ./positions.nix).at host.result._nested.positions (
                if !(arg ? read) then arg else arg.name
              )).${builtins.toJSON site.position} or {
                group =
                  ((import ./positions.nix).at host.result._nested.positions (
                    if !(arg ? read) then arg else arg.name
                  )).group or {
                    type = null;
                  };
              }
              ).group
          )
      else if site ? rootEntry then
        (openGroup host arg).root or null
      else if !(arg ? read) then
        host.reader.getNta "nested" arg (builtins.toJSON site.position) knotAttr
      else
        arg.read (builtins.toJSON site.position) knotAttr;
  };
  # A type bound at a declared option or at the freeform plane, threaded where it may nest and the
  # evaluation reads its nested trees as children (`mode.reader`). The public `mergeOption` carries
  # no reader, so a nesting type there folds CALLED, and refuses. `isAttrs` first answers as `canNest`'s own first
  # arm does, forcing the same `type`, so it moves no answer; it spares a non-record the walk's instantiation, and
  # the process plane's counts are its only oracle. The group (the option's path below the tree's prefix, `toJSON`-encoded)
  # is spelled in the threaded arm, the only one that reads it, so an option that does not nest builds no key.
  threadedIn =
    mode: parent: key: type:
    # A singleton native family already has its canonical name. A keyed fold
    # can also read its own root terminal without decoding that name again.
    if mode ? reader && isAttrs type && interface.canNest type then
      threadedAsStep (evAt mode (
        if !(mode.stock or false) && parent == null && isAttrs mode.result._nested.positions then
          builtins.toJSON [ key ]
        else
          {
            positions =
              if parent == null then
                mode.result._nested.trie.u.${key}.g.positions
              else
                (import ./positions.nix).at mode.result._nested.positions (
                  builtins.toJSON (builtins.head parent ++ [ key ])
                );
            name = builtins.toJSON ((if parent == null then [ ] else builtins.head parent) ++ [ key ]);
            read =
              (if parent == null then scope.ntaCursor mode.reader "nested" else builtins.elemAt parent 1) key
                null;
          }
      )) type
    else
      type;

  # ── THE KEY WALK (S1 RULED (ii) for class (b), (iii) for (a)) ──
  # Which positions of an option's value are nested trees, each with the ADDRESSES of the
  # definitions its fold receives. The walk reads the containers' own `split` (the binding their
  # value folds read, so the positions it keys are the positions a fold reads), and at each element
  # takes the fold's own passes over the element's definitions — discharge, priority, order — in
  # their path-carrying form, so each surviving definition keeps the path that reaches it.
  #
  # A definition here is `{ file; value; at; }`: `at` is its path from the addressed group's list
  # (`[ i "value" … ]`). `split` builds each element's definitions from its input's, keeping `file`,
  # so the walk hands it definitions whose `file` is the whole record and reads the address back
  # off each element's; an element adds the step that selects it from that definition's value
  # (`listOf`'s step is `[ d i ]`, whose `d` selects the DEFINITION, so its value step is `i`).
  # A list of property-free definitions is its own answer (every pass is the identity on it: one
  # bare definition each, all at the default priority, none an order marker), so it is returned
  # whole, as `dischargeProperties`' own `isProperty` fast path does per value.
  addressedDefs =
    let
      inherit (priority) dischargeDefAt;
      addressedDefs =
        defs:
        # Attribute presence is false on a non-record. A thrown value still throws.
        if all (d: !(d.value ? _type)) defs then
          defs
        else
          let
            discharged = concatMap dischargeDefAt defs;
            winners = filterOverrides discharged;
          in
          if any (w: isOrderMarker w.value) winners then
            sortProperties (
              map (w: if isOrderMarker w.value then w // { at = w.at ++ [ "content" ]; } else w) winners
            )
          else
            winners;
    in
    addressedDefs;

  # ── THE CONTAINER NODE's POSITION ───────────────────────
  # Below a step under an over-approximating container (`lazyAttrsOf`, or any other: a consumer's
  # stepped `defineType` container, a renamed one), a position whose type keys its nested trees by
  # reading their definitions —
  # a container that is not itself a nested tree, or a union with such a member (looked through
  # `nullOr` and nested unions, as `unionKeys` walks them) — is promoted to a node of its own: the
  # node's key walk runs over its definitions only, exactly (`under = null`), so keying one of its
  # trees forces no sibling's. The one predicate is read by the walk (`keyWalk`) and by the fold
  # (`mergeDefsThreaded`), so a node the walk mints is the node the fold reads: `lazyAttrsOf` marks its
  # elements itself, and every other container's fold reads what the walk minted at its position
  # (`readsMintedNode`, at the `defineType` door). `nullOr` at the position itself adds no step and is
  # looked through by both, never promoted.
  # The predicate's member test reads a member's held answer (`homedTypeAnswers`, `homedAt`'s rebuild arm, which
  # holds this predicate's answer through interface.nix's `containerAt` formal). THE WALK AND THE FOLD READ IT
  # IDENTICALLY: the key walk reads a re-homed record's held answer, and the fold (`threadedWith`, `unionNodeAt`,
  # `readsMintedNode`) asks the predicate, whose own walk over the same record is what that answer holds, so the two
  # cannot disagree; were they to, the key walk's invariant refusals (`stepContainerInvariantRefusal`,
  # `unionStepContainerInvariantRefusal`) are raised. A held answer in a shape the engine does not write is refused by
  # one text, written at each of its six reading sites (two here, four in `keyWalk`) so that no library instance binds
  # a name for it.
  containerAt =
    let
      # the member test, `throughNullOr containerAt` with the member's held answer read in place of its walk
      # (`homedTypeAnswers`, `homedAt`'s rebuild arm): a union's members are its alternatives, and this
      # walk never descends a container's element (it stops at `t ? split`), so a held answer it reads is a
      # member's, never an element's, and no cycle through `carries.element` reaches it
      containerMemberAt =
        loc: t0:
        # a member holding its answers is gen's own record (`carries`), which homing returns unchanged, so it is read
        # without the call; a `nullOr` is looked through first, as below
        if
          t0 ? homedTypeAnswers && !((t0.mergeDefs.container or null) == "nullOr" && t0 ? carries.element)
        then
          t0.homedTypeAnswers.containerAt
            or (throw "gen-merge: the option type `${t0.name or "<type>"}' states `homedTypeAnswers', the type-only answers the engine holds on a re-homed record, in a shape the engine does not write; it is not a field a type states")
        else
          let
            m = interface.homedAt "evalModuleTree" loc t0;
          in
          if m ? __openForeign then
            true
          else if !(isAttrs m) then
            containerAt loc m
          else if (m.mergeDefs.container or null) == "nullOr" && m ? carries.element then
            containerMemberAt loc m.carries.element
          else if m ? homedTypeAnswers then
            m.homedTypeAnswers.containerAt
              or (throw "gen-merge: the option type `${m.name or "<type>"}' states `homedTypeAnswers', the type-only answers the engine holds on a re-homed record, in a shape the engine does not write; it is not a field a type states")
          else
            containerAt loc m;
      containerAt =
        loc: t:
        isAttrs t
        && !(interface.isNesting t)
        && interface.canNest t
        && (
          if t ? choose then
            any (containerMemberAt loc) (t.carries.alternatives or [ ])
          else
            !((t.mergeDefs.container or null) == "nullOr" && t ? carries.element) && t ? split
        );
    in
    containerAt;

  # `under`: `null` where every enclosing container keys EXACTLY (`attrsOf`, `listOf`, `nullOr`,
  # whose key sets already read each element's definitions to WHNF), else the name of the enclosing
  # container that OVER-APPROXIMATES (`lazyAttrsOf`, and every other split container whose fold sets
  # no mark: gen-aspects' `aspectsRoot`, or a freeform plane typed by one). The answer is a list of
  # `{ key; type; member; loc; defs; }`, where `member`
  # is the type the child evaluates under, forced only when the child's `result` reads it.
  #   · a nesting type IS a key, and its own member;
  #   · a UNION holding a CONTAINER member (`containerAt`) is keyed where it is READ: under an
  #     exact container it is a CONTAINER NODE, and at the walk's own root (an option's position, or
  #     a node's) its `choose` decides the member walked, as its fold's does, so no sibling's read
  #     runs a member's code;
  #   · so is a FOREIGN container `homedAt` threads (`__threadedForeign`): under an exact container
  #     it is a CONTAINER NODE, since only its own `merge` decides its steps; at the walk's own root
  #     it is walked through its `split`, as the position read is the position keyed;
  #   · any other UNION is walked member by member at its own position (below); the walk never
  #     applies `choose` there, so a union's member is decided where the child is read;
  #   · under an exact container, any other container is keyed where it is READ too, so no sibling's
  #     read splits or forces its definitions: an attribute-keyed one (`keyedOverAt`) keys
  #     over-approximately, by its definitions' attribute names, and every other one is a CONTAINER
  #     NODE;
  #   · at the walk's own root, a container is walked through its `split`, where it keys exactly;
  #   · under an over-approximating container that ADDED NO STEP (`unique`, `coercedTo`, so the
  #     position is the walk's own root), the position is walked as the root is: that container's
  #     fold is its element's over the same definitions, so keying forces nothing the read does not;
  #   · below a step under any over-approximating container, a position `containerAt` holds is a
  #     CONTAINER NODE (generalized): one record,
  #     marked `container`, whose own walk keys it over its own definitions (`containerNode`), so
  #     keying it forces no sibling; `nullOr` adds no step and is looked through.
  # Only an EXACT container's elements have their definitions forced to key them, as that
  # container's own fold forces them; an over-approximated position's definitions are a thunk,
  # read when its seed is.
  # Only the selected group is projected. No other terminal is read.
  candidates =
    args:
    if prelude.isFunction scope.mkCandidates then
      scope.mkCandidates args
    else
      throw "gen-merge: declares a `scope' whose mkCandidates cannot be applied";
  keyWalk =
    let
      # INVARIANT REFUSALS of the key walk (ADR-0039). Below a step under an
      # over-approximating container, every position `containerAt` holds is a container node, a union with
      # a container member included, so the walk never keys such a container in place. These are reached
      # only where the walk and `containerAt` disagree about a type, which is a gen-merge defect, not a
      # declaration's.
      stepContainerInvariantRefusal =
        group: under: t:
        "gen-merge: nta: option `${showOption group}': invariant: the key walk reached `${t.name or "<container>"}' of nested trees below a step under `${under}' as no container node, where `containerAt' makes it one; the walk and `containerAt' disagree. This is a gen-merge defect";
      # WHERE HOMING RETURNS A TYPE UNCHANGED, read off the type alone: `interface.homedAt`'s first arm, its tests in
      # its order (gen's own record, a nesting one, or a record holding an answer the engine writes). Its `loc` reaches
      # only refusal text, and this arm raises none, so a walk passing the type itself where this holds reads what the
      # per-key call returns, and a walk calling `homedAt` where it fails names the key in any refusal
      # (`ci/tests-error/union-fold.nix`, the key walk's homing refusal; `tests-process.nix`'s `union-fold` pin).
      homedAsIs =
        e:
        !(isAttrs e)
        || e ? verify
        || e ? carries
        || e ? __threadedForeign
        || e ? __openForeign
        || e ? importedTypeWalkFuel && (e.importedTypeWalkFuel == { } || e.importedTypeWalkFuel ? fuel)
        || interface.isNesting e;
      # A definition a FOREIGN merge built (the threaded split's site, below a nixpkgs container's own
      # merge) has no declaration address: the merge may reorder, filter, merge or construct its
      # definitions, and hands each only nixpkgs' `{ file; value; }`, so no declaring position survives
      # it (ADR-0034: what has no structural identity gets none, and a named refusal where one is
      # demanded). Read only by a nesting type that declares `nests.declAt`.
      foreignDeclAtRefusal =
        group: loc: t:
        "gen-merge: `declAt': option `${showOption group}': the definition at `${showOption loc}' was built by the foreign merge of `${t.name or "<container>"}', which hands each definition only `{ file; value; }' and states no declaring position, so it has no declaration address${(import ./definition-text.nix).uniqueAdvice t}";
      # The member a union's fold folds through: the choice it made, ended below its member unions (`union.ending`),
      # and again where a member is homed as a union; `null` where no member takes every definition (the fold's
      # refusal).
      chosenAt =
        loc: defs: t:
        if isAttrs t && t ? choose then
          let
            c = strategies.union.ending t loc (plainDefs defs);
          in
          if c == null then null else chosenAt loc defs (interface.homedAt "evalModuleTree" loc c)
        else
          t;
      # A definition list as a fold reads it, without the walk's addresses.
      plainDefs = map (d: {
        inherit (d) file value;
      });
      # THE MEMBER A POSITION'S CHILD EVALUATES UNDER: the type the host
      # fold's own `split` chain reaches at the child's position `rel`, replayed from a union's position
      # with each union's `choose` applied over that position's `loc` and definitions, and each
      # element's definitions passed through the fold's own passes first. The chain reads the bindings
      # the fold reads, so the fold's selection and the child's admission cannot disagree. `null` where
      # the chain does not reach the position: the candidate refusal.
      memberChain =
        t: rel: loc: defs:
        if !(isAttrs t) then
          null
        else if t ? choose then
          memberChain (interface.homedAt "evalModuleTree" loc (
            strategies.union.ending t loc (plainDefs defs)
          )) rel loc defs
        else if interface.isNesting t || !(t ? split) then
          (if rel == [ ] then t else null)
        else
          let
            # `nullOr`'s element adds no step, so it continues the chain at the same position.
            es = filter (e: take (length e.step) rel == e.step) (t.split loc (plainDefs defs));
            e = head es;
          in
          if es == [ ] then
            (if rel == [ ] then t else null)
          else
            memberChain (interface.homedAt "evalModuleTree" e.loc e.type) (drop (length e.step) rel) e.loc (
              addressedDefs (map (d: d // { at = [ ]; }) e.defs)
            );
      # A UNION's keys (v10, S1 RULED (ii)): each member that may nest, in order, at the union's own
      # position, which a union's members add no step to. A nesting member contributes that position; a
      # union member is walked by this same rule. A union holding a container member reaches this walk
      # only under an over-approximating container (`keyWalk` keys it where read otherwise). A position
      # two members key is ONE key (`listToAttrs` keeps the first). Under an
      # over-approximating container, below a step, a union with a container member is a container node
      # (`containerAt`), whose own walk takes this rule with `under = null`; at the walk's own root
      # `keyWalk` walks the union as the root is. So a container member reached here with `under` set is
      # an invariant refusal.
      unionKeys =
        let
          unionStepContainerInvariantRefusal =
            group: under: u: pos: t:
            "gen-merge: nta: option `${showOption group}': invariant: the key walk reached `${u.name or "<union>"}' at position ${builtins.toJSON pos}, whose member `${t.name or "<container>"}' holds nested trees, below a step under `${under}' as no container node, where `containerAt' makes it one; the walk and `containerAt' disagree. This is a gen-merge defect";
          unionKeys =
            under: group: u: pos: loc: defs: t:
            concatMap (
              mt0:
              let
                mt = interface.homedAt "evalModuleTree" loc mt0;
              in
              if !(isAttrs mt) || !(interface.canNest mt) then
                [ ]
              else if interface.isNesting mt then
                [
                  {
                    key = pos;
                    inherit loc defs;
                  }
                ]
              else if mt ? choose then
                unionKeys under group u pos loc defs mt
              else if !(mt ? split) then
                [ ]
              else if (mt.mergeDefs.container or null) == "nullOr" && mt ? carries.element then
                unionKeys under group u pos loc (if under == null then filter (d: d.value != null) defs else defs) {
                  carries.alternatives = [ mt.carries.element ];
                }
              else if under != null then
                throw (unionStepContainerInvariantRefusal group under u pos mt)
              else
                [ ]
            ) (t.carries.alternatives or [ ]);
        in
        unionKeys;
      keyWalk =
        under: group: t: pos: loc: defs:
        if !(isAttrs t) then
          [ ]
        else if t ? __openForeign then
          # An undefined option can still serve the tree constructed by its empty value.
          if (builtins.tryEval (defs == [ ] && !(interface.importedEmpty t ? value))).value then
            [ ]
          else
            [
              {
                key = pos;
                open = interface.openChildRefusal group loc t;
              }
            ]
        else if
          !(
            if t ? homedTypeAnswers then
              t.homedTypeAnswers.canNest
                or (throw "gen-merge: the option type `${t.name or "<type>"}' states `homedTypeAnswers', the type-only answers the engine holds on a re-homed record, in a shape the engine does not write; it is not a field a type states")
            else
              interface.canNest t
          )
        then
          [ ]
        else if
          (
            if t ? homedTypeAnswers then
              t.homedTypeAnswers.isNesting
                or (throw "gen-merge: the option type `${t.name or "<type>"}' states `homedTypeAnswers', the type-only answers the engine holds on a re-homed record, in a shape the engine does not write; it is not a field a type states")
            else
              interface.isNesting t
          )
        then
          [
            {
              key = pos;
              type = t;
              member = t;
              inherit loc defs;
            }
          ]
        else if t ? collection then
          # A collection its entries can read is a node wherever it stands, so that they have it as their host.
          [
            {
              key = pos;
              type = t;
              member = t;
              container = true;
              inherit loc defs;
            }
          ]
        else if under != null && pos == [ ] then
          # AT THE WALK'S OWN ROOT (an option's position, or a container node's), UNDER A CONTAINER THAT
          # ADDED NO STEP (`unique`, `coercedTo`): the position is the one read, and its container's fold is
          # its element's over the same definitions, so keying the element forces nothing the read does
          # not (ADR-0039). It is walked as the root is. Below a step it is a container
          # node (the next arm).
          keyWalk null group t pos loc defs
        else if
          pos != [ ]
          && (
            if t ? homedTypeAnswers then
              t.homedTypeAnswers.containerAt
                or (throw "gen-merge: the option type `${t.name or "<type>"}' states `homedTypeAnswers', the type-only answers the engine holds on a re-homed record, in a shape the engine does not write; it is not a field a type states")
            else
              containerAt loc t
          )
        then
          # Below the walk's own root (`pos != [ ]`, which `under != null` implies past the arm above).
          if under == null && keyedOverAt loc t then
            # KEYED OVER-APPROXIMATELY: an attribute-keyed container at an exact container's element. Its
            # candidate keys are its definitions' attribute names, with no definedness pass, and its
            # elements are walked in the over-approximating regime (`under = "lazyAttrsOf"`), whose
            # positions key without forcing their definitions, and whose container elements are nodes
            # (none of them keys over-approximately, `keyedOverAt`). The key set is taken over the container's own
            # domain, through its fold's door (`admitsAll` over `admits`): a position with a definition
            # outside it is refused by name where it is read, before any key under it is read, so it has
            # none.
            if admitsAll t.admits defs then
              let
                # Each key's definitions, grouped once (as `mergeTree`'s `defsByKey`), in `defs`' order, so
                # each key is answered by a lookup rather than a scan of `defs`.
                defsByKey = builtins.zipAttrsWith (_: vs: vs) (
                  map (
                    d:
                    mapAttrs (k: value: {
                      inherit (d) file;
                      inherit value;
                      at = d.at ++ [ k ];
                    }) d.value
                  ) defs
                );
                # the element homed once for every key where homing returns it unchanged (`homedAsIs`), so no key
                # allocates its `loc` for a refusal that cannot be raised; elsewhere each key homes it at `loc.k`, so a
                # homing refusal names the key. Bound lazily: a container with no key forces no element
                element = t.carries.element;
                asIs = homedAsIs element;
              in
              concatMap (
                k:
                keyWalk "lazyAttrsOf" group (
                  if asIs then element else interface.homedAt "evalModuleTree" (loc ++ [ k ]) element
                ) (pos ++ [ k ]) (loc ++ [ k ]) (addressedDefs defsByKey.${k})
              ) (attrNames defsByKey)
            else
              [ ]
          else
            # KEYED WHERE READ: a container in the over-approximating regime (`under != null`), or any
            # other container at an exact container's element (a union's `choose`, a foreign container's
            # own merge, a list's indices, which are the positions its definedness pass leaves, another
            # split container's own `split`, or an `attrsOf` over a container, whose element's keys are
            # that element's data). Under an exact container it is a CONTAINER NODE,
            # whose own walk runs only when the position is read, so no sibling's read forces or splits its
            # definitions (`unionNodeAt`).
            [
              {
                key = pos;
                type = t;
                member = t;
                container = true;
                inherit loc defs;
              }
            ]
        else if
          under == null
          && t ? choose
          && (
            if t ? homedTypeAnswers then
              t.homedTypeAnswers.containerAt
                or (throw "gen-merge: the option type `${t.name or "<type>"}' states `homedTypeAnswers', the type-only answers the engine holds on a re-homed record, in a shape the engine does not write; it is not a field a type states")
            else
              containerAt loc t
          )
        then
          # At the walk's own root (an option's position, or a node's) the position IS the one read, and
          # a union holding a container member is keyed by the member its `choose` takes, as its fold is.
          let
            c = chosenAt loc defs t;
          in
          if c == null then [ ] else keyWalk null group c pos loc defs
        else if t ? choose then
          map (
            r:
            r
            // {
              type = t;
              member = memberChain t (drop (length pos) r.key) loc defs;
            }
          ) (unionKeys under group t pos loc defs t)
        else if !(t ? split) then
          [ ]
        else if under != null then
          (
            if (t.mergeDefs.container or null) == "nullOr" && t ? carries.element then
              keyWalk under group (
                if homedAsIs t.carries.element then
                  t.carries.element
                else
                  interface.homedAt "evalModuleTree" loc t.carries.element
              ) pos loc (filter (d: d.value != null) defs)
            else
              throw (stepContainerInvariantRefusal group under t)
          )
        else
          let
            name = t.name or null;
            # `interface.keysExactly`, read inline: every container the walk splits would pay a call
            # (`ci/tests/nesting-keys.nix` `nesting-keys-keys-exactly-census` holds the two equal)
            exact = t.keysExactly or (name == "attrsOf" || name == "listOf" || name == "nullOr");
          in
          concatMap (
            e:
            # A carried nesting element homes to itself and is already a terminal.
            # Keep the shared addressed definitions and the held-answer checks below.
            (
              if
                e.type ? carries && !(e.type ? homedTypeAnswers) && e.type ? nests && interface.isNesting e.type
              then
                ds: [
                  {
                    key = pos ++ e.step;
                    type = e.type;
                    member = e.type;
                    loc = e.loc;
                    defs = ds;
                  }
                ]
              else
                keyWalk (if exact then null else name) group (
                  if homedAsIs e.type then e.type else interface.homedAt "evalModuleTree" e.loc e.type
                ) (pos ++ e.step) e.loc
            )
              (
                addressedDefs (
                  map (
                    # A threaded foreign split hands its foreign merge `{ file; value; }` alone, so a definition
                    # that merge built carries no address back (`foreignDeclAtRefusal`); every other split is
                    # gen's own and passes the carrier through. Below a foreign split the carrier is told apart
                    # by its `at`, since the foreign merge may write an attrset `file` of its own. Tested inline:
                    # a `let` binding costs every gen-native split a thunk.
                    if t ? __threadedForeign then
                      d:
                      if isAttrs d.file && d.file ? at then
                        {
                          inherit (d.file) file;
                          inherit (d) value;
                          at = d.file.at ++ (if name == "listOf" then [ (prelude.last e.step) ] else e.step);
                        }
                      else
                        {
                          inherit (d) file value;
                          at = throw (foreignDeclAtRefusal group e.loc t);
                        }
                    else
                      d: {
                        inherit (d.file) file;
                        inherit (d) value;
                        at = d.file.at ++ (if name == "listOf" then [ (prelude.last e.step) ] else e.step);
                      }
                  ) e.defs
                )
              )
          ) (t.split loc (map (d: d // { file = d; }) defs));
    in
    keyWalk;

  # ★ GROWTH OVER EMPTY SEEDS, REFUSED BY NAME (a default,
  # *defaulted, reversible*). A child with an empty seed whose own walk keys an empty-seed position
  # adds a generation grown by the TYPE alone, and a recursive nesting type grows such generations
  # without end: enumeration would hang, with no abort and no refusal. A position record counts the
  # run as `emptyRun`: `0` where the seed is non-empty, else its host's own `emptyRun` plus one (a
  # root counts `0`). Where it would exceed `importedTypeWalkFuel` (the S2 walk's bound), the walk
  # refuses at that key. THE STATED PRICE: an undefined chain of `importedTypeWalkFuel` or more
  # directly typed nesting levels is refused even where it is finite; Nix has no reference
  # equality, so recursion and depth cannot be told apart, and the fuel is the bound S2 already
  # prices. Container nodes count as nested trees do (`containerNode`), and there
  # the price falls on enumeration alone: a read through the fold stops at the first undefined
  # container node, whose value is its type's empty value or else refuses as undefined, never a
  # fold. `noun` names the refused position: "nested tree" or "container node", a plain string, so
  # the choice of clause interns no attribute name at load.
  emptyRunRefusal =
    noun: loc:
    "gen-merge: `evalModuleTree': option `${showOption loc}' holds a ${noun} with no definition inside ${toString interface.importedTypeWalkFuel} enclosing ${noun}s that have none either: ${
      if noun == "nested tree" then
        "a nesting type that holds itself grows undefined trees"
      else
        "a container type that holds itself grows undefined container nodes"
    } without end, and the walk refuses past its fuel of ${toString interface.importedTypeWalkFuel} rather than hang. Define the position, or reach the recursion through a container whose keys are data (`attrsOf', `listOf')";

  # The declared options of a tree, in declaration order, each with the definitions the realizer
  # routed to it. ONE ROUTING: `mergeTree` already ran this descent once to
  # build `declaredConfig`, so this reads its result's exposed `declaredPairs` / `defsByKey` / `opts`
  # / `loc` instead of re-running `pushDownProperties` and the key walk a second time. `r` is a
  # `mergeTree` result record; a declared GROUP's own result (`x.m`) carries the same shape, so the
  # recursion below is the same walk `mergeTree` already performed, read rather than repeated.
  realizedLeaves =
    r:
    concatMap (
      x:
      if x ? group then
        realizedLeaves x.m
      else
        [
          {
            path = (if r.parent == null then [ ] else builtins.head r.parent) ++ [ x.name ];
            opt = r.opts.${x.name};
            defs = r.defsByKey.${x.name} or [ ];
            inherit (x) m;
          }
        ]
    ) (builtins.attrValues r.declaredPairs);

  # The `nested` NTA's groups for one tree: per group its `definitions` (`nestedDefinitions` reads
  # them into the host attribute every seed addresses, one list per group, by group ordinal) and its
  # position records (`positionsOf` below, whose `mode` is each position's report mode), from which the
  # builder's key → seed map is read where it is asked. A group is an option path, `toJSON`-encoded,
  # and the freeform plane's reserved `freeform` (never a JSON list). An option group's definitions
  # are the fold's: the routed definitions and the option's default, discharged, priority-resolved
  # and ordered. The freeform plane's are the coalesced definitions its fold takes whole, with nothing
  # discharged above its container.
  noEdges = { };
  nestedGroups =
    args@{
      prefix,
      carried,
      strict,
      sitesAt,
      tree,
      normalize,
      freeform,
      emptyRun,
      anchors,
      selfType,
      emptySelf,
      stock ? false,
    }:
    let
      optionGroup = l: {
        anchorDefs = seedDeclAts.declAtsOfGroup normalize anchors l;
        name = builtins.toJSON l.path;
        loc = prefix ++ l.path;
        type = l.opt.type or null;
        # its nested trees' root entry, carrying the file their own modules inherit: the declaration
        # carrying a type, where that type states a module set (nixpkgs locates only `getSubModules`; an
        # `either` forwards none). One entry per group, shared by every tree at its positions.
        root =
          if
            interface.forwardsModuleSet (l.opt.type or null)
            && !(l.opt ? overridden && length (filter (x: x.decl ? type) (sitesAt (prefix ++ l.path))) > 1)
          then
            {
              _file =
                (head (filter (x: x.decl ? type) (sitesAt (prefix ++ l.path)) ++ [ { file = "<unknown-file>"; } ]))
                .file;
              key = "";
              nk = "";
              m0 = null;
              content = null;
            }
          else
            null;
        hostMode = args;
        # ONE DISCHARGE: the fold's own `typeDefs`, read off the
        # option's merge record. The first arm is where forcing `m` would meet `mergeOptionWith`'s
        # "used but not defined" guard, and there the walk below answers `[ ]` too. An option that
        # declares `readOnly` or `apply` is tested by KEY: forcing `m` would force the `readOnly`
        # value, which the walk never reads, and its re-wrapped `m` carries no `typeDefs` anyway.
        # The last arm runs the passes wherever `m` carries no `typeDefs` (also a warm-reused leaf).
        definitions =
          if l.defs == [ ] && !(l.opt ? default) then
            [ ]
          else if !(l.opt ? readOnly) && !(l.opt ? apply) && l.m ? typeDefs then
            l.m.typeDefs
          else
            map (d: { inherit (d) file value; }) (
              addressedDefs (map (d: d // { at = [ ]; }) (normalize (withDeclaredDefault l.opt l.defs)))
            );
      };
      # No freeform group where the tree declares no freeform type (L5f, its freeform half), decided
      # by KEY presence (`freeform.declared`), never by the type's value: every group's read forces
      # this list's spine, so a value test would force a freeform type written through `config` on
      # every child read. The `canNest` filter over the option groups is NOT taken, for the same
      # reason: it makes the group set a function of every declared option's type.
      freeformGroup = {
        anchorDefs = map (d: anchors d.modIndex) freeform.defs;
        name = "freeform";
        loc = prefix;
        inherit (freeform) type;
        root = null;
        # Every freeform-plane position folds by the CALLED form.
        hostMode = {
          carried = false;
          inherit strict;
        };
        definitions = map (d: { inherit (d) file value; }) freeform.defs;
      };
      # A terminal exposes its canonical name and positions by key.
      groups = map optionGroup (realizedLeaves tree) ++ optional freeform.declared freeformGroup;
      ordinals = listToAttrs (
        prelude.imap0 (i: g: {
          inherit (g) name;
          value = i;
        }) groups
      );
      node =
        g@{ name, ... }:
        {
          inherit name;
          positions = positionsOf ordinals.${name} g;
        };
      treeNode =
        r:
        mapAttrs (
          k: x:
          if x ? group then
            {
              g = null;
              u = treeNode x.m;
            }
          else
            {
              g = node (optionGroup {
                path = (if r.parent == null then [ k ] else builtins.head r.parent ++ [ k ]);
                opt = r.opts.${k};
                defs = r.defsByKey.${k} or [ ];
                inherit (x) m;
              });
              u = noEdges;
            }
        ) r.declaredPairs;
      trie = {
        u = treeNode tree;
        g = if freeform.declared then node freeformGroup else null;
      };
      # Keys are JSON lists. The temporary _incomplete entry cannot collide with one.
      # The paired cursor reads closed positions directly and addresses through members.
      positionsOf =
        j:
        g@{
          loc,
          type,
          definitions,
          ...
        }:
        let
          entries = listToAttrs (
            map
              (
                r@{
                  key,
                  loc ? null,
                  member ? null,
                  defs ? null,
                  ...
                }:
                if r ? open then
                  {
                    name = "_incomplete";
                    value = r.open;
                  }
                else if emptyRun >= interface.importedTypeWalkFuel && defs == [ ] then
                  throw (emptyRunRefusal "nested tree" loc)
                else
                  # The position record, and what the child's own evaluation reads besides (the v10
                  # amendment): the `member` it evaluates under (the walk's `split` chain, lazy), the
                  # definitions its seed addresses, in seed order, which it evaluates (arm (B), owner
                  # ruling 2026-09-28), and `emptyRun` (item 4, OQ15 (c)).
                  {
                    name = builtins.toJSON key;
                    value = {
                      inherit
                        key
                        loc
                        member
                        defs
                        ;
                      group = g;
                      address = map (d: {
                        attr = "definitions";
                        def = j;
                        inherit (d) at;
                      }) defs;
                      mode = if r ? container then "container" else positionMode g.hostMode r.type key;
                      emptyRun = if defs == [ ] then emptyRun + 1 else 0;
                    };
                  }
              )
              (
                keyWalk null loc
                  (
                    if
                      type ? carries
                      && !(
                        # presence first, so a gen root that crossed nothing pays no call
                        type ? substructure.mount
                        ||
                          (
                            type ? carries.element.substructure.mount
                            || type ? carries.element.carries.element.substructure.mount
                            || type ? carries.element.carries.element.carries.element
                            || type ? carries.element && !(type ? carries.element.substructure)
                            || type ? carries.element.carries.element && !(type ? carries.element.carries.element.substructure)
                          )
                          && interface.reachesModuleSet type
                      )
                    then
                      type
                    else
                      (
                        if args.stock or false then
                          (
                            if stockDoor != null then
                              interface.homedRootAt stockDoor
                            else
                              interface.homedRootAt {
                                __toString = _: "evalModuleTree";
                                stock = true;
                              }
                          )
                        else
                          homedRootEval
                      )
                        loc
                        g
                        type
                  )
                  [ ]
                  loc
                  (
                    builtins.genList (
                      i:
                      builtins.elemAt definitions i
                      // {
                        at = [
                          i
                          "value"
                        ];
                      }
                    ) (length definitions)
                  )
              )
          );
        in
        if entries ? _incomplete then
          let
            members = builtins.removeAttrs entries [ "_incomplete" ];
          in
          members
          // {
            group = g;
          }
          // candidates {
            inherit members;
            incomplete = entries._incomplete;
          }
        else
          entries;
      # Never probe a sibling to choose a representation. Only a sole direct
      # leaf without a freeform group has exactly one possible ordinal.
      # The native root holds the keys its config will enumerate. List equality
      # checks lengths before reading the head, including on an empty root.
      singleton = positionsOf 0 (head groups);
      positions =
        if
          !(args.stock or false)
          && tree.value == [ (head tree.value) ]
          && !freeform.declared
          && !(head (builtins.attrValues tree.declaredPairs) ? group)
        then
          {
            ${(head groups).name} = singleton;
          }
        else
          [
            (import ./safe-route.nix)
            trie
          ];
    in
    {
      inherit trie positions emptySelf;
      product =
        if isAttrs positions then
          {
            ${(head groups).name} =
              if singleton ? members then
                candidates {
                  inherit (singleton) incomplete;
                  members = mapAttrs (_: q: q.address) singleton.members;
                }
              else
                mapAttrs (_: q: q.address) singleton;
          }
        else
          [
            "indexed-groups/1"
            "positions"
            (_: q: q.address)
          ];
      inherit groups;
      # THE EVALUATION'S OWN TYPE'S EMPTY VALUE: one empty-seed position,
      # the `type` NTA's only child, whose member is the tree's own type, so its child is the tree
      # over no definitions under `nests.empty`'s arguments. The NTA is on demand: never enumerated,
      # and with no fuel, since laziness bounds the regress as nixpkgs' `base` does. Its run starts at
      # `0`, as a root's: the regress it starts is the type's, not an option's (`emptyRunRefusal`).
      typePosition = {
        key = [ ];
        loc = prefix;
        member = selfType;
        defs = [ ];
        address = [ ];
        mode = "called";
        emptyRun = 0;
        # Unlocated: its modules are this tree's published set, which carries its own location
        # (`typeOver`), as nixpkgs' `moduleType.emptyValue` evaluates over `moduleType`'s modules.
        group = {
          root = null;
        };
      };
    };

  # Leaf combine — one winner passes through; multiple equal-priority winners must be equal
  # (mergeEqualOption), else a conflict. Byte-mode does not deep-merge unknown leaves.
  mergeLeaf =
    loc: winners:
    if length winners == 1 then
      (head winners).value
    else
      let
        vals = map (w: w.value) winners;
        first = head vals;
      in
      # `==` ignores string context, so an equal-string collapse keeps the UNION of the definitions'
      # contexts, as concatenation does (ADR-0034's quotient rule); `interface.nix` `leafFold`, and
      # `unionAgreeing` at an agreeing shared key, state the same arm. One concatenation per collapse, and the head is copied only when the union adds
      # to its context, so the cost does not grow with the string's length.
      if all (v: v == first) vals then
        (
          if builtins.isString first && builtins.any builtins.hasContext vals then
            let
              union = builtins.concatStringsSep "" (map (builtins.substring 0 0) vals);
            in
            if builtins.getContext union == builtins.getContext first then first else first + union
          else
            first
        )
      else
        throw (showConflict loc winners);

  # ── mergeDefaultOption — the nixpkgs SHAPE-DIRECTED default-merge law ─────────────────────────
  # The nixpkgs `lib.mergeDefaultOption` analogue: the combination law nixpkgs applies at a position
  # where no PER-KEY type was authored. It combines by the definitions' RUNTIME SHAPE rather than by
  # requiring them to agree.
  #
  # ★★★ IT SITS BESIDE `mergeLeaf`, NOT IN PLACE OF IT. `mergeLeaf`
  # above remains this engine's no-`.merge` default and keeps its agree-or-refuse posture, and no
  # typed option's merge semantics move. Two routes inside this library reach it, both through
  # `mergeDescriptorDefault` below: `mkOptionType`'s default for a descriptor stating no fold, which
  # is nixpkgs' constructor default rather than a leaf default, and an untyped option defined more
  # than once at the four combining shapes (`mergeUntyped`, below), which is also
  # `types.unspecified`'s fold.
  # The full statement of what it means and does not claim is at the public export
  # (lib/default.nix), which is where a caller meets it.
  #
  # THE ARMS, in nixpkgs' own order (`lib/options.nix` `mergeDefaultOption`), because for a
  # HOMOGENEOUS definition list the shape predicates are mutually exclusive and the order is
  # observable only at the singleton fast path and the terminal refusal:
  #   one definition ......................... that definition's value
  #   all functions .......................... applied POINTWISE, results merged by this same law;
  #                                            "function" is nixpkgs' `lib.isFunction` (gen-prelude's
  #                                            reader): a lambda, or an attrset whose `__functor`
  #                                            yields one, such as a `setFunctionArgs` wrapper
  #   all lists .............................. concatenated
  #   all attrsets ........................... `//`-folded (SHALLOW, last definition wins per key)
  #   all bools .............................. OR-folded — differing bools do NOT refuse
  #   all strings ............................ concatenated — differing strings do NOT refuse
  #   all ints AND all equal ................. that value
  #   anything else .......................... a named refusal
  # ⇒ ONLY differing ints and type-heterogeneous definition lists reach the refusal.
  #
  # ★★ ONE MEASURED DIVERGENCE FROM nixpkgs, DECLARED RATHER THAN INHERITED — the MULTI-FUNCTION
  # arm, and it is the only arm that diverges. nixpkgs writes it
  # `x: mergeDefaultOption loc (map (f: f x) list)`, passing RAW VALUES into a parameter whose first
  # act is `getValues` (`map (x: x.value)`). That mismatch has two faces, both measured at the
  # pinned rev:
  #   · functions returning anything but an attrset carrying a `value` attribute make nixpkgs die on
  #     `expected a set but found a list` — and die UNCATCHABLY, with a live control in the same run
  #     showing an ordinary refusal on the same instrument IS catchable;
  #   · functions that DO return `{ value = …; }` have that field silently unwrapped by the stray
  #     `getValues`, so nixpkgs merges the payloads where this law merges the records.
  # Reproducing either would be bug-compatibility rather than parity, and the first would put an
  # uncatchable abort inside a law whose whole contract is a value or a named refusal (ADR-0025 §1).
  # So the recursion re-enters with each DEFINITION's value applied, which is what the arm plainly
  # means: `[ (x: [x]) (x: [x+1]) ]` applied to `1` gives `[ 1 2 ]` — pointwise then merged,
  # observably NOT composition, which would give `[ [ 2 ] ]`. It recurses over definitions rather
  # than values so the files survive it: the terminal refusal is `showConflict`, the ONE conflict
  # text, naming every definition's file (ADR-0025 item 1). Every OTHER arm is byte-equal to
  # nixpkgs' on the same input, and the parity suite asserts that against the live nixpkgs rather
  # than a transcription.
  mergeDefaultOption =
    loc: defs:
    let
      list = map (d: d.value) defs;
    in
    if length list == 1 then
      head list
    else if all prelude.isFunction list then
      (x: mergeDefaultOption loc (map (d: d // { value = d.value x; }) defs))
    else if all isList list then
      concatLists list
    else if all isAttrs list then
      foldl' (a: b: a // b) { } list
    else if all builtins.isBool list then
      foldl' (a: b: a || b) false list
    else if all builtins.isString list then
      concatStringsSep "" list
    else if all builtins.isInt list && all (x: x == head list) list then
      head list
    else
      throw (showConflict loc defs);

  # Whether the values several definers state for one key DIFFER, decided on each definer's OWN
  # value slot: `==` over a subject that contains the value (`[ v ]`), which is ADR-0034's COMPARED
  # limb. `==`'s identity short-circuit compares value SLOTS on upstream Nix and Determinate and
  # heap objects on Lix; a singleton list keeps its element's slot, so the three agree wherever
  # the definers hold one value in one slot, and a shared value is decided at its WHNF without
  # walking it. One definer never differs, and its value is not forced: the length guard lives
  # here and not at a caller, because every key of a union reaches this binding at the `withArgs`
  # relation (lib/types.nix `mkSubmodule`), and without the guard `[ v ] == head cells` forces a
  # single definer's value on Nix and Determinate and not on Lix. Its two callers are
  # `unionAgreeing` below and that relation; the core export says why they share it.
  slotsDiffer =
    vs:
    let
      cells = map (v: [ v ]) vs;
    in
    length vs > 1 && !all (c: c == head cells) cells;

  # The union of several attrset definitions, nixpkgs' `//` fold over them, with each shared key's
  # agreement (`slotsDiffer`) decided INSIDE that key's own value. The key set is the union's; reading
  # one key never forces another key's `==`, so a key that reads a sibling of the same option serves
  # as nixpkgs serves it, and a disagreement is refused where its key is read. `refusal k vs` is the
  # caller's text for key `k`, whose definers' values are `vs`. The price of the placement: with every
  # value forced, about one thunk and two calls per key over a fold that decides every shared key
  # before returning the set; a read of the key set or of one sibling pays no other key's `==`.
  # An agreeing shared key is an `==` collapse, so a string there keeps the UNION of its definers'
  # contexts (ADR-0034's quotient rule), spelled as `mergeLeaf` spells it: the text and the decision
  # are `==`'s, and `v` is copied only when the union adds to its context. `isString v` alone guards
  # it: agreeing slots all `==` `v`, and a string `==` only a string. A non-string keeps `v`'s context.
  # The map runs over the slots, so a key's slot list is the callback's own argument and `v` is
  # selected from `merged` at the key: one selection per key, the one the fold before the union made
  # for the slot list, so a context-free key costs what it did there (`ci/bench/leaf-context-cost.sh`,
  # per key). `__hasContext` is the primop by its base-environment name, a read that allocates nothing.
  unionAgreeing =
    refusal: defs:
    let
      merged = foldl' (res: d: res // d.value) { } defs;
      slots = builtins.zipAttrsWith (_: vs: vs) (map (d: d.value) defs);
    in
    builtins.mapAttrs (
      k: s:
      if slotsDiffer s then
        throw (refusal k s)
      else if builtins.isString merged.${k} && builtins.any __hasContext s && length s > 1 then
        let
          v = merged.${k};
          union = builtins.concatStringsSep "" (map (builtins.substring 0 0) s);
        in
        if builtins.getContext union == builtins.getContext v then v else v + union
      else
        merged.${k}
    ) slots;

  # The CONSTRUCTOR'S default: the fold a `mkOptionType` descriptor stating no fold receives, as
  # nixpkgs' `mkOptionType` takes `merge ? mergeDefaultOption` (lib/interface.nix `importDescriptor`
  # applies it). It is the law above with a named refusal kept at the two arms where nixpkgs'
  # own answer is SILENT or absent — the parity criterion, owner-ruled 2026-09-25: "Take nixpkgs'
  # value where gen-merge today refuses or silently diverges, EXCEPT WHERE NIXPKGS' OWN VALUE IS
  # SILENT (keep a named refusal there)".
  #   · attrsets sharing a key with DIFFERING values: `//` keeps the last and drops the rest without
  #     a word. Disjoint keys, and shared keys carrying equal values, lose nothing and fold as above.
  #   · functions: nixpkgs aborts uncatchably, or silently unwraps a `{ value = …; }` result.
  #     Functors are functions here as in the law above; the conflict text renders one as `<a set>`.
  # The price, stated with the ruling: a nixpkgs module relying on silent last-wins attrset merging
  # under a check-only type is refused here. The exported law keeps both arms, because its ruled
  # caller (gen-aspects' freeform arm) is not this one. A disagreement is refused at the key's own
  # path (`unionAgreeing`), so a key whose definitions read a sibling of the same option serves as
  # nixpkgs does; deciding every key before returning the set would recurse uncatchably there.
  mergeDescriptorDefault =
    loc: defs:
    let
      list = map (d: d.value) defs;
    in
    if length list > 1 && all prelude.isFunction list then
      throw (showConflict loc defs)
    # Attrsets fold by `unionAgreeing`, so a disagreement is refused at its key, by the one conflict
    # text at that key's path, naming the files that set it.
    else if length list > 1 && all isAttrs list then
      unionAgreeing (
        k: _:
        showConflict (loc ++ [ k ]) (
          map (d: d // { value = d.value.${k}; }) (filter (d: d.value ? ${k}) defs)
        )
      ) defs
    else
      mergeDefaultOption loc defs;

  # The UNTYPED option's fold. nixpkgs gives an option that states no type `types.unspecified`
  # (`fixupOptionType`), a `mkOptionType` stating `name` alone, so it folds by the constructor
  # default, which here is `mergeDescriptorDefault` above. It is taken at the four shapes nixpkgs
  # serves by combining: lists concatenate, strings concatenate, bools OR, attrsets union (an equal
  # shared key serves, a differing one is refused by name). Every other shape keeps the leaf fold:
  # null, floats, paths, ints and mixed shapes serve an agreement and refuse a disagreement, which
  # accepts more than nixpkgs' law does (ADR-0039's stated refuse half), and functions are compared,
  # never applied, since nixpkgs' function arm aborts or silently unwraps. Its one caller
  # (`mergeOptionWith`) hands it two or more definitions.
  mergeUntyped =
    loc: defs:
    let
      list = map (d: d.value) defs;
    in
    if
      all isList list
      || all builtins.isString list
      || all builtins.isBool list
      || all isAttrs list && !all prelude.isFunction list
    then
      mergeDescriptorDefault loc defs
    else
      mergeLeaf loc defs;

  # mergeOneOption — the nixpkgs `lib.mergeOneOption` helper: exactly one definition permitted
  # (else throw). Exported for consumers whose custom `(loc, defs)` merges want unique-def semantics
  # (e.g. gen-schema's ref types).
  mergeOneOption =
    loc: defs:
    if defs == [ ] then
      throw "gen-merge: the option `${showOption loc}' is used but not defined"
    else if length defs != 1 then
      throw "gen-merge: the option `${showOption loc}' is defined multiple times, but may only be defined once"
    else
      (head defs).value;

  # The declared default seeds the fold: nixpkgs' `evalOptionValue` puts it FIRST among
  # the definitions (`defs' = [ default ] ++ defs`), and every order-sensitive merge downstream reads
  # that order, a nested tree's module reversal included. The default joins the definition
  # list first in `mergeOptionWith`'s fold, `optionGroup`'s `definitions` and `declAtsOfGroup`'s addresses, so
  # the addresses stay aligned with the definitions they name.
  # The declared default's definition as a reader sees it: named by the file that declared the option,
  # nixpkgs' `head opt.declarations` (`evalOptionValue`), the same file the served record's
  # `definitionsWithLocations` names (`serveOptions`). Inside the fold it is the `<default>` sentinel,
  # which provenance's `defaulted` reads; it is renamed where definitions leave the fold for a reader
  # that shows them. An evaluation states its `sitesAt` in `mode`; the public `mergeOption` has no
  # declaring module, and keeps the sentinel. The engine's own `_module.*` keys are declared by no
  # module's site, and name `moduleOwn.file`, as nixpkgs names its `internalModule`.
  withDeclaredDefault =
    opt: defs:
    if opt ? default then
      [
        {
          file = "<default>";
          value = mkOptionDefault opt.default;
        }
      ]
      ++ defs
    else
      defs;

  # An option merge = mergeDefs + default (as the seed def, `withDeclaredDefault`) + readOnly + apply.
  # `mergeOption` is the public value-only form; `mergeOptionWith coreShortCircuit` is the RICH realizer
  # form (`{ value; prov }`), threading the opt-in kernel into its local fold. The
  # `<default>` def (`file = "<default>"`, priority 1500) is what the fold reads back for the record's
  # `defaulted` flag. NOTE: a present `default =` adds a second def, which demotes a lone core def to
  # fall-through — still byte-identical (the plain `values` beats the mkOptionDefault), only without
  # the spine skip.
  #
  # COMMON CASE (no `apply`, no `readOnly` — the bulk of the surface): the rich record is returned
  # STRAIGHT THROUGH — the realizer's value tree reads `.value`, the provenance tree reads `.prov`, and
  # NO extra attrset is allocated per option (the always-on channel's per-leaf cost stays ~1 record,
  # not a re-wrap). Only `apply`/`readOnly` options take the wrapping branch (they transform the value
  # and/or gate on def count, so they re-wrap; `.prov` rides through unchanged, still lazy behind the
  # same `_ro` gate the value forces).
  mergeOption =
    loc: optDecl: rawDefs:
    (mergeOptionWith {
      coreShortCircuit = false;
      carried = true;
      strict = false;
    } null loc optDecl rawDefs).value;
  # `mode` = `{ coreShortCircuit; carried; strict; }`, one record rather than three arguments: an
  # argument added here is an environment allocated on every declared leaf, and the record is built
  # once per evaluation. `carried` says whether this evaluation's undeclared report is read by anyone;
  # `strict` is this evaluation's effective strictness, which the reporting fold hands down to the
  # nested tree whose report it carries.
  mergeOptionWith =
    mode: parent: key: optDecl: inputDefs:
    let
      # Only the public value-only call supplies an absolute location as its key.
      # Pass the defaulted definitions directly to the fold. The read-only
      # guard counts the raw definitions plus one for a declared default.
      loc =
        if !(mode ? reader) then
          key
        else
          mode.prefix ++ (if parent == null then [ ] else builtins.head parent) ++ [ key ];
      merged =
        # An empty-able type is NOT an error when undefined — fall through to the fold, whose
        # `winners == [ ]` arm is the single place `emptyValue` is consulted (nixpkgs answers both
        # arrivals at one site too). Only a type with no `emptyValue.value` short-circuits to the throw.
        #
        # The throw is the VALUE's, not the record's. Provenance answers who defined the option, and
        # for a leaf nobody defined that answer is a record: the one an empty-able type with no
        # definitions already publishes, and nixpkgs' `definitionsWithLocations = [ ]`. A record that
        # threw instead would leave a reader (`bandedLeaves`) only `tryEval` to learn "undefined",
        # and `tryEval` cannot tell this refusal from a module's own error raised while these same
        # definitions are collected, so a DEFINED leaf would read as undefined.
        if inputDefs == [ ] && !(optDecl ? default) && !(hasEmptyValue (optDecl.type or null)) then
          let
            undefined = throw "gen-merge: the option `${showOption loc}' is used but not defined";
          in
          {
            value = undefined;
            undeclared = undefined;
            typeDefs = [ ];
            prov = {
              defs = [ ];
              winners = [ ];
              priority = null;
              defaulted = false;
            };
          }
        else
          # An ABSENT `type` is the untyped option; a `type` STATED as `null` is a value in type
          # position, refused where the fold forces it, like any other non-type.
          #
          # Every other type is folded as HOMED where it is bound to its position:
          # a recognised foreign container that may nest is folded as gen's own,
          # and an unrecognised one declaring a gen nesting element threads through its own rebuild
          # or is refused by name before any fold is taken (`interface.threadedForeign`). A gen leaf
          # checker (`verify`, and no threaded sibling) and a gen container (`carries`) are their own
          # home and are answered here, inside the argument's one thunk, so a gen option pays a
          # presence test and not a call. A type that may nest is folded
          # THREADED: its nested trees are children of this evaluation,
          # read at the group this option's path names, relative to the tree's prefix.
          #
          # `verify` alone does not make a leaf: a gen nesting record copied with one (`S // { verify }`,
          # or a record a door completed stating it) still folds by its threaded sibling, so it takes the
          # threaded arm, where `threadedAs` binds that sibling and keeps the `verify` the rich fold applies
          # to the merged value. For a record with no sibling the threaded arm would
          # return it unchanged, so the short cut answers exactly what that arm would.
          let
            type =
              if optDecl ? type && optDecl.type == null then
                throw (declaredTypeRefusal loc null)
              # a stock record stating a `verify` keeps its fold, what is below it judged (`interface.rebuildClosed.guard.stated`)
              else if (optDecl.type or null) ? verify && !(optDecl.type ? mergeDefs.threaded) then
                if
                  (optDecl.type ? typeMergeRel || optDecl.type ? __typeSelf) && !(optDecl.type ? mergeDefs.unchecked)
                  || !(interface.owesThroughForeign optDecl.type)
                then
                  optDecl.type
                else
                  interface.rebuildClosed.guard.stated optDecl.type
              # a crossed module set, or a container carrying one, is mounted (`interface.crossedRoot`)
              else if
                (optDecl.type or null) ? carries
                && !(
                  # presence first, so a gen root that crossed nothing pays no call
                  optDecl.type ? substructure.mount
                  ||
                    (
                      optDecl.type ? carries.element.substructure.mount
                      || optDecl.type ? carries.element.carries.element.substructure.mount
                      || optDecl.type ? carries.element.carries.element.carries.element
                      || optDecl.type ? carries.element && !(optDecl.type ? carries.element.substructure)
                      ||
                        optDecl.type ? carries.element.carries.element
                        && !(optDecl.type ? carries.element.carries.element.substructure)
                    )
                    && interface.reachesModuleSet optDecl.type
                )
              then
                # a container whose element chain ends at a leaf cannot nest, which its record says by presence
                if optDecl.type ? carries.element && interface.chainEndsAtLeaf optDecl.type then
                  optDecl.type
                else
                  threadedIn mode parent key optDecl.type
              else if optDecl ? type && interface.homedLeaf optDecl.type then
                optDecl.type
              else
                threadedIn mode parent key (
                  # a declaration that shadowed another states so (`redeclareDecl`), and the mount reads it; branched
                  # here, so an option that shadowed nothing passes `mode` itself and allocates no argument
                  if optDecl ? overridden then
                    (
                      if mode.stock or false then
                        (
                          if stockDoor != null then
                            interface.homedRootAt stockDoor
                          else
                            interface.homedRootAt {
                              __toString = _: "evalModuleTree";
                              stock = true;
                            }
                        )
                      else
                        homedRootEval
                    )
                      loc
                      (mode // { inherit (optDecl) overridden; })
                      (optDecl.type or null)
                  else
                    (
                      if mode.stock or false then
                        (
                          if stockDoor != null then
                            interface.homedRootAt stockDoor
                          else
                            interface.homedRootAt {
                              __toString = _: "evalModuleTree";
                              stock = true;
                            }
                        )
                      else
                        homedRootEval
                    )
                      loc
                      mode
                      (optDecl.type or null)
                );
            # Keep this expansion identical to withDeclaredDefault so the addresses stay aligned.
            rawDefs =
              if optDecl ? default then
                [
                  {
                    file = "<default>";
                    value = mkOptionDefault optDecl.default;
                  }
                ]
                ++ inputDefs
              else
                inputDefs;
            # The local rich fold returns `{ value; prov }`, the
            # value plus the merge's PROVENANCE record (A2 spec §1). Used by the realizer path (`mergeOptionWith`)
            # for DECLARED options only. `value` is computed by the SAME discharge/priority/verify spine as
            # `mergeDefsWith` (kept parallel — see the note above); `prov` SHARES this call's `discharged` +
            # `filterOverridesRich` let-bindings (ONE discharge, ONE priority pass per loc). `prov` is a separate
            # lazy attr: an unforced option pays ~one record thunk (never forced).
            # FORCING CONTRACT: reading ANY field of the record (`defs`/`winners`/`priority`/`defaulted`) forces
            # this loc's contributing defs to WHNF — the record reads `discharged`, and `dischargeProperties`
            # branches on `isAttrs`, so a bare-`throw` def fires even on a plain `.defs` read (the SAME discharge
            # the value path runs to resolve priorities). What it does NOT force is the merged VALUE: the
            # structural `.merge` / leaf `verify` / `apply` live on the value path (`checked`), never reached by a
            # prov read. So provenance forces WHO-defined-what to WHNF, never the resolved value. (Weaker than
            # nixpkgs `definitionsWithLocations`, which forces nothing — byte-mode discharges eagerly for priority.)
            # `winners` alone reads further: the order pass (`sorted`) tests each winning VALUE for the order
            # marker, so it forces the values to WHNF, and a `default = throw …` fires on a `.winners` read
            # where `defs`/`priority`/`defaulted` leave it unforced.
            #   • defs      — every contributing def post property-discharge, pre priority pass (a property tag
            #                 keeps its originating file; a false-`mkIf` sub-def has already dropped in discharge).
            #                 Per-def `priority` = its `mkOverride` wrapper's number, else the default override 100.
            #   • winners   — the defs the priority pass kept (the merge's actual inputs).
            #   • priority  — the effective (min) priority the filter selected (`highestPrio`).
            #   • defaulted — the synthetic option `default` (`file = "<default>"`, joined as in `withDeclaredDefault`)
            #                 is the SOLE surviving winner ⇒ nobody else set the option (the `<default>` def won).
            # coreShortCircuit skip: the record is SYNTHESIZED from the marker (core def as sole def + winner at
            # the bare priority, defaulted=false) so the skip stays a skip — the discharge/fold spine never runs.
            # The core def is `head rawDefs` read in place (a primop, no environment): a binding would be a thunk on every
            # declared leaf, and only the coreShortCircuit arms read it. The normalised defs are spelled per branch, so the
            # ordinary fold hands `rawDefs` itself to the discharge, not an argument thunk.
            soleCore = mode.coreShortCircuit && length rawDefs == 1 && isCoreValue (head rawDefs).value;
            discharged =
              if mode.coreShortCircuit then
                concatMap (d: dischargeIn d.file d.value) (
                  map (d: if isCoreValue d.value then d // { value = d.value.values; } else d) rawDefs
                )
              else
                # Bind file and value once for both the discharge and bare priority paths.
                concatMap (
                  d@{
                    file ? d.file,
                    value,
                    ...
                  }:
                  if value ? _type then
                    dischargeIn file value
                  else
                    [
                      {
                        inherit file value;
                        priority = defaultPriority;
                      }
                    ]
                ) rawDefs;
            # Value path uses the plain (allocation-free) filterOverrides — SHARED by the prov record's
            # `winners`. The prov record's `priority` reads `filterOverridesRich`'s `highestPrio` LAZILY (only
            # when `.priority` is forced), so an unforced provenance channel never pays for the rich wrapper.
            winners = filterOverrides discharged;
            # The order pass, same gate and same position as the value path's — the twin stays parallel.
            # `prov.priority` below deliberately keeps reading `discharged`/`filterOverridesRich`, i.e. the
            # OVERRIDE axis upstream of this sort: the record's `priority` field means the override number
            # the filter selected, and the order axis must not be allowed to answer that question.
            sorted =
              if
                any (w: (w.value._type or null) == "order" && (w.value ? content || w.value ? priority)) winners
              then
                sortProperties winners
              else
                winners;
            typeDefs = map (
              w:
              if w ? orderStated then
                {
                  # one thunk, as `inherit (w) file` was: the sentinel test is inside it
                  file =
                    if w.file == "<default>" then
                      (
                        let
                          own =
                            length loc > length mode.prefix + 1
                            && prelude.elemAt loc (length mode.prefix) == "_module"
                            && moduleOwnDecls ? ${prelude.elemAt loc (length mode.prefix + 1)};
                          ss = if !own && mode ? sitesAt then mode.sitesAt loc else [ ];
                        in
                        if own then
                          moduleOwn.file
                        else if ss == [ ] then
                          "<default>"
                        else
                          (prelude.last ss).file
                      )
                    else
                      w.file;
                  inherit (w) value;
                  priority = w.orderPriority;
                }
              else
                {
                  # one thunk, as `inherit (w) file` was: the sentinel test is inside it
                  file =
                    if w.file == "<default>" then
                      (
                        let
                          own =
                            length loc > length mode.prefix + 1
                            && prelude.elemAt loc (length mode.prefix) == "_module"
                            && moduleOwnDecls ? ${prelude.elemAt loc (length mode.prefix + 1)};
                          ss = if !own && mode ? sitesAt then mode.sitesAt loc else [ ];
                        in
                        if own then
                          moduleOwn.file
                        else if ss == [ ] then
                          "<default>"
                        else
                          (prelude.last ss).file
                      )
                    else
                      w.file;
                  inherit (w) value;
                }
            ) sorted;
            # The fold dispatch, exactly as the value path reads it above — the twin stays parallel —
            # except where a report is carried and the type's fold states one (a nesting seam's
            # `mergeDefs.reported`): there ONE application yields `{ value; undeclared; }`, read apart
            # below. The condition is restated inline rather than bound: a binding here is a thunk on
            # every declared leaf.
            fold =
              if mode.carried && type != null && type ? mergeDefs.reported then
                type.mergeDefs.reported mode.strict
              else if type ? typeMergeRel && type ? _checkWitness && type ? merge && !(type ? mergeDefs) then
                interface.declaredFold type
              else
                ownFold type;
            # A reporting seam's EMPTY value is its lax fold over no definitions, run where its reference
            # runs it (nixpkgs' `base.config`, prefix `[ ]`, as `whenEmpty` does), with the report of that
            # same fold read at this option's location. Its `whenEmpty` is the strict call, for the sites
            # that carry no report.
            result =
              if winners == [ ] && mode.carried && type != null && type ? mergeDefs.reported then
                (
                  let
                    r = type.mergeDefs.reported mode.strict [ ] [ ];
                  in
                  {
                    inherit (r) value;
                    undeclared = map (u: u // { path = loc ++ u.path; }) r.undeclared;
                  }
                )
              else if winners == [ ] then
                emptyValueOr type "gen-merge: option `${showOption loc}' has no definitions after priority resolution"
              else if fold != null then
                fold loc typeDefs
              # The untyped option with several definitions (`mergeUntyped`, below). One definition is
              # its own value under both folds, so the single-definition case stays on the leaf fold's
              # fast path and pays one length test.
              else if type == null && length sorted > 1 then
                mergeUntyped loc (
                  map (
                    d:
                    if d.file == "<default>" then
                      d
                      // {
                        file = (
                          let
                            own =
                              length loc > length mode.prefix + 1
                              && prelude.elemAt loc (length mode.prefix) == "_module"
                              && moduleOwnDecls ? ${prelude.elemAt loc (length mode.prefix + 1)};
                            ss = if !own && mode ? sitesAt then mode.sitesAt loc else [ ];
                          in
                          if own then
                            moduleOwn.file
                          else if ss == [ ] then
                            "<default>"
                          else
                            (prelude.last ss).file
                        );
                      }
                    else
                      d
                  ) sorted
                )
              # A declared type that brought no fold and no `verify` is where a value that is not a type
              # lands, and the leaf fold would return the definition unchecked. It is judged HERE, on this
              # arm alone: the gen-typed path has already answered, and pays nothing for the question.
              # One winner is its own value (`mergeLeaf`'s first arm, answered here so the sole winner pays no
              # call); several reach the leaf fold's agreement test, whose conflict names them.
              else if type == null || type ? verify || interface.typeDefect type == null then
                if length sorted == 1 then
                  (head sorted).value
                else
                  mergeLeaf loc (
                    map (
                      d:
                      if d.file == "<default>" then
                        d
                        // {
                          file = (
                            let
                              own =
                                length loc > length mode.prefix + 1
                                && prelude.elemAt loc (length mode.prefix) == "_module"
                                && moduleOwnDecls ? ${prelude.elemAt loc (length mode.prefix + 1)};
                              ss = if !own && mode ? sitesAt then mode.sitesAt loc else [ ];
                            in
                            if own then
                              moduleOwn.file
                            else if ss == [ ] then
                              "<default>"
                            else
                              (prelude.last ss).file
                          );
                        }
                      else
                        d
                    ) sorted
                  )
              else
                throw (declaredTypeRefusal loc type);
            prov =
              if soleCore then
                {
                  defs = [
                    {
                      file = (head rawDefs).file;
                      priority = defaultPriority;
                    }
                  ];
                  winners = [ { file = (head rawDefs).file; } ];
                  priority = defaultPriority;
                  defaulted = false;
                }
              else
                {
                  defs = map (
                    d:
                    if d ? __lift then
                      {
                        inherit (d) file;
                        priority = null;
                      }
                    else
                      { inherit (d) file priority; }
                  ) discharged;
                  # `sorted`, not `winners`: this field means THE MERGE'S ACTUAL INPUTS, and after the
                  # order pass those are the sorted ones. Identical list on every marker-free loc.
                  winners = map (w: { inherit (w) file; }) sorted;
                  priority = (filterOverridesRich discharged).highestPrio;
                  # The `<default>` sentinel is engine-synthesized (never a real `_file`), so it is a safe
                  # marker for "the option default supplied the value".
                  defaulted = winners != [ ] && all (w: w.file == "<default>") winners;
                };
            # The undeclared-report channel (ADR-0025 item 1) — `[ ]` for every ordinary type, the same
            # default posture `coreShortCircuit ? false`/`warmFrom ? null` already take on this file: a
            # type only produces one by carrying `mergeDefs.reported` (today, only `moduleTree`'s nesting
            # seam), only where this evaluation's report is carried, and `soleCore` skips it exactly as it
            # skips the discharge/fold spine itself. It is the SAME application `result` made over
            # `typeDefs`, so the report and the value agree about which defs won.
            undeclared =
              if soleCore || !(mode.carried && type != null && type ? mergeDefs.reported) then
                [ ]
              else
                result.undeclared;
          in
          {
            value =
              if soleCore then
                (head rawDefs).value.values
              else if mode.carried && type != null && type ? mergeDefs.reported then
                # `verify` applied here, inline, as the last arm below applies it on every other path
                (
                  if type ? verify && type.verify result.value != null then
                    throw "gen-merge: a definition for option `${showOption loc}' is not of the expected type: ${type.verify result.value}"
                  else
                    result.value
                )
              # the checked value, read only here, so it is spelled in place rather than bound: a binding is a thunk on
              # every declared leaf
              else if
                type ? typeMergeRel
                && type ? _checkWitness
                && type ? merge
                && !(type ? mergeDefs)
                && winners != [ ]
                && fold == false
              then
                interface.statedLeafFold type loc typeDefs
              else if type != null && type ? verify then
                (
                  let
                    e = type.verify result;
                  in
                  if e == null then
                    result
                  else
                    throw "gen-merge: a definition for option `${showOption loc}' is not of the expected type: ${e.message or e}"
                )
              # A record's `admits` is read here where the fold `ownFold` ran carries no witness of a guard of it: not a
              # fold completed under this record's witness (`mergeDefs.completed`) whose completion holds
              # this record's own `admits` and fold (an import's checked fold is one exactly when the door that completes
              # the import has named it, `readsMintedNode`), and not a check
              # a wrapper rewrote (`importedFold` checks that one per definition). A `//` copy restating
              # `admits`, or rewriting the fold record it took, keeps a witness of a fold that never closed over what it
              # states, so both slots are compared. `attrs`, `deferredModule` and `optionType` guard
              # their folds with `refusingOutside` and carry that witness, the constant itself, so an intact one's
              # `admits` is read once.
              # The two slots are bound as formals and compared with the record's operand on the left, as one
              # `intersectAttrs` per side compared them, so the guard keeps those verdicts and that forcing order.
              else if
                type != null
                && type ? admits
                && !(
                  type ? _checkWitness
                  && (
                    type.check != type._checkWitness
                    || type ? split
                    || type ? choose
                    ||
                      (type.mergeDefs.completed._checkWitness or null) == type._checkWitness
                      &&
                        (
                          { admits, mergeDefs, ... }:
                          ({ completed, ... }: (k: k == builtins.intersectAttrs k completed) { inherit admits mergeDefs; })
                            mergeDefs
                        )
                          type
                  )
                )
                && !(all (d: type.admits d.value) typeDefs)
              then
                refusingOutside (interface.nameOf type) type.admits null loc typeDefs
              else
                result;
            # `typeDefs` is carried so the `nested` walk reads the fold's own discharged definitions
            # instead of re-running the passes. THE STATED PRICE: one attribute slot
            # on every rich record, and no thunk: it binds the fold's existing `typeDefs`.
            inherit prov undeclared typeDefs;
          };
    in
    # `apply` and `readOnly` read in place, here and in the wrapping arm, never bound: a binding is a thunk on every
    # declared leaf
    if !(optDecl ? apply) && !(optDecl.readOnly or false) then
      merged
    else
      let
        # The declared default counts as a setting, as nixpkgs' `evalOptionValue` counts `defs'`: a
        # readOnly declaration with a default has fixed the value, so one definition beside it is a
        # second setting (ADR-0039).
        _ro =
          if (optDecl.readOnly or false) && (length inputDefs + (if optDecl ? default then 1 else 0)) > 1 then
            throw "gen-merge: the option `${showOption loc}' is read-only, but it is defined ${
              toString ((length inputDefs + (if optDecl ? default then 1 else 0)))
            } times${if optDecl ? default then " (its declared default counts as one)" else ""}"
          else
            null;
        applied = if optDecl ? apply then optDecl.apply merged.value else merged.value;
      in
      {
        value = builtins.seq _ro applied;
        prov = builtins.seq _ro merged.prov;
        # Threaded unchanged — an option that is BOTH `moduleTree`-typed and carries `apply`/
        # `readOnly` must not lose its undeclared report at this second re-wrap seam.
        undeclared = builtins.seq _ro merged.undeclared;
        typeDefs = builtins.seq _ro merged.typeDefs;
      };

  # ── STRATUM 1 — THE DECLARATION FOLD. NOT A FIXPOINT ──────────────────────────────────────────
  # ADR-0033, whose operative clause is `NOTHING CONSUMES ITS OWN STRATUM'S IN-FLIGHT OUTPUT`, and
  # whose closing word names the count: `two-level types`. This engine is a two-level type system,
  # so it has exactly two strata:
  #
  #   1 · DECLARATION — `options`: a FOLD over the flattened module list. Reads nothing from 2.
  #   2 · VALUE       — `config` and the seven fields beside it: the injected evaluator's ordinary
  #                     demand-driven path over stratum 1's SETTLED output.
  #
  # Stratum 2 consuming stratum 1's settled output is exactly what the clause licenses; there is no
  # cycle here, so — in the clause's own words — there is no cycle check to run.
  #
  # ★★ WHAT A MODULE FUNCTION IS APPLIED TO HERE, AND WHY IT IS A POISON RATHER THAN `{ }`. A fold
  # over the module list must still APPLY each module, and a module's formals are `config`,
  # `options` and its own `_module.args`. None of the three is available at this stratum: `config`
  # and the module args are stratum 2's output, and `options` is THIS stratum's own in-flight
  # output. Binding any of them to `{ }` would answer SILENTLY AND WRONGLY — a declaration gated on
  # `config.flag` would quietly take the false arm — so each is bound to a thrown, `tryEval`-
  # catchable refusal naming what was demanded. What ADR-0033 forbids becomes inexpressible with a
  # reason attached, instead of `infinite recursion encountered` with none.
  #
  # ★ THE REFUSAL IS TOTAL OVER THE THREE SHAPES AND IT IS ONE MECHANISM, not three checks:
  #   · a module whose option KEY SET is a function of `config` — ADR-0033's own example of a gate
  #     conditionally declaring an option;
  #   · a module whose `imports` TARGETS are read from `config` — stratum 1 consuming stratum 2,
  #     the residue ADR-0033 leaves open and the owner ruled refused (arm A, 2026-09-14). The
  #     composition it made expressible belongs at the composing library's own stratum, which is
  #     where it has since been relocated;
  #   · a module whose option PRESENCE reads `options`, or whose declaration reads one that no
  #     earlier pass resolved — the in-flight clause read literally. A declaration that reads an
  #     earlier-resolved one (nixpkgs' `doRename`, whose alias leaf copies its target's `type`) is
  #     admitted by the guard's staged passes (`stagedDeclarations`).
  # Forcing the declaration side is what raises them, so none is a predicate that can drift from
  # the property it tests.
  #
  # ★ WHAT IS ADMITTED, MEASURED AND NOT ASSUMED: an option's VALUE reading `config`, an option's
  # TYPE ARGUMENT reading `config` (the registry idiom `mkInstanceRegistry config.<kind>`), two
  # such declarations merging, and a module arg read in a `config` section. All four are stratum-2
  # reads and none forces the poison. What refuses is the option's own IDENTITY or PRESENCE moving
  # with `config` — the class ADR-0033 rules inadmissible.
  #
  # ★★★ WHAT THIS FOLD IS NOT, MEASURED IN SITU AND NOT ASSUMED. It is the published
  # DECLARATION-ONLY entry and the engine's GUARD — it is NOT the producer of the full result's
  # `options` field. An option DESCRIPTOR carries stratum-2 values in its own fields (`default`,
  # `apply`), and those are value-plane reads ADR-0033 does not forbid:
  # `mkOption { default = config.n; }` is supported, idiomatic, and pinned by this suite. Producing
  # the result's `options` from this fold would capture the poison in every such thunk and refuse
  # them — measured, 10 cells across `merge`, `moduleArgs`, `oracle` and `differential`, every one
  # of them an option default reading `config` or a config-derived module arg.
  #
  # So the stratification is held BY THE REFUSAL rather than by the binding: the guard forces this
  # fold's declaration SPINE — the key set and the imports expansion, never a descriptor field — so
  # any module whose DECLARATION plane genuinely reads stratum 2 is refused before the real fold
  # runs. On every admitted tree, stratum 1 provably reads nothing from stratum 2, which is the
  # property ADR-0033 asserts; what would otherwise diverge as `infinite recursion encountered`
  # now refuses by name, catchably, at the fold.
  #
  # `declEntries`, `sitesAt` and `options` are published together because every refusal on this
  # plane names the files that declared the option, and a second walk to recover them would be a
  # second answer to `which module declared this` that can drift from the first.
  #
  # `positioned`: a positioned evaluation's `name` is a key of `declArgs` too, refusing as any
  # value-stratum argument does unless a caller supplied it, so a module reading `name` takes
  # `callD`'s elided application. A curried flag, and not a key of the argument set: every nested
  # evaluation's guard builds that set, and a key on it is paid per evaluation.
  #
  # `onRedeclare`: the redeclaration step, curried the same way. `declarationStratum` passes
  # `redeclareDecl`; the guard's `declarationSpine` and `declarationSpinePositioned` pass
  # `spineRedeclare`, which keeps the later operand and merges no type. The three bindings sit beside
  # `namePlaceholder`.
  #
  # `optionsView`: a staged pass's view (`stagedDeclarations`), `null` everywhere else. Its `options`
  # is what the `options` argument binds, the earlier pass's declarations, or `null` at pass 0, where
  # `options` stays refused. Its `args` is absent on a pass's admission fold, and on a view fold it is
  # the earlier view fold's record, whose `moduleArgs` binds a formal outside `declArgs` that it holds;
  # the two are told apart by the key, so neither the earlier fold nor its arguments is forced. A view fold's
  # record publishes the `_module.args` its own modules define, merged as the value stratum merges
  # them, for the next pass; a set that declares `options._module` publishes none, so its arguments
  # stay refused rather than read without the `apply` the value stratum runs. One argument and not a
  # second key or a curried flag: every nested evaluation's guard pays for either.
  #
  # `class`: the evaluation's, as at `evalModuleTreeWith`. It is the `_class` every declaring module
  # reads unless a caller's `specialArgs._class` overrides that argument, and always the class the
  # collection's load check (`removal.walk.checked`) holds modules to. It is curried after `onRedeclare`, as
  # `positioned` is, and never a key of the argument set, because `declArgs` serves `specialArgs` itself
  # (nixpkgs serves the caller's set there) and a key on the set is paid by every nested evaluation's
  # guard. The three bindings are its null specialisations, applied once per evaluation; a stated class
  # applies `declarationStratumWith` per evaluation, and reads `moduleClosureWith class`.
  declarationStratumWith =
    positioned: onRedeclare: class:
    {
      modules,
      specialArgs ? { },
      prefix ? [ ],
      optionsView ? null,
      root ? null,
      # the type's instance `lib`, as at `evalModuleTreeWith`, read by presence
      instance ? null,
    }@req:
    # Closedness is decided first (see THE DECLARATION GUARD), once. On a closed set `callD` returns
    # every module unchanged, so the closed branch folds with `moduleClosure (m: m)` and binds none of
    # `declArgs`, `inadmissible` and `callD`; it publishes `flat` and the filtered `trees` as well,
    # for the value stratum to share. `isList` because `declaredOptions` passes the caller's raw field. The
    # branch spells `declEntries` a second time: a shared top-level helper costs a load thunk.
    if
      isList modules
      && all isAttrs modules
      && builtins.catAttrs "__functor" modules == [ ]
      && builtins.catAttrs "imports" modules == [ ]
      && builtins.catAttrs "require" modules == [ ]
    then
      let
        flat = (if class == null then moduleClosure else moduleClosureWith class) specialArgs (
          m: m
        ) root modules;
        declEntries = prelude.imap0 (i: e: {
          idx = i;
          file = e._file;
          options = optionsOf (moduleSyntaxChecked e).content;
        }) flat;
        sitesAt = declaringSitesAt (length prefix) declEntries;
        # `mergeOptionDeclTrees`' own root filter, run here once so the body can tell a single tree
        # from the count: one tree folds to its one `validateDeclSubtree` copy whatever `onRedeclare`
        # is, so the body reads `options` instead of copying the tree again
        trees = filter (
          v:
          if v ? _type && (isOptLeaf v || declPlaneMisuseTag v != null) then
            throw (declPlaneMisuseMessage prefix v (if isOptLeaf v then "option" else declPlaneMisuseTag v))
          else
            v ? type || v != { }
        ) (builtins.catAttrs "options" declEntries);
      in
      {
        inherit
          declEntries
          sitesAt
          flat
          trees
          ;
        options = mergeOptionDeclTrees (onRedeclare sitesAt) prefix trees;
      }
    else
      let
        inadmissible =
          subject: demand:
          throw "gen-merge: a module ${demand} while its own declarations were being folded, and the declaration stratum does not consume the value stratum's output (nothing consumes its own stratum's in-flight output, so the option key set is unconditional). Declare the option unconditionally and gate its `config' instead${
            if subject == "options" then
              ""
            else
              ", or compose the modules before evaluation rather than through `imports = [ config.… ]'"
          }";

        # The caller's set is the RIGHT operand, as in nixpkgs' `evalModules`: a caller key among
        # `config`/`options`/`prefix`/`name` is the value every module reads, at both strata
        # (ADR-0039's serve half). A caller's value is not this evaluation's in-flight
        # output, so reading it here consumes nothing of stratum 2.
        # nixpkgs' `doCollect` order: the engine's set on the left, the caller's `specialArgs` on the
        # right, so a caller's `lib`, `_class`, `_prefix` or `specialArgs` wins as there.
        # `specialArgs` is nixpkgs' base argument of that name: the caller's set, as handed to this
        # evaluation, with no key the engine adds.
        declArgs =
          (
            if positioned && !(specialArgs ? config) then
              if req ? instance then
                {
                  lib = instance;
                  _class = class;
                  _prefix = prefix;
                  config = inadmissible "config" "read `config'";
                  options =
                    if optionsView == null || optionsView.options == null then
                      inadmissible "options" "read `options'"
                    else
                      optionsView.options;
                  inherit specialArgs;
                  name = inadmissible "config" "read the module argument `name'";
                }
              else if !(engine ? lib) then
                {
                  _class = class;
                  _prefix = prefix;
                  config = inadmissible "config" "read `config'";
                  options =
                    if optionsView == null || optionsView.options == null then
                      inadmissible "options" "read `options'"
                    else
                      optionsView.options;
                  inherit specialArgs;
                  name = inadmissible "config" "read the module argument `name'";
                }
              else
                {
                  inherit lib;
                  _class = class;
                  _prefix = prefix;
                  config = inadmissible "config" "read `config'";
                  options =
                    if optionsView == null || optionsView.options == null then
                      inadmissible "options" "read `options'"
                    else
                      optionsView.options;
                  inherit specialArgs;
                  name = inadmissible "config" "read the module argument `name'";
                }
            else if req ? instance then
              {
                lib = instance;
                _class = class;
                _prefix = prefix;
                config = inadmissible "config" "read `config'";
                options =
                  if optionsView == null || optionsView.options == null then
                    inadmissible "options" "read `options'"
                  else
                    optionsView.options;
                inherit specialArgs;
              }
            else if !(engine ? lib) then
              {
                _class = class;
                _prefix = prefix;
                config = inadmissible "config" "read `config'";
                options =
                  if optionsView == null || optionsView.options == null then
                    inadmissible "options" "read `options'"
                  else
                    optionsView.options;
                inherit specialArgs;
              }
            else
              {
                inherit lib;
                _class = class;
                _prefix = prefix;
                config = inadmissible "config" "read `config'";
                options =
                  if optionsView == null || optionsView.options == null then
                    inadmissible "options" "read `options'"
                  else
                    optionsView.options;
                inherit specialArgs;
              }
          )
          // specialArgs;

        # `callM`'s shape, over the declaration stratum's arguments. A module arg that is not in
        # `declArgs` comes from `_module.args`, which is a `config` value and therefore stratum 2's:
        # it refuses with the same reason rather than resolving to a different one, unless a staged
        # view fold's `optionsView.args` holds it. Its key set is read under `tryEval`, so a set whose keys
        # read a refusal leaves the argument refused by its own name. Under a caller's `specialArgs.config`
        # the argument is that set's (`callM`), a caller's value and none of this evaluation's output.
        #
        # `declArgs` is the RIGHT operand for `callM`'s reason: a formal it holds (specialArgs, the
        # refusing `config`/`options`, `_prefix`) binds `declArgs`' OWN attribute, so every declaring
        # module sees one value slot, and a `withArgs` relation comparing what two of them pass
        # decides on that slot (`slotsDiffer`). The swap changes cell identity only, never a value.
        # Per key k: a formal in `declArgs` has `extra.k` = `declArgs.k`; a formal not in `declArgs`
        # has the inadmissible refusal in `extra` and nothing in `declArgs`; a key in `declArgs`
        # that is not a formal is absent from `extra`. Both operand orders hold one value per key.
        callD =
          m:
          if builtins.isPath m then
            callD (import m)
          else if isFunction m || m ? __functor && isFunction m.__functor && isFunction (m.__functor m) then
            let
              formals =
                if m ? __functor then m.__functionArgs or (functionArgs (m.__functor m)) else functionArgs m;
            in
            # `callM`'s elision: every formal in `declArgs` means the served set IS `declArgs`. The other
            # branch's set is spelled at its one use, so an elided application binds no slot for it.
            # a lambda's formals are booleans, so the served test is one set comparison over two variables, with no
            # thunk for a predicate or a name list; a functor record's stated `__functionArgs` keeps the per-name test
            if
              (
                if m ? __functor then
                  all (name: declArgs ? ${name}) (attrNames formals)
                else
                  formals == builtins.intersectAttrs declArgs formals
              )
            then
              m declArgs
            else
              m (
                mapAttrs (
                  name: _:
                  declArgs.${name} or (
                    if name != "lib" && specialArgs ? config._module.args.${name} then
                      specialArgs.config._module.args.${name}
                    else if
                      optionsView != null
                      && (name == "lib" || !(specialArgs ? config))
                      && optionsView ? args
                      && (builtins.tryEval (optionsView.args.moduleArgs ? ${name})).value
                    then
                      optionsView.args.moduleArgs.${name}
                    else
                      # Unserved here; the guard cannot tell absent from `_module.args`-only without forcing config.
                      throw
                        "gen-merge: a module read the module argument `${name}' while its own declarations were being folded, and `${name}' is not among the arguments this evaluation serves while declaring options (its `specialArgs'${
                          if req ? instance then
                            ", and the `lib' of the instance its type was built with"
                          else if engine ? lib then
                            ", and the `lib' this engine was instantiated with"
                          else
                            ""
                        })${
                          if name == "lib" && !(req ? instance) && !(engine ? lib) then
                            "; this engine was instantiated without a `lib', so it serves none"
                          else
                            ""
                        }. ${
                          if specialArgs ? config && name != "lib" then
                            "Under the caller's `specialArgs.config' it is looked up in that set's `_module.args', which does not define it: define it there, or pass `${name}' through `specialArgs'"
                          else
                            "A value set only through `_module.args' is `config', so it cannot be read while options are being declared: pass `${name}' through `specialArgs' instead"
                        }"
                  )
                ) formals
                // declArgs
              )
          else if isAttrs m then
            if m ? __functor then callD (m.__functor m) else m
          else if isPathString m then
            callD (import m)
          else
            notAModule m;

        flat =
          if optionsView != null && optionsView ? closure then
            let
              u = removal.closure specialArgs class callD root modules (optionsView.closure // { left = true; });
            in
            if builtins.catAttrs "left" u == [ ] && all removal.statesNone u then
              u
            else
              (if class == null then moduleClosure else moduleClosureWith class) specialArgs callD root modules
          else
            (if class == null then moduleClosure else moduleClosureWith class) specialArgs callD root modules;
        # One tree per entry (`optionsOf`, read inline), shared: the fold reads the list and each site
        # record holds its entry's element, so the spine never builds the records and no reader computes
        # a tree twice.
        trees = map (e: (moduleSyntaxChecked e).content.options or { }) flat;
        declEntries = prelude.imap0 (i: e: {
          idx = i;
          file = e._file;
          options = builtins.elemAt trees i;
        }) flat;
        sitesAt = declaringSitesAt (length prefix) declEntries;
      in
      # ONE door for the whole engine: every downstream reader (`mergeTree`'s `declaredPairs`,
      # `declLeafEntries`, `moduleDefFootprint`, `declaringSitesAt`) consumes this tree or a value
      # traced back to it, so guarding the producer here covers all five tags at any nesting depth
      # on both the `.options` and `.config` planes. The view fold's record is spelled apart, so a
      # record no staged pass reads carries no `moduleArgs` slot.
      if optionsView == null || !(optionsView ? args) then
        (
          # the guard's walk publishes its decision only where it recorded one (a slow level)
          if
            optionsView != null || flat == [ ] || (head flat) ? dis || builtins.catAttrs "kept" flat == [ ]
          then
            {
              inherit declEntries sitesAt;
              options = mergeOptionDeclTrees (onRedeclare sitesAt) prefix trees;
            }
          else
            {
              inherit declEntries sitesAt;
              options = mergeOptionDeclTrees (onRedeclare sitesAt) prefix trees;
              closure =
                # shareable where every recorded level read nothing but its keys and paths: each occurrence unkeyed,
                # its key's first holder or a same-path drop (`keyedDrop`'s first arm, which reads no key comparison); no
                # meeting key
                if
                  all (
                    r:
                    !(r ? kept)
                    || all (
                      {
                        p,
                        k,
                        e,
                        ...
                      }:
                      k == null
                      || (
                        builtins.substring 0 1 k == "k"
                        && (
                          (!(r.seen ? ${k}) && r.first.${k}.p == p)
                          ||
                            isPathModule e.m0
                            && isPathModule (r.seen.${k} or r.first.${k}).e.m0
                            && toString e.m0 == toString (r.seen.${k} or r.first.${k}).e.m0
                        )
                      )
                    ) r.at
                  ) flat
                then
                  {
                    inherit flat;
                    located = root != null;
                  }
                else
                  null;
            }
        )
      else
        let
          options = mergeOptionDeclTrees (onRedeclare sitesAt) prefix trees;
        in
        {
          inherit declEntries sitesAt options;
          moduleArgs =
            if options ? _module then
              { }
            else
              let
                # `pushDownProperties` restricted to the one key `moduleArgSetsOf` and `overridden` read: the result
                # answers `? _module` and `._module` as the pushed-down config does. A config that is not a property
                # is its own slice, and a non-attrset stays as it stands (it carries no key, and in a merge it wins
                # first, as `mergeConfigAttrs` lets it); two `_module` parts join by `mkMerge`.
                part =
                  v:
                  if !(v ? _type) then
                    v
                  else if v._type == "merge" then
                    foldl' (
                      acc: c:
                      if !(isAttrs acc) then
                        acc
                      else
                        let
                          x = part c;
                        in
                        if !(isAttrs x) then
                          x
                        else if !(x ? _module) then
                          acc
                        else if !(acc ? _module) then
                          x
                        else
                          {
                            _module = priority.mkMerge [
                              acc._module
                              x._module
                            ];
                          }
                    ) { } v.contents
                  else if v._type == "if" || v._type == "override" then
                    let
                      c = part v.content;
                    in
                    if !(c ? _module) then
                      c
                    else if v._type == "if" then
                      { _module = priority.mkIf v.condition c._module; }
                    else
                      { _module = priority.mkOverride v.priority c._module; }
                  else
                    v;
              in
              # a structured module's config, as `configOf` reads it (its `meta` holds no `_module`); a shorthand
              # module's metadata keys are stripped and its `_module` restored, so the module is its own config here
              builtins.zipAttrsWith mergeModuleArg (
                moduleArgSetsOf prefix (
                  map (
                    { _file, content, ... }:
                    {
                      inherit _file;
                      attrs =
                        # `part`'s first arm in place: a config that is no property is its own slice, with no thunk for the argument
                        if content ? config || content ? options then
                          (if (content.config or { }) ? _type then part (content.config or { }) else content.config or { })
                        else
                          part content;
                    }
                  ) flat
                )
              );
        };

  # The stratum-1 fold alone, stamped: the value path's own judge of what a gen `submodule` leaf
  # declares (`moduleLeafSubOptions`). It is the guard's pass 0, with `config`, `options` and module
  # arguments bound to named refusals, so it is not what the evaluation declares (`declaredOptions`).
  declarationsOf =
    o:
    let
      s = declarationStratum o;
    in
    moduleOwn.stamp (o.prefix or [ ]) (stampOptions s.sitesAt (o.prefix or [ ]) s.options);
  # THE STRATUM-1 ENTRY, published beside `evalModuleTree`: a consumer wanting DECLARATIONS without
  # values (gen-schema's kind introspection and identity key set) reads the evaluation's own declared
  # records, without its `config` or the unmatched-definition check. They are the value path's
  # declarations (`result.options`, the knot's inner binding, never the export), read by a knot flagged
  # `declares`, so the two publications cannot disagree: a nixpkgs-grammar declaration that reads
  # `options`, a module argument or `config` is served here as nixpkgs' fold serves it, through the
  # guard's staged passes and resolution levels (ADR-0033 as amended, ADR-0039), and a gen-typed one
  # needing its own stratum is refused by name on both. Its records carry nixpkgs' `fixupOptionType`
  # type, as `.options`' do (`servedType`), and refuse the evaluated keys by name.
  #
  # Its options lead and `modules` comes last, as at `evalModuleTree`: the same
  # two of that door's options it reads, closed, refused by name at `declaredOptions opts`.
  declaredOptions =
    prelude.door
      {
        name = "gen-merge.declaredOptions";
        optional = [
          "specialArgs"
          "prefix"
        ];
      }
      (
        o: modules:
        evalModuleTreeWith (knotRoot // { declares = true; }) true false (o // { inherit modules; })
      );

  # ── THE ONE DRIVER — this library declares no fixpoint of its own ─────────────────────────────
  # ADR-0006 / ADR-0008 §1. What was `prelude.fix (result: …)` is the SAME knot, driven by the
  # injected evaluator: the module tree is ONE node, and the self-referential `result` is an
  # ORDINARY attribute on it whose body reads itself back through `self.get`. `children` and
  # `imports` are the evaluator's required attributes and this node has neither — it is a leaf, and
  # the spawn channel is deliberately not used here (a submodule stays a nested invocation of this
  # same constructed library, which is many invocations of one instance, not many instances).
  #
  # NO CARRIER IS DECLARED AND NO CIRCULAR ATTRIBUTE IS USED, and that is what makes an ordinary
  # attribute sufficient: the returned attrset's KEY SET does not depend on the self-read, so the
  # read lands on an already-demanded position rather than re-entering the body. Measured: three
  # self-read sites enter the body ONCE, and the value is byte-equal to the same record computed by
  # Nix's own `let` self-reference — the sharing `prelude.fix` owned is now the evaluator's `_eval`
  # memo. Without that property the re-encoding would be exponential at this engine's three sites
  # (`result.options`, `result.moduleConfig`, `result.moduleArgs`, all in `baseArgs`/`extra`).
  #
  # WHAT THIS DOES NOT BUY, stated because the shape invites the over-read: containment comes only
  # from a DECLARED carrier, so an ordinary value-plane self-reference (`config.x = config.x`)
  # still aborts uncatchably, exactly as it did under `fix`. What refuses by name is the
  # DECLARATION plane, at the fold, and that is a different mechanism (`declaredOptions`).
  #
  # The roots are built once for the library rather than per call: the node set is a constant.
  knotId = "module-tree";
  knotAttr = "result";
  #
  # ── THE MINTING KNOT ─────────────────────────────────────────────────
  # A ROOT evaluation's knot is a node of the kind `module-tree`, which declares ONE `nta`, `nested`:
  # its children are the nested trees its option values hold, one per nesting POSITION, minted by
  # the key walk below with Unit 1's identifier (`mintNtaId host "nested" group key`). The builder
  # reads the product the walk computes inside `result`; the seeds address the host attribute
  # `definitions`, one list of definitions per group. A child is a node of the same kind, so its
  # own nested trees are its children in turn: `evalModuleTree` is ONE `scope.eval`, and every
  # nested tree is a node of it (ADR-0006, ADR-0008 §1). The registry and the scope are constants.
  #
  # A child's `result` is its tree's evaluation, read off its host's position record, never off a
  # closure: its definitions, `loc`, report mode and member from the host's `positions` at its own
  # coordinates (`getHostAt`, the host's equation for this child: Söderberg & Hedin 2013 §2.3, §4.1).
  # Its record carries the seed, the addresses of those definitions, unread by the evaluation (arm
  # (B), `childTree`). Carrying the `nta` costs a constant per `scope.eval`
  # (the registry crossing the door); a root pays it once for every tree it holds.
  knotKindName = "module-tree";
  knotScopeMinting = scope.mkRoots {
    parentGraph = scope.graph.node knotId;
    importGraph = scope.graph.empty;
    decls.${knotId} = { };
    kindById.${knotId} = knotKindName;
    kinds = scope.mkKinds [
      (scope.mkKind {
        # A CANDIDATE (`childTree`) holds no nested tree of its own: its record answers as a
        # selected child's does, and only its `result` refuses, so an enumeration never meets it. A
        # CONTAINER NODE holds its elements' trees (`containerNode`).
        nta.nested =
          self: id:
          if
            id == knotId
            || interface.isNesting (self.getHostAt "positions").member
            || (self.getHostAt "positions").mode == "container"
          then
            (self.get id knotAttr)._nested.product
          else
            { };
        # ITS MODULE GRAPH: every tree, the root and each nested one, mints the
        # modules it reaches as ONE identity-keyed family, so identity never crosses trees. A module
        # node hosts no children: its position's `member` is not nesting and its `mode` is not
        # `container`, which both builders read.
        nta.modules =
          self: id:
          if id == knotId || interface.isNesting (self.getHostAt "positions").member then
            (knotModules self id).product
          else
            { };
        # ITS OWN TYPE'S EMPTY VALUE: a tree's one empty-seed child, whose
        # member is the tree's own type (`typePosition`). ON DEMAND: `getNta` and an identifier reach
        # it, and no enumeration does (gen-scope `ntaEnumerated`), because each such child holds
        # another one level deeper, without end, as nixpkgs' `base` evaluations do.
        nta.type =
          self: id:
          if id == knotId || interface.isNesting (self.getHostAt "positions").member then
            { empty."[]" = [ ]; }
          else
            { };
        ntaOnDemand = [ "type" ];
      } knotKindName)
    ];
  };
  knotNoChildren = _: _: { };
  # IMPORT EDGES, gen-scope's `imports` reference attribute (Hedin 2000): a module node names the ids
  # its imports identify to, a tree the ids of its own module list, anything else none. A diamond is
  # two edges into one id, and `queryReverse` answers a module's importers.
  knotImports =
    self: id:
    if id == knotId then
      (knotModules self id).roots
    else
      let
        p = self.getHostAt "positions";
      in
      if p.mode == "module" then
        p.imports
      else if interface.isNesting p.member then
        (knotModules self id).roots
      else
        [ ];
  # A tree's module family, off its closure; its seeds address the closure as the last list of the
  # tree's `definitions`, after the nested family's own.
  knotModules =
    self: id:
    let
      r = self.get id knotAttr;
    in
    let
      top0 = moduleTop r._callM r._modList;
      graph0 = removal.closeKept r._flat (removal.rootOrder r._root top0.roots);
    in
    moduleFamily id (length r._nested.groups) r._flat (
      if length graph0 == length r._flat then
        {
          top = top0;
          graph = graph0;
        }
      else
        a3.refinedGraph r._root r._flat r._callM r._modList
    );
  knotDefinitions =
    let
      nestedDefinitions = n: map (g: g.definitions) n.groups;
    in
    self: id:
    let
      r = self.get id knotAttr;
    in
    if r ? _flat then nestedDefinitions r._nested ++ [ r._flat ] else nestedDefinitions r._nested;
  knotPositions =
    self: id:
    let
      r = self.get id knotAttr;
    in
    {
      nested =
        if !(isAttrs r._nested.positions) then
          [
            "indexed-groups/1"
            "json-path"
            r._nested.trie
          ]
        else
          r._nested.positions;
      modules = if r ? _flat then (knotModules self id).positions else { };
      type.empty."[]" = r._nested.typePosition;
    };
  driveKnot =
    let
      knotScope = scope.mkRoots {
        parentGraph = scope.graph.node knotId;
        importGraph = scope.graph.empty;
        decls.${knotId} = { };
      };
      knotNoImports = _: _: [ ];
      driveKnot =
        f:
        (scope.eval { } {
          children = knotNoChildren;
          imports = knotNoImports;
          ${knotAttr} = self: id: f self (self.get id knotAttr);
        } knotScope).get
          knotId
          knotAttr;
    in
    driveKnot;
  # In projection mode every child reads the strict freeform configuration.
  # With mode true the gen-scope evaluation itself rides the result as `_evaluation`, for this
  # library's own suites (its `allNodeIds` holds the minted children). Never the published door's.
  driveKnotMinting =
    mode: f:
    let
      evaluation = scope.eval { } {
        children = knotNoChildren;
        imports = knotImports;
        ${knotAttr} =
          self: id:
          if id == knotId then
            f self (self.get id knotAttr)
          else if mode == "projection" then
            childTree (self // { projection = true; }) id
          else
            childTree self id;
        definitions = knotDefinitions;
        positions = knotPositions;
      } knotScopeMinting;
      r = evaluation.get knotId knotAttr;
    in
    if mode == true then
      r
      // {
        _evaluation = evaluation // {
          get =
            id: attr:
            let
              v = evaluation.get id attr;
            in
            if attr == "positions" then
              v // { nested = (import ./positions.nix).all (evaluation.get id knotAttr)._nested.positions; }
            else
              v;
        };
      }
    else
      r;

  # ── A CHILD'S EVALUATION ─────────────────────────────────────────────────
  # The call a nesting type's called form made, field for field, with each field read from the
  # host's position record at the child's coordinates: its member's module set plus one entry per
  # definition the position holds, the placing fold's `loc` as the prefix, the member's own arguments
  # (with `name` where the member injects one), in the report mode its site decides. An EMPTY
  # position evaluates with the member's `empty` arguments, as its `whenEmpty` did. The warm path
  # stays cold at a child, the documented boundary (`evalModuleTreeWith`'s `warmFrom` note).
  #
  # The definitions come off the host's equation, not through the seed (owner ruling 2026-09-28,
  # arm (B), amending v8 item 4 and OQ3 (a-ii)): the seed stays minted on the child's record as the
  # addresses of those same definitions, the constructed descent that is the termination ground,
  # and the evaluation does not resolve it: resolving each address through Unit 1's `readAddress`
  # would re-read, at a price per tree, values the position record already holds.
  #
  # A CANDIDATE (an over-approximated child the host's fold never selected, item 2) refuses here,
  # on `result` alone, before any of its member's modules is applied: its member is the one the
  # host fold's own `split` chain reaches, `choose` included, and a member that is not a nesting
  # type means the fold did not select a nested tree at this position. The rule, for a reader that
  # enumerates: a per-node reader of `result` over an enumeration reads it only for a selected child.
  #
  # A CONTAINER NODE is the one child that is not a tree: its position
  # is marked `mode = "container"` (`containerAt`), its seed addresses the position's definitions,
  # which it reads off the host's position record as a tree does (arm (B)), its own
  # `container` group keys the positions its member's walk reaches over those definitions only
  # (`under = null`, so exactly), and its `result` is `{ value; _nested; }`: the member's threaded
  # fold at the host's `loc`, reading its trees as its own children. A reader of `result` checks the
  # position's `mode` first: `.config` on a container node is a missing attribute, which `tryEval`
  # does not catch.
  containerNode =
    self: id:
    let
      p = self.getHostAt "positions";
      # Its definitions off the host's position record, as a tree's (`childTree`, arm (B)).
      defs = map (d: { inherit (d) file value; }) p.defs;
      records = keyWalk null p.loc p.member [ ] p.loc (
        builtins.genList (
          i:
          builtins.elemAt defs i
          // {
            at = [
              i
              "value"
            ];
          }
        ) (length defs)
      );
      positions.container =
        let
          group = p.group // {
            anchorDefs = seedDeclAts.localSeeds p;
          };
        in
        listToAttrs (
          map (r: {
            name = if r ? open then "_incomplete" else builtins.toJSON r.key;
            value =
              if r ? open then
                r.open
              else
                {
                  inherit (r)
                    key
                    loc
                    member
                    defs
                    ;
                  inherit group;
                  address = map (d: {
                    attr = "definitions";
                    def = 0;
                    inherit (d) at;
                  }) r.defs;
                  # `nestedGroups`' fuel refusal, on the field the dispatch reads before minting this node:
                  # a container node minting one over an empty seed has no tree between to refuse it
                  mode =
                    if r.defs == [ ] && p.emptyRun >= interface.importedTypeWalkFuel then
                      throw (emptyRunRefusal "container node" r.loc)
                    else if r ? container then
                      "container"
                    else
                      positionMode {
                        carried = false;
                        strict = false;
                      } r.type r.key;
                  emptyRun = if r.defs == [ ] then p.emptyRun + 1 else 0;
                };
          }) records
        );
      # the node's own accessor, published beside its value: a foreign chain's one fold, run at its
      # host, threads each element below this node through it (`interface.threadedForeign`)
      accessor = evAt {
        reader = self;
        result._nested = { inherit positions; };
      } "container";
    in
    {
      value = mergeDefsThreaded accessor p.loc p.member defs;
      inherit accessor;
      _nested = {
        groups = [ { definitions = defs; } ];
        product.container =
          if positions.container ? _incomplete then
            candidates {
              incomplete = positions.container._incomplete;
              members = mapAttrs (_: q: q.address) (builtins.removeAttrs positions.container [ "_incomplete" ]);
            }
          else
            mapAttrs (_: q: q.address) positions.container;
        inherit positions;
      };
    };
  # Each group holds its own lazy declaration anchors. Reading a seed follows
  # those positions directly, without resolving the host a second time by id.
  seedDeclAts =
    let
      # ── THE DECLARATION ADDRESS OF A SEED (design 2026-09-30 §1, ADR-0034's rider) ──
      # Each position's seed definitions, as `positions` holds them, each spelled as the place it was
      # DECLARED: the declaring module's anchor, the option path, and the structural path the discharge
      # took (`declAtsOfGroup`, then the key walk's own steps past the group ordinal and `"value"`). A
      # nesting type that declares `nests.declAt = true` receives its seed's as `declAt` (`childTree`);
      # The other readers leave the group anchor suspended.
      #
      # An anchor is gen-merge's local spelling of a module's identity (`moduleKeyOf`), chained so that it
      # is injective over the whole evaluation, every child tree included, never only within one tree:
      # - a ROOT's top-level or keyed module is its own spelling (`[ "a:<i>" ]`, `[ "k<key>" ]`);
      # - a CHILD's seed module is its host's address for that seed, so the address chains from the
      #   root through every nesting; its OWN modules (the nesting type's, which every child of that type
      #   shares) and its keyed imports sit under the child's own address, `{ module = <i | key>; }`
      #   appended, where that address is the seed's for a single-seed position and `{ loc = <loc>; }`
      #   otherwise;
      # - an anonymous import is its importer's anchor, `imports`, its index;
      # - an option default is the tree's address (none for a root) with `{ default = true; }`.
      # The attrset markers are never an option name, an attribute step or an index, so no two
      # declarations share an address. The spelling carries module identity without the mint:
      # in gen's engine keyed and path modules keep their address under reorder, an anonymous
      # module moves with its own position in its importer (design §1 item 2). Under a FOREIGN mount
      # the export bridge's root (`nestedTreeAt`) is handed nixpkgs' `{ file; value; }` list, which
      # carries no module key, so each seed is a top-level module of that root, anchored `a:<i>` by its
      # index in nixpkgs' hand-over order: there no keyed or path declaring module's address survives,
      # and a seed's address moves when the modules are reordered (ADR-0025 item 1, the
      # interoperability limit; pinned by gen-aspects `ci/tests/foreign-include-order.nix`).
      declAnchorOf =
        r: p: seeds:
        let
          flat = r._flat;
          nFlat = length flat;
          nTop = length r._modList;
          nOwn = nTop - length seeds;
          k = length (r._root.nests.modules or [ ]);
          tree =
            if p == null then
              null
            else if length seeds == 1 then
              head seeds
            else
              [ { inherit (p) loc; } ];
          under = x: if tree == null then [ x ] else tree ++ [ { module = x; } ];
          top =
            i: k:
            if tree == null then
              [ k ]
            else if i >= nOwn then
              builtins.elemAt seeds (i - nOwn)
            else
              tree ++ [ { module = i; } ];
          graph =
            let
              graph0 = removal.closeKept flat (removal.rootOrder r._root (moduleTop r._callM r._modList).roots);
            in
            alignedGraph "the declaration anchors" flat (
              if length graph0 == length flat then
                graph0
              else
                (a3.refinedGraph r._root flat r._callM r._modList).graph
            );
          anch =
            g:
            if g.importer.key == "" then
              top g.i g.key
            else if builtins.substring 0 1 g.key == "k" then
              under g.key
            else
              anch g.importer
              ++ [
                "imports"
                g.i
              ];
          # The closure keeps every unkeyed top-level module, in order, ahead of every import
          # (`moduleLevels`), so where no top-level module is keyed and none is removed a top-level
          # module's anchor is read off its index, with no closure walk.
          topPlain =
            !(removal.removes flat r._modList)
            && all (e: nodeKeyOf e == null) (
              prelude.genList (builtins.elemAt flat) (if nTop < nFlat then nTop else nFlat)
            );
        in
        mi:
        if mi == null then
          (if tree == null then [ ] else tree) ++ [ { default = true; } ]
        else
          let
            fi = nFlat - 1 - mi;
            # the top-level module at closure index `fi`, under the root's order (`rootOrder`)
            i = if fi + k < nTop then fi + k else fi + k - nTop;
          in
          if fi < nTop && topPlain then top i "a:${toString i}" else anch (builtins.elemAt graph fi);
      # ONE OPTION GROUP'S DECLARATION ADDRESSES, aligned with its `definitions`: the
      # same discharge, priority and order passes in their path-carrying twin (`addressedDefs`), seeded
      # with each definition's declaring module's anchor (`anchorOf modIndex`; `anchorOf null` for the
      # option's default) and the option path, so a surviving definition keeps the address it was
      # written at, never its merge position.
      declAtsOfGroup =
        normalize: anchorOf: l:
        if l.defs == [ ] && !(l.opt ? default) then
          [ ]
        else
          map (d: d.at) (
            addressedDefs (
              map (d: d // { at = anchorOf (d.modIndex or null) ++ l.path; }) (
                normalize (withDeclaredDefault l.opt l.defs)
              )
            )
          );
    in
    {
      inherit declAtsOfGroup declAnchorOf;
      localSeeds = p: map (a: builtins.elemAt p.group.anchorDefs (head a.at) ++ drop 2 a.at) p.address;
    };
  # A child stating `nests.instance` is served it (ADR-0039, the nested evaluation), except the child of an
  # evaluation's own `_module` leaf, the group `nestedGroups` names `["_module"]` (a literal, so no load
  # thunk): the engine's own `_module` declaration, built on this engine's instance, is that option's last
  # declaration (nixpkgs' `internalModule` follows every module), and the last declaration's instance serves.
  # The key is copied by `intersectAttrs` over `instanceSlot`, which shares the attribute's value: `inherit (n)
  # instance` is a selection thunk per child.
  childTree =
    let
      # The knots an evaluation is driven on, chosen where `evalModuleTreeWith` is bound, so a call
      # pays no argument for the choice: a root's (the minting knot), a root's whose evaluation is
      # exposed to this library's suites, and the declaration-only plain knot a type's `declares` reads
      # (it folds no value, so it holds no child). A child's knot is its own node (`childTree`). `partial`: the
      # evaluation's declared options fold partially (the realizer's `mergeOption`); only `childTree` sets it.
      # `closed`: the tree is closed by the name placeholder; only `closedTree` sets it.
      knotChild = {
        partial = false;
        mints = true;
        mode = "serve";
        inner = true;
        positioned = false;
        closed = false;
        drive = null;
      };
      # A nested tree over definitions at a position: the sets its modules are applied to hold the
      # position's `name` (`positionArgsAt` of its `prefix`), resolved against the modules' own
      # definitions by `positionNameOf` only when one states it. A knot, not an argument, because the
      # argument record is built per child and every field on it is paid per child.
      knotChildPositioned = knotChild // {
        positioned = true;
      };
      closedChild = closedTree knotChild;
      closedChildPartial = closedTree (knotChild // { partial = true; });
      childTree =
        self: id:
        let
          p = self.getHostAt "positions";
          member = p.member;
          n = member.nests;
          m = if p.mode == "called" then n.calledMode else p.mode;
        in
        # Each tree branch below passes the group's root, which locates this type's own modules: the nesting
        # record (`nests`, whose modules `rootOrder` counts) and the top level in the order a located collection
        # reads it, `rest ++ n.modules`, the authored `n.modules ++ rest` rotated, built where the two halves are
        # still apart (`moduleClosure` reads it for the modules). Inline at each branch: a let-bound helper is a
        # thunk on every child.
        # A MODULE NODE answers its closure entry off the host's position record, as a
        # container node reads its definitions (arm (B)), and never a tree evaluation.
        if p.mode == "module" then
          {
            inherit (p) _file content srcClass;
          }
        else if !(interface.isNesting member) && p.mode == "container" then
          (
            if member ? collection then
              # a collection its entries can read (lib/types.nix `collectionOf`): the container node over the tied
              # member, whose own value is the view its children are handed
              let
                tied = member.collection node.value;
                node = containerNode (
                  self
                  // {
                    getHostAt =
                      _:
                      p
                      // {
                        inherit (tied) member;
                        group = p.group // {
                          tied = true;
                        };
                      };
                  }
                ) id;
              in
              node // { inherit (tied) value; }
            else
              containerNode self id
          )
        else if !(interface.isNesting member) then
          throw "gen-merge: `evalModuleTree': option `${showOption p.loc}': the fold of the tree holding it did not select a nested tree at this position${
            if isAttrs member then " (it folds as `${member.name or "<unnamed>"}')" else ""
          }, so this nested tree is a candidate and is never evaluated"
        # An entry of such a collection reads the names of its arguments, so that a refusal of theirs (a name given twice)
        # does not wait for a module that takes one; under the bridge the entry's root reads them.
        else if p.group ? tied && builtins.seq n.specialArgs false then
          null
        # The child of a PARTIAL nesting type (`nests.partial`, lib/types.nix `partialSubmodule`) is driven on a
        # partial knot, built here so that only a partial child pays for it, and selected as the call's head so
        # that every other child pays no argument for the choice. With an empty seed too: its declared defaults
        # are a definition at `mkOptionDefault` there as they are under one empty definition, or the empty
        # value would beat a later `mkDefault` at the default priority.
        else if p.defs == [ ] then
          (
            if n.__stockSurface or false then
              closedTree (
                knotChild
                // {
                  stock = true;
                  partial = n.partial or false;
                }
              )
            else if n.partial or false then
              closedChildPartial
            else
              closedChild
          )
            m.carried
            m.inherited
            (
              {
                inherit (n) modules;
                inherit (n) coreShortCircuit;
                root =
                  if p.group.root == null then
                    null
                  else
                    p.group.root
                    // {
                      nests = n;
                      collected = [ namePlaceholder ] ++ n.modules;
                    };
                inherit (n.empty) prefix specialArgs check;
              }
              // (if (n.class or null) == null then { } else { inherit (n) class; })
              // (
                if n ? instance && p.group.name or null != "[\"_module\"]" then
                  builtins.intersectAttrs instanceSlot n
                else
                  { }
              )
            )
            self
            (self.get id knotAttr)
        # A nesting type that declares `nests.declAt` receives each seed's declaration address
        # (`seedDeclAts`), in its own call; every other child is built exactly as before, with no `declAt`
        # attribute and no `if` operand in its `modules`. The chosen call is applied once, outside the
        # `if`: applied in each branch, every tree pays 48 bytes more. A partial type declares no `declAt`
        # (lib/types.nix `mkSubmodule`), so the first branch never holds a partial child.
        else
          (
            if n.declAt or false then
              let
                declAts = seedDeclAts.localSeeds p;
                seeds = prelude.imap0 (
                  k: d:
                  n.entry {
                    inherit (d) file value;
                    declAt = builtins.elemAt declAts k;
                  }
                ) p.defs;
              in
              (
                if n.__stockSurface or false then
                  evalModuleTreeWith (knotChildPositioned // { stock = true; })
                else
                  evalModuleTreeWith knotChildPositioned
              )
                m.carried
                m.inherited
                (
                  {
                    modules = n.modules ++ seeds;
                    # `nests.locOf`, stated beside `declAt`, names the tree's prefix from its one seed's record
                    # and declaration address, so its option locs, messages and `name` render the position the
                    # seed was declared at, not the one the merge gave it. Over several seeds the merge position
                    # stands. Knot identity reads `id`, never `prefix`, so no node moves.
                    prefix =
                      if n ? locOf && builtins.length p.defs == 1 then
                        n.locOf p.loc {
                          inherit (builtins.head p.defs) file value;
                          declAt = builtins.head declAts;
                        }
                      else
                        p.loc;
                    root =
                      if p.group.root == null then
                        null
                      else
                        p.group.root
                        // {
                          nests = n;
                          collected = seeds ++ n.modules;
                        };
                    inherit (n) specialArgs check coreShortCircuit;
                  }
                  // (if (n.class or null) == null then { } else { inherit (n) class; })
                  // (
                    if n ? instance && p.group.name or null != "[\"_module\"]" then
                      builtins.intersectAttrs instanceSlot n
                    else
                      { }
                  )
                )
            else
              let
                seeds = map ({ file, value, ... }: n.entry { inherit file value; }) p.defs;
              in
              (
                if n.__stockSurface or false then
                  evalModuleTreeWith (
                    knotChildPositioned
                    // {
                      partial = n.partial or false;
                      stock = true;
                    }
                  )
                else if n.partial or false then
                  evalModuleTreeWith (knotChildPositioned // { partial = true; })
                else
                  evalModuleTreeWith knotChildPositioned
              )
                m.carried
                m.inherited
                (
                  {
                    modules = n.modules ++ seeds;
                    prefix = p.loc;
                    root =
                      if p.group.root == null then
                        null
                      else
                        p.group.root
                        // {
                          nests = n;
                          collected = seeds ++ n.modules;
                        };
                    inherit (n) specialArgs check coreShortCircuit;
                  }
                  // (if (n.class or null) == null then { } else { inherit (n) class; })
                  // (
                    if n ? instance && p.group.name or null != "[\"_module\"]" then
                      builtins.intersectAttrs instanceSlot n
                    else
                      { }
                  )
                )
          )
            self
            (self.get id knotAttr);
    in
    childTree;

  knotRoot = {
    partial = false;
    mints = true;
    mode = "serve";
    inner = false;
    positioned = false;
    closed = false;
    drive = driveKnotMinting false;
  };
  # The stock surface is this root's knot with `stock = true`: the door of a `stockSurface` instance, and every
  # evaluation an evaluation on it constructs for nixpkgs' contract (its `extendModules`, and its own module
  # type's folds, `typeOver`). A nested evaluation a gen constructor makes (`types.submodule`, a gen `nests`
  # record) is never on it by itself; a join of it with a stock-surface or foreign partner is that partner's. Spelled at its stock-only use sites, not bound here: a binding is a thunk per engine.
  # THE ONE WAY a tree is closed by the name placeholder: its module set gains `namePlaceholder` last and its knot
  # states it, in one act, so `_own.holds` reads the knot and compares no module value.
  # Applied to its knot once, at a binding below, so a call pays no knot of its own.
  closedTree =
    knot:
    let
      k = knot // {
        closed = true;
      };
    in
    carried: inherited: r:
    evalModuleTreeWith k carried inherited (r // { modules = r.modules ++ [ namePlaceholder ]; });
  closedRoot = closedTree knotRoot;

  # ── evalModuleTree — one call = one `evalModules`, one knot on the one evaluator ──────
  # `carried`: whether this evaluation's `undeclared` report is read. `inherited`: whether a tree
  # that carries that report is strict, which makes this evaluation refuse its own level's findings
  # as the nested tree that owns them (`_orphanCheck`). The public binding is
  # `evalModuleTreeWith true false`; only a nesting seam passes anything else: its strict fold
  # `false false`, its reporting fold `true <the carrying evaluation's effective strictness>`.
  # `knot`: which knot the evaluation is driven on (above): a root evaluation mints its nested
  # positions, and a nested evaluation made by a type's called fold does not.
  evalModuleTreeWith =
    knot: carried: inherited:
    {
      modules,
      specialArgs ? { },
      # `null`: not passed, and `_module.check` takes its option default, `true`. Passed, it enters
      # the merge as one `mkDefault` definition, as nixpkgs' deprecated `check` argument does, so a
      # module's own `_module.check` outranks it.
      check ? null,
      prefix ? [ ],
      # Opt-in fixed-input kernel (spec §2.5). Default off ⇒ ZERO behaviour change — the core marker
      # is treated as an ordinary attrset. Firing scope: the REALIZER path (declared leaf options at
      # any depth, via `mergeOptionWith`). The flag PROPAGATES through the moduleTree-as-type nested
      # eval (:519 below), so a nested tree fires consistently; only structural-type element merges
      # (attrsOf/listOf per-element folds) do NOT short-circuit — they stay byte-identical, never
      # seeing the flag (a user-supplied type closed over the plain `mergeDefs`). This matches the
      # tier-2 firing contract (core projection locs are declared-option leaves supplied by the core
      # module).
      coreShortCircuit ? false,
      # The tree as its top-level modules' importer (nixpkgs' `collectStructuredModules` root `parentFile`):
      # a nested tree's is built once per option group (`nestedGroups`), carrying its declaring file. `null`
      # for a top-level tree, whose modules keep nixpkgs' root label.
      root ? null,
      # ── opt-in warm re-eval (design spec §§1-4) ────────────────────────────────────────────────
      # `warmFrom` = the PREVIOUS `evalModuleTree` result (its `config`/`provenance`/`freeformConfig`/
      # `freeformProv` ARE the memo — no new table); `editedModules` = the appended module LIST (the
      # engine flattens it internally, deriving the EDITED tail-count itself). Default null/[ ] ⇒ ZERO
      # behaviour change (the `coreShortCircuit` precedent): the decision is never forced, `mergeTree`
      # takes the cold branch, freeform re-merges cold. Warm SPLICES declared-leaf values/provenance
      # for locs OUTSIDE the dirty footprint (§2), re-merging the rest in the normal fixpoint; a leaf's
      # spliced value IS prev's memoized thunk (byte-identical by the predicate). Fires only here (the
      # top eval); the nested moduleTree-as-type merge stays COLD (a boundary, like provenance's).
      warmFrom ? null,
      editedModules ? [ ],
      # nixpkgs' `class`: a nominal type for modules. Non-null, a collected module stating another
      # `_class` is refused (`flat`); every module reads it as its `_class` argument either way.
      class ? null,
      # The `lib` of the instance whose nesting type this tree is (`nests.instance`, lib/types.nix
      # `submodule`), served to its modules in place of this engine's, as nixpkgs' `submoduleWith`
      # evaluates through its own instance (ADR-0039, the instantiation parameter). Internal: never an
      # `evalModuleTreeOptions` key. Read by PRESENCE (`request ? instance`), never by value, so a null
      # instance's throwing `lib` is forced only by a module that reads it; absent, this engine's.
      instance ? null,
    }@request:
    let
      modList = if isList modules then modules else [ modules ];

      # ── THE DECLARATION GUARD ─────────────────────────────────────────────────────────────────
      # ADR-0033's stratification, enforced rather than arranged. `declarationSpine` applies this
      # module set with `config`, `options` and the module args bound to named refusals, and this
      # forces its declaration SPINE — every merged option path and every `imports` expansion, and
      # no descriptor field. A module whose option KEY SET or whose `imports` TARGETS are a function
      # of `config` therefore refuses by name, `tryEval`-catchably, BEFORE the real fold below can
      # reach it; today the same module reads `infinite recursion encountered` with no name and no
      # containment. A descriptor's own `default` is a stratum-2 value and is never forced here.
      #
      # It costs one declaration-side application of the module set. The value side — the merge, the
      # priority pass, the type folds — is untouched, and the guard forces no definition.
      #
      # The guard returns `declarationStratumWith`'s record for every module set. On a CLOSED set
      # (every module an attrset with no `__functor`, `imports` or `require`) `callD` and `callM` both
      # return each module unchanged, so the two strata collect one value: that record carries
      # `flat`, and the body reads `flat`, `declEntries`, `sitesAt` and `trees` (and, over one tree, `options`)
      # from it instead of computing them a second time. Any other set's record carries no `flat`,
      # and the body, which decides by `declarationGuard ? flat`, computes its own. On an open set the
      # guard therefore returns the stratum-1 record too, where it used to return `null`, and the
      # body's `? flat` reads keep that record live for the evaluation's lifetime (measured: max RSS
      # +1.5–5 MB, `gc.heapSize` unmoved). The syntax
      # checks, the spine merge and the spine walk stay the guard's own and stay eager. Closedness is
      # decided once, in `declarationStratumWith`, spelled inline in primops: a named predicate costs
      # a load thunk.
      #
      # The spine is forced by a copy of `declLeafEntries`'s descent — the same `isOptLeaf` stop, the
      # same group recursion, so the same set of forced nodes — answered as a boolean rather than as
      # `deepSeq (declLeafPaths …)`, which builds and then forces a loc list per declared leaf that
      # nothing reads. Forcing is the whole of the guard; no path is its product. The copy inlines
      # `isOptLeaf` and reads the values by `attrValues`, which lists them in `attrNames` order, so
      # each node is forced at the same step and no binding is made per key.
      #
      # The spine needs leafness per declaring module and never the merged record, so the guard
      # reads `declarationSpine`, whose redeclaration step keeps the later operand, and forces no
      # type. A type-merge refusal surfaces from the value fold, on the read that reaches the option.
      #
      # When the spine does not resolve, the guard takes `stagedDeclarations`: the unresolved nodes are
      # re-tried against the declarations of strictly earlier passes, and only what no pass resolves
      # refuses. The guard returns `s`, beside the unresolved nodes (`pending`) where there are any.
      # A closed set (`s ? flat`) has no module that reads `options`, so every pass would equal the
      # first and the staged path could only re-raise its error: the spine is forced outright there,
      # with no `tryEval` record.
      declarationGuard =
        if knot ? guard then
          knot.guard
        else if
          knot.stock or false
          && !(
            builtins.all builtins.isAttrs modList
            && builtins.catAttrs "__functor" modList == [ ]
            && builtins.catAttrs "imports" modList == [ ]
            && builtins.catAttrs "require" modList == [ ]
          )
        then
          { }
        else
          let
            spine =
              t:
              all (
                v: !(isAttrs v) || v ? _type || (v ? type && v ? outPath && v.type == "derivation") || spine v
              ) (builtins.attrValues t);
          in
          let
            s =
              (
                if class == null then
                  (if knot.positioned then declarationSpinePositioned else declarationSpine)
                else
                  declarationStratumWith knot.positioned spineRedeclare class
              )
                (
                  if request ? instance then
                    {
                      inherit
                        specialArgs
                        prefix
                        root
                        instance
                        ;
                      modules = modList;
                    }
                  else
                    {
                      inherit
                        specialArgs
                        prefix
                        root
                        ;
                      modules = modList;
                    }
                );
          in
          if s ? flat then
            builtins.seq (spine s.options) s
          else if (builtins.tryEval (spine s.options)).success then
            s
          else
            (r: if r == true then s else s // r) (
              stagedDeclarations
                (
                  if class == null then
                    (if knot.positioned then declarationSpinePositioned else declarationSpine)
                  else
                    declarationStratumWith knot.positioned spineRedeclare class
                )
                (
                  # no `root`: the passes decide admission only, and a refusal naming a module's file is
                  # raised first by the spine's own collection (`s`)
                  if request ? instance then
                    {
                      inherit specialArgs prefix instance;
                      modules = modList;
                    }
                  else
                    {
                      inherit specialArgs prefix;
                      modules = modList;
                    }
                )
                s
            );

      typeOver =
        r:
        let
          # The type's module set, as nixpkgs' `submoduleWith` publishes the list its evaluation is built
          # over (`regularModules`): the placeholder, the type's own modules located by
          # their declaring file (`setDefaultModuleLocation`), then a positioned evaluation's
          # `{ _module.args.name = last loc; }`, then its definitions. The tree over no definitions is still
          # named. The groups are the `_module.args` record's (`_own`); an evaluation
          # its importer locates (`root`) is one of the two that name it, so its own modules are never
          # published unlocated.
          moduleSet =
            let
              located =
                if root == null then
                  (ms: ms)
                else
                  map (m: {
                    _file = root._file;
                    imports = [ m ];
                  });
            in
            if knot.positioned then
              [ namePlaceholderModule ]
              ++ located (take r._own.nOwn modList)
              ++ [ (positionModule prefix) ]
              ++ drop r._own.nOwn modList
            else if r._own.holds then
              [ namePlaceholderModule ] ++ located (prelude.init modList)
            else if root != null then
              throw "gen-merge: an evaluation located by its importer (`root') is neither positioned nor closed by the name placeholder, so its module set has no place for the name modules and is not published"
            else
              modList;
          # ONE fold value, whose two evaluating forms READ the tree rather than evaluate it.
          # The tree is a child of the one evaluation that holds it,
          # and `threaded` / `threadedReported` read it through that evaluation's accessor: the site
          # names this tree's `nests`, the fold's `loc` and its `defs`. `threaded` is the STRICT fold,
          # for every site that carries no undeclared report (a container element, a freeform plane):
          # a finding in the child is refused by name when this value is read, as nixpkgs refuses per
          # level. `threadedReported` is the one reporting caller's (the rich realizer fold): the
          # value and the report off ONE read (ADR-0025 item 1). Its child inherits the carrying
          # evaluation's strictness on its position record, so a strict carrier's finding is refused
          # by the tree that owns it. Each refuses a definition outside `admits` before the read
          # (`refusingOutside`). The CALLED forms (`__functor`, `.reported`) refuse by name (item 1).
          strictValue =
            loc: n:
            if n.undeclared == [ ] then
              n.config
            else
              throw (
                "gen-merge: "
                + concatStringsSep "; " (
                  map (
                    u:
                    "option `${showOption u.path}' is not declared by the nested tree that owns it (defined in ${u.file})"
                  ) n.undeclared
                )
                + "; "
                + (if loc == [ ] then "the tree" else "the tree at `${showOption loc}'")
                + " is merged where no undeclared report is carried"
              );
          site = ev: loc: defs: {
            inherit (ev) position;
            inherit nests loc defs;
          };
          nestingFold = {
            __functor =
              _: loc: _:
              throw (calledNestingRefusal "submodule" "mergeDefs" loc);
            reported =
              _: loc: _:
              throw (calledNestingRefusal "submodule" "mergeDefs.reported" loc);
            threaded =
              ev:
              refusingOutside "submodule" isModuleValue (
                loc: defs: strictValue loc (ev.child (site ev loc defs))
              );
            # `strict` is the child's `mode.inherited` by construction (both are the carrying
            # evaluation's strictness); it is kept so the signature stays `.reported`'s.
            threadedReported =
              ev: _strict:
              refusingOutside "submodule" isModuleValue (
                loc: defs:
                let
                  n = ev.child (site ev loc defs);
                in
                {
                  value = n.config;
                  inherit (n) undeclared;
                }
              );
          };
          # The nested tree AS DATA: what its child evaluates, field for
          # field: `entry` is one definition read as `defsAsModules false` reads it (every definition
          # is a module, as the reference `(evalModules …).type` reads it), `empty` is the arguments
          # of the fold over no definitions, `calledMode` is the pair a called site's child runs in,
          # THE SERVED INSTANCE: the request's (`instance`), else this engine's, stated as the record's
          # `nests.instance` and forwarded into every evaluation the record makes (`over`, the union, `declares`,
          # `freeformType`), so a type served inside a child of another engine's evaluation keeps evaluating
          # through it. Spelled at each site, not let-bound: a binding is a thunk per evaluation's type.
          nests =
            (
              if request ? instance then
                { inherit instance; }
              else if engine ? lib then
                { instance = lib; }
              else
                { }
            )
            // {
              modules = moduleSet;
              inherit
                specialArgs
                check
                coreShortCircuit
                class
                ;
              entry = d: head (defsAsModules false [ d ]);
              empty = {
                prefix = [ ];
                inherit specialArgs check;
              };
              calledMode = {
                carried = false;
                inherited = false;
              };
            }
            # on the stock surface, the surface's mark and the root knot its nested evaluations share
            // (
              if knot.stock or false then
                {
                  __stockSurface = true;
                  root = knot.root or (knotRoot // { stock = true; });
                }
              else
                { }
            );
          # The fold over no definitions, CALLED, refuses (item 1): an undefined tree is the child
          # with an empty seed, which the threaded fold reads (`threadedAs`).
          # THE FOLD OVER NO DEFINITIONS OF AN EVALUATION'S OWN TYPE IS A CHILD OF THAT EVALUATION:
          # the `type` NTA's child, with an empty seed, a node of
          # the one evaluation reached on demand and never enumerated; each child's own type nests one
          # level deeper, as each nixpkgs `base` does, and nothing cuts the run: a read that never
          # ends aborts as nixpkgs' does (ADR-0033's price for non-well-founded lazy data). An
          # evaluation that mints no positions (the declaration-only knot) holds none, and reads the
          # bridge's one root evaluation (OQ1 (B)).
          emptyTree.value =
            if r._nested == null then
              nestingFold.threaded (interface.emptyAccessor interface.bridge) [ ] [ ]
            else
              r._nested.emptySelf.config;
        in
        let
          over =
            ms:
            (
              (
                if knot.stock or false then
                  (knot.evalModuleTreeWith or (evalModuleTreeWith (knotRoot // { stock = true; }))) true false
                else
                  evalModuleTreeUnchecked
              )
                (
                  {
                    modules = ms;
                    inherit
                      specialArgs
                      check
                      coreShortCircuit
                      class
                      ;
                  }
                  // (
                    if request ? instance then
                      { inherit instance; }
                    else if engine ? lib then
                      { instance = lib; }
                    else
                      { }
                  )
                )
            ).type;
          freeform = resolvedFreeform (
            map topFreeformEntry (filter hasTopFreeform r._flat)
            ++ concatMap moduleFreeformEntries (map pushedEntry r._flat)
          );
        in
        strategies.defineType {
          name = "submodule";
          mergeDefs = nestingFold;
          whenEmpty = emptyTree;
          admits = isModuleValue;
          shorthandOnlyDefinesConfig = false;
          inherit nests specialArgs;
          # nixpkgs' `base._module.freeformType`, read through the base evaluation's refusal: the fold over no
          # definitions is that base (`emptyTree`, as nixpkgs' `emptyValue.value = base.config`).
          unroledNested = builtins.seq emptyTree.value (
            if freeform == null then { } else { freeformType = freeform; }
          );
          carries.moduleSet = moduleSet;
          recarry =
            c:
            over (
              if isAttrs c && c ? moduleSet then
                c.moduleSet
              else
                throw (import ./carries-text.nix "submodule" "moduleSet")
            );
          typeMergeRel = {
            exact = true;
            __functor =
              _:
              (
                other:
                let
                  pm = interface.importedOffered "moduleSet" other;
                  partnerArgs = other.specialArgs or { };
                in
                if (other.name or null) != "submodule" then
                  { refused = "`submodule' and `${interface.nameOf other}'"; }
                else if pm == null then
                  let
                    joined = interface.joinInStatedRelation {
                      name = "submodule";
                      payload = interface.moduleSetPayload {
                        modules = moduleSet;
                        inherit specialArgs;
                        shorthandOnlyDefinesConfig = false;
                      };
                    } other;
                  in
                  if joined == null then
                    {
                      refused = "`submodule' and a partner whose module set is stated beside parameters this one does not carry, under no relation of its own";
                    }
                  else
                    { merged = joined; }
                # The one datum two `submodule' declarations must agree on beside the name, and the
                # reason names it, since the names agree.
                else if (other.shorthandOnlyDefinesConfig or null) != false then
                  {
                    refused = "`submodule' reading every definition as a module, and a `submodule' reading an attribute-set definition as config";
                  }
                else if builtins.intersectAttrs specialArgs partnerArgs != { } then
                  { refused = "two `submodule' declarations stating the same specialArgs"; }
                else
                  {
                    # the later declaration's instance, where the partner states one too (lib/types.nix
                    # `mkSubmodule`'s union); a partner stating none keeps this engine's
                    # stock when EITHER partner's evaluation was constructed on the stock surface, in both orders: the
                    # stock partner's relation answers the mixed join as a foreign nixpkgs partner's does (the join is
                    # the partner's construction, `interface.joinInStatedRelation`), so the stock spelling decides nothing
                    merged =
                      (
                        (
                          if knot.stock or false || (other.nests or { }).__stockSurface or false then
                            (knot.evalModuleTreeWith or (other.nests or { }).root.evalModuleTreeWith
                              or (evalModuleTreeWith (knotRoot // { stock = true; }))
                            )
                              true
                              false
                          else
                            evalModuleTreeUnchecked
                        )
                          (
                            {
                              modules = pm ++ moduleSet;
                              specialArgs = specialArgs // partnerArgs;
                              inherit check coreShortCircuit;
                            }
                            // (
                              if (other.nests or { }) ? instance then
                                (
                                  if request ? instance then
                                    { inherit instance; }
                                  else if engine ? lib then
                                    { instance = lib; }
                                  else
                                    { }
                                )
                              else
                                { }
                            )
                          )
                      ).type;
                  }
              );
          };
          substructure = {
            modules = moduleSet;
            declares =
              prefix:
              (
                (
                  if knot.stock or false then
                    (knot.closedTree or (closedTree (knotRoot // { stock = true; }))) true false
                  else
                    evalModuleTreeClosed
                )
                  (
                    {
                      modules = moduleSet ++ [ noCheckForDocsModule ];
                      inherit
                        prefix
                        specialArgs
                        check
                        class
                        ;
                    }
                    // (
                      if request ? instance then
                        { inherit instance; }
                      else if engine ? lib then
                        { instance = lib; }
                      else
                        { }
                    )
                  )
              ).options;
            # the documentation evaluation's freeform type, through its refusal: nixpkgs' `description` and
            # `getSubOptions` read `docsEval._module.freeformType`. The nested door: reading `_module` needs no
            # positions
            freeformType =
              (
                (
                  if knot.stock or false then
                    closedTree (
                      knotRoot
                      // {
                        mints = false;
                        drive = driveKnot;
                        stock = true;
                      }
                    ) true false
                  else
                    evalModuleTreeNestedClosed
                )
                  (
                    {
                      modules = moduleSet ++ [ noCheckForDocsModule ];
                      inherit
                        specialArgs
                        check
                        class
                        ;
                    }
                    // (
                      if request ? instance then
                        { inherit instance; }
                      else if engine ? lib then
                        { instance = lib; }
                      else
                        { }
                    )
                  )
              )._module.freeformType;
            rebuild = over;
          };
        };
      # The evaluation's body: the knot's own attribute, over the node's reader `self` and the
      # fixpoint `result`. A root's knot drives it; a child's knot is its own node (`childTree`).
      body = (
        self: result:
        let
          # The caller's set is the RIGHT operand, as at `declArgs` and as in nixpkgs.
          baseArgs =
            (
              # A positioned evaluation carries its `name` here, resolved as a definition
              # (`positionNameOf`) and outranked by a caller's: a key in the set every module is
              # applied to, so a module reading `name` takes `callM`'s elided application. Where a
              # module declares `options._module`, `moduleArgs` holds it, after any `apply`. Under a
              # caller's `config` it is looked up there, as any unsupplied formal is (`callM`).
              if knot.positioned && !(specialArgs ? config) then
                if request ? instance then
                  {
                    lib = instance;
                    _class = class;
                    _prefix = prefix;
                    options = moduleOwn.serve prefix result.optionDefs.moduleOwn (
                      serveOptions sitesAt prefix result.provenance result.optionDefs.defs result.optionDefs.values
                        result.options
                    );
                    # Modules see the `_module`-bearing view so `config._module.args` resolves (nixpkgs
                    # parity); the returned `result.config` stays `_module`-free.
                    config = result.moduleConfig;
                    inherit specialArgs;
                    name =
                      if allOptions ? _module then
                        moduleArgs.name or (throw "gen-merge: module argument `name' is not defined")
                      else
                        positionNameOf prefix moduleArgs pushed;
                  }
                else if !(engine ? lib) then
                  {
                    _class = class;
                    _prefix = prefix;
                    options = moduleOwn.serve prefix result.optionDefs.moduleOwn (
                      serveOptions sitesAt prefix result.provenance result.optionDefs.defs result.optionDefs.values
                        result.options
                    );
                    # Modules see the `_module`-bearing view so `config._module.args` resolves (nixpkgs
                    # parity); the returned `result.config` stays `_module`-free.
                    config = result.moduleConfig;
                    inherit specialArgs;
                    name =
                      if allOptions ? _module then
                        moduleArgs.name or (throw "gen-merge: module argument `name' is not defined")
                      else
                        positionNameOf prefix moduleArgs pushed;
                  }
                else
                  {
                    inherit lib;
                    _class = class;
                    _prefix = prefix;
                    options = moduleOwn.serve prefix result.optionDefs.moduleOwn (
                      serveOptions sitesAt prefix result.provenance result.optionDefs.defs result.optionDefs.values
                        result.options
                    );
                    # Modules see the `_module`-bearing view so `config._module.args` resolves (nixpkgs
                    # parity); the returned `result.config` stays `_module`-free.
                    config = result.moduleConfig;
                    inherit specialArgs;
                    name =
                      if allOptions ? _module then
                        moduleArgs.name or (throw "gen-merge: module argument `name' is not defined")
                      else
                        positionNameOf prefix moduleArgs pushed;
                  }
              else if request ? instance then
                {
                  lib = instance;
                  _class = class;
                  _prefix = prefix;
                  options = moduleOwn.serve prefix result.optionDefs.moduleOwn (
                    serveOptions sitesAt prefix result.provenance result.optionDefs.defs result.optionDefs.values
                      result.options
                  );
                  config = result.moduleConfig;
                  inherit specialArgs;
                }
              else if !(engine ? lib) then
                {
                  _class = class;
                  _prefix = prefix;
                  options = moduleOwn.serve prefix result.optionDefs.moduleOwn (
                    serveOptions sitesAt prefix result.provenance result.optionDefs.defs result.optionDefs.values
                      result.options
                  );
                  config = result.moduleConfig;
                  inherit specialArgs;
                }
              else
                {
                  inherit lib;
                  _class = class;
                  _prefix = prefix;
                  options = moduleOwn.serve prefix result.optionDefs.moduleOwn (
                    serveOptions sitesAt prefix result.provenance result.optionDefs.defs result.optionDefs.values
                      result.options
                  );
                  config = result.moduleConfig;
                  inherit specialArgs;
                }
            )
            // specialArgs;

          # Apply a module by its declared formals, sourcing each from baseArgs then the dynamic
          # module-args set. Using `functionArgs` (static) is what breaks the spine cycle.
          # A path leaf (`./foo.nix`) — or a path inside another module's `imports` — is `import`ed
          # (nixpkgs imports path modules), so a consumer can load a module tree from
          # `(import-tree ./dir).files`, a BARE PATH LIST. A file and a function are one arm: it normalizes
          # the module function (a file's value, else the module), applies it by the ONE served set below,
          # and on the stock surface decorates a file's lambda with nixpkgs' frame. A file whose value is not
          # a lambda re-enters `callM`, which is self-recursive.
          callM =
            m:
            # One arm for a module that is applied: a path or a string naming an absolute path (tested first, as
            # before; the string test runs only for a value that is neither a function nor an attribute set), a
            # lambda, or a functor record whose functor yields a function. A value that is none of these and not an
            # attribute set is refused where the attribute-set test reads it, so the test is made once and the
            # else-arm below holds attribute sets only.
            if
              builtins.isPath m
              || isFunction m
              || m ? __functor && isFunction m.__functor && isFunction (m.__functor m)
              || !(isAttrs m) && (isPathString m || notAModule m)
            then
              let
                # The module function is read in place at each use, with no binding for it: a file's value (`import`
                # is cached), else the module itself. In this arm a value that is neither a function nor an attribute
                # set names a file.
                formals =
                  if isFunction m then
                    functionArgs m
                  else if isAttrs m then
                    m.__functionArgs or (functionArgs (m.__functor m))
                  else
                    functionArgs (import m);
              in
              # a file whose value is not a lambda (a record, a functor record, a further path) is `callM`'s as it stands
              if !(isFunction m || isAttrs m) && !(isFunction (import m)) then
                callM (import m)
              else
                (
                  # nixpkgs' `applyModuleArgs` frame, on the stock surface only, for a lambda loaded from a file: each
                  # formal it reads is evaluated under "while evaluating the module argument `<name>' in \"<file>\":",
                  # so an abort there carries nixpkgs' frame. Every other application takes the served set as it is.
                  if (knot.stock or false) && !(isFunction m || isAttrs m) then
                    args:
                    let
                      configHint = "if you get an infinite recursion here, you probably reference `config` in `imports`. If you are trying to achieve a conditional import behavior dependent on `config`, consider importing unconditionally, and using `mkEnableOption` and `mkIf` to control its effect.";
                    in
                    (import m) (
                      args
                      // mapAttrs (
                        name: v:
                        builtins.addErrorContext "while evaluating the module argument `${name}' in \"${toString m}\":" (
                          # nixpkgs' two further contexts: an argument no caller supplies is `_module.args`'s, read
                          # through `config`, and `config` carries the imports hint
                          if name == "config" then
                            builtins.addErrorContext configHint v
                          else if baseArgs ? ${name} then
                            v
                          else
                            builtins.addErrorContext "noting that argument `${name}` is not externally provided, so querying `_module.args` instead, requiring `config`" (
                              builtins.addErrorContext configHint v
                            )
                        )
                      ) (builtins.intersectAttrs formals args)
                    )
                  else if isFunction m || isAttrs m then
                    m
                  else
                    import m
                )
                  (
                    # Every formal in `baseArgs` (`{ options, ... }`): the served set `// baseArgs` IS
                    # `baseArgs`, key for key and slot for slot, so it is passed as it stands, without building
                    # the served set or the `//` — one attrset pair per application that the hub perf-bench's
                    # schemaHosts and entityMatch alloc rows priced. The other branch's served set is spelled
                    # at its one use, so an elided application binds no slot for it. The choice is this one
                    # application's argument, a thunk: 1 thunk and 16 B per application against passing the bare
                    # variable, read by those rows' thunk axis and by `elided-application-cost`. A second,
                    # undecorated application for this case passes the variable, but tests the formals again on
                    # every served application, which costs more bytes than it saves on a NixOS evaluation.
                    # a lambda's formals are booleans, so the served test is one set comparison over two variables, with no
                    # thunk for a predicate or a name list; a functor record's stated `__functionArgs` keeps the per-name test
                    if
                      (
                        if isAttrs m then
                          all (name: baseArgs ? ${name}) (attrNames formals)
                        else
                          formals == builtins.intersectAttrs baseArgs formals
                      )
                    then
                      baseArgs
                    else
                      # `baseArgs` is the RIGHT operand, so a formal it holds (specialArgs, `config`,
                      # `options`, `_prefix`) binds to `baseArgs`' OWN attribute: every module sees one value
                      # slot and `==` answers alike on the three evaluators (see `slotsDiffer`). This
                      # departs from nixpkgs' `applyModuleArgs`, which copies every formal: `[ fa ] == box`
                      # reads true on every evaluator here. The answer is `baseArgs // served //
                      # intersectAttrs formals baseArgs` with the middle set elided, at no thunk and no
                      # allocation beyond the one `//` every application already paid; the three-operand
                      # spelling allocates the intersection per application and reds the hub perf-bench's
                      # entityMatch alloc rows, and a `removeAttrs formals names` operand reds its kindMatch
                      # thunk rows. A `_module.args` formal stays a per-application copy (a priced residue,
                      # README "Known byte-mode boundaries").
                      mapAttrs (
                        name: _:
                        baseArgs.${name} or ((
                          # nixpkgs looks an unsupplied formal up in the argument set's `config`, so a caller's
                          # `specialArgs.config` is the one read, never this evaluation's. `lib` is nixpkgs' base
                          # argument, never looked up there: an engine built with none keeps its own route.
                          if specialArgs ? config && name != "lib" then
                            specialArgs.config._module.args or { }
                          else if name == "extendModules" || name == "moduleType" then
                            result.moduleConfig._module.args
                          else
                            result.moduleArgs
                        ).${name} or (
                          # A resolution level's evaluation (`knot.level`) runs at its root's declaration time, so a miss there is a
                          # declaration-time miss and says so, from this lookup: the argument is unavailable in this declaration
                          # context, with the remedy the lookup's own route names (a no-lib engine's `lib`, the caller's
                          # `specialArgs.config`, or neither `specialArgs' nor `_module.args'). At value time it is the plain one
                          if knot ? level then
                            throw "gen-merge: a module read the module argument `${name}' while its own declarations were being folded, and `${name}' is not available in this declaration context. ${
                              if name == "lib" && !(request ? instance) && !(engine ? lib) then
                                "This engine was instantiated without a `lib', so it serves none: pass `lib' through `specialArgs'"
                              else if specialArgs ? config && name != "lib" then
                                "Under the caller's `specialArgs.config' it is looked up in that set's `_module.args', which does not define it: define it there, or pass `${name}' through `specialArgs'"
                              else
                                "Neither its `specialArgs' nor any module's `_module.args' defines it: define it, or pass `${name}' through `specialArgs'"
                            }"
                          else
                            throw "gen-merge: module argument `${name}' is not defined"
                        )
                        )
                      ) formals
                      // baseArgs
                  )
            # an attribute set (the condition refused every other value): a functor record re-enters with its
            # functor's value, any other is the module itself
            else if m ? __functor then
              callM (m.__functor m)
            else
              m;

          # THE GUARD IS INTERPOSED HERE, and the position is the whole of its reach: every field
          # this engine publishes is derived from `flat`, so no path into the result can get past
          # the declaration guard. Hanging it on `allOptions` alone is NOT enough and that is
          # measured rather than reasoned — the VALUE path reaches `flat`'s own `imports` expansion
          # before it reaches `allOptions`, so an `imports` reading `config` recursed uncatchably
          # while the guard sat unforced one binding away.
          #
          # `flat` IS the tree's module collection (`moduleClosure`), in closure order: the fold below
          # reads it, and the minted `modules` family pairs it with the identity-keyed closure after
          # `alignedGraph` has checked every node.
          flat =
            # the stock surface's open set: no guard collected, so the body collects and runs the module
            # syntax checks the guard would have (its declarationGuard is `{ }`, so it holds no closure)
            if (knot.stock or false) && !(declarationGuard ? flat) then
              # `!= null` reads the checked entry in place, where `isAttrs` would take it as an argument thunk
              (f: builtins.seq (all (e: moduleSyntaxChecked e != null) f) f) (
                if class == null then
                  moduleClosure specialArgs callM root modList
                else
                  let
                    f = moduleClosureWith class specialArgs callM root modList;
                  in
                  builtins.seq (all (removal.classOk class) f) f
              )
            else if class == null then
              (
                if declarationGuard ? flat then
                  declarationGuard.flat
                else if (declarationGuard.closure or null) != null then
                  builtins.seq declarationGuard (removal.closure specialArgs null callM root modList declarationGuard)
                else
                  builtins.seq declarationGuard (moduleClosure specialArgs callM root modList)
              )
            else
              let
                f =
                  if declarationGuard ? flat then
                    declarationGuard.flat
                  else if (declarationGuard.closure or null) != null then
                    builtins.seq declarationGuard (
                      removal.closure specialArgs class callM root modList declarationGuard
                    )
                  else
                    builtins.seq declarationGuard (moduleClosureWith class specialArgs callM root modList);
              in
              # nixpkgs' `checkModule` over the collection; a removed or losing module is checked where
              # the guard collects (`removal.walk.checked`)
              builtins.seq (all (removal.classOk class) f) f;

          # Option DECLARATIONS merge across modules into a nested TREE (nixpkgs mergeOptionDecls):
          # a second module's `options.a.b.d` recurses beside the first's `options.a.b.c` instead of
          # `//`-clobbering the `a.b` group. A RE-DECLARED leaf goes to `redeclareDecl` — the type
          # algebra answers, the non-type fields keep their ordered bias, and what the bias shadowed
          # stays reachable. gen-schema's ref-binding `apply`-override modules carry no `type` of
          # their own, so the algebra never reaches them. One-level before; a tree now, so
          # `options.a.b.c = mkOption {…}` composes den-shaped configs (`options.den.*`).
          #
          # `declEntries` carries the provenance the tree walk itself cannot see: each module's own
          # options root beside the file that declared it and its POSITION in the fold. It is read
          # through `sitesAt` — at every redeclaration step where both declarations carry a type
          # (the declared-type list decides the type), on a refusal, and when a shadow record's
          # `file` is read. The position is what a shadow record needs to name its
          # contributor; the fold therefore hands each step its own index rather than one shared
          # rule. The locs the walk hands over are PREFIXED (the fold's `loc` IS `prefix`) while
          # these trees are not, hence the `drop`.
          #
          # ★ THE SHAPE HERE IS `declarationStratum`'s, over the VALUE stratum's arguments, and the
          # guard above is what makes the two agree on everything a declaration is: the key set and
          # the imports expansion. Where they could differ is a descriptor field, which may hold a
          # stratum-2 value (its `default`, `apply`, or a `type` read from a module argument), and
          # that difference is the point.
          declEntries =
            if declarationGuard ? flat then declarationGuard.declEntries else prelude.imap0 declEntry flat;
          sitesAt =
            if declarationGuard ? flat then
              declarationGuard.sitesAt
            else
              declaringSitesAt (length prefix) declEntries;
          # ONE door for the whole engine: every downstream reader (`mergeTree`'s
          # `declaredPairs`, `declLeafEntries`, `moduleDefFootprint`, `declaringSitesAt`) consumes
          # `allOptions` or a value traced back to it, so guarding the producer here covers all
          # five tags at any nesting depth on both the `.options` and `.config` planes.
          # THE RESOLUTION LEVELS. A node the staged passes left unresolved (`pending`) reads this
          # evaluation at declaration time. Level 0 serves no such node. Level l is this evaluation with every node
          # decided below l as served read off its own fixpoint, and every other one raising its refusal. A node is
          # decided at the first level its declaration, read there, answers without a throw: served if it states no
          # type gen constructs (`interface.foreignValueMeta.own` on its own top constructor: a node declared against nixpkgs'
          # grammar), refused otherwise. Decisions only accrue, so the levels stop changing within one level per
          # pending node, and this evaluation is the level above them all. A read that reaches its own node meets
          # that node's refusal at the level it is tried at, and every level below was forced first (`found`), so a
          # cycle refuses by name at a constant depth whatever frames it holds; an acyclic chain of n such reads is
          # decided in n levels. A served node is read off this evaluation itself, so its reads diverge exactly where
          # nixpkgs' do.
          # `levels.raw` is this evaluation's declaration tree as folded; `levels.slots` are its pending nodes' slots, which
          # `allOptions` and the spine sites both splice, so a read through either reaches the same thunk
          levels =
            let
              raw = mergeOptionDeclTrees (redeclareDecl sitesAt) prefix (builtins.catAttrs "options" declEntries);
              n = length declarationGuard.pending;
              # served k i: whether pending node i resolves at level k or below
              served =
                knot.served or (
                  let
                    # level l's evaluation (l = 1 .. n), driven as an inner knot on the root's guard, and its own
                    # declaration tree, read as that evaluation's `levels.raw`: the guard is an open set's (it holds
                    # `pending`, never `flat`), so the inner evaluation folds the same entries and sites this level would
                    steps = builtins.genList (
                      l:
                      let
                        below = driveKnot (
                          evalModuleTreeWith
                            (
                              knot
                              // {
                                inner = true;
                                mints = false;
                                level = l + 1;
                                guard = declarationGuard;
                                served = at;
                              }
                            )
                            carried
                            inherited
                            {
                              inherit
                                modules
                                specialArgs
                                check
                                prefix
                                coreShortCircuit
                                class
                                root
                                ;
                            }
                        );
                      in
                      below._levels.raw
                    ) n;
                    # tried.l.i: node i read in level l's evaluation, under `tryEval`, for whether it states a type gen
                    # constructs; row 0 is never read
                    tried = builtins.genList (
                      l:
                      builtins.genList (
                        i:
                        builtins.tryEval (
                          declarationGuard.own (
                            getAttrByPath (builtins.elemAt declarationGuard.pending i).path (builtins.elemAt steps (l - 1))
                          )
                        )
                      ) n
                    ) (n + 1);
                    # found.l.i: `null` while node i answers at no level 1 .. l, else whether it states a type gen
                    # constructs at the first level it answers at, which decides it. Entry l reads entry m (l with its
                    # lowest set bit cleared) and then tries levels m+1 .. l in order (`genericClosure`, which holds no
                    # frame per step), stopping at the first that answers: an entry's first forcing holds a frame per set
                    # bit of l, never one per level, and costs the levels it tries
                    found = builtins.genList (
                      l:
                      builtins.genList (
                        i:
                        let
                          m = l - builtins.bitAnd l (0 - l);
                          d = builtins.elemAt (builtins.elemAt found m) i;
                          c = builtins.genericClosure {
                            startSet = [ { key = m + 1; } ];
                            operator =
                              x:
                              if x.key == l || (builtins.elemAt (builtins.elemAt tried x.key) i).success then
                                [ ]
                              else
                                [ { key = x.key + 1; } ];
                          };
                          w = builtins.elemAt (builtins.elemAt tried (builtins.elemAt c (length c - 1)).key) i;
                        in
                        if l == 0 then
                          null
                        else if d != null then
                          d
                        else if w.success then
                          w.value
                        else
                          null
                      ) n
                    ) (n + 1);
                    at = k: i: builtins.elemAt (builtins.elemAt found k) i == false;
                    # THE SCHEDULE. Where nixpkgs' fold forces a declaration whatever is read, the levels force its
                    # decision first, bottom-up, so a level reads it already forced and a chain of such reads recurses
                    # inside one level's evaluation, as in nixpkgs' fold, and not through the levels below. That is the
                    # root's own declarations under the unmatched check (`_orphanCheck`'s arm: `_module.check`, no
                    # freeform, a definition at the root), in key order, the check's. Level l + 1 first reads each such
                    # node it serves, then decides the rest. The walk only orders forcing: `found` is exact at every
                    # level, so where it stops (the first level that decides none of them) moves no value. Every other
                    # pending node is decided when a read reaches it, as nixpkgs forces it
                    eager =
                      if
                        (declaredConfig._module or { }).check or (check == null || check)
                        && freeform == null
                        && realized.rawDefs != [ ]
                      then
                        filter (i: tail (builtins.elemAt declarationGuard.pending i).path == [ ]) (
                          builtins.genList (i: i) n
                        )
                      else
                        [ ];
                    top = builtins.genericClosure {
                      startSet = [ { key = 0; } ];
                      operator =
                        x:
                        let
                          l = x.key;
                          primed = foldl' (
                            acc: i: if at l i then builtins.seq (builtins.elemAt (builtins.elemAt tried (l + 1)) i) acc else acc
                          ) null eager;
                          now = map (i: builtins.elemAt (builtins.elemAt found (l + 1)) i) eager;
                        in
                        if
                          l == n
                          || builtins.seq primed (
                            builtins.deepSeq now (now == map (i: builtins.elemAt (builtins.elemAt found l) i) eager)
                          )
                        then
                          [ ]
                        else
                          [ { key = l + 1; } ];
                    };
                  in
                  # a level's evaluation reads `found` as it stands (`at`); the root runs the schedule first.
                  # THE ROOT RE-RAISES before it refuses a node no level answered (`found` still `null` at its own level, so
                  # every level up to the top one tried it and caught a throw). It is read again in the top level's
                  # evaluation, outside `tryEval`: the read that level tried, so it replays a throw that `tryEval` caught and
                  # can raise nothing uncatchable. There every read of a node unserved below it raises that node's refusal
                  # and no read reaches an in-flight value, so the read cannot recurse; it raises the first throw on the
                  # node's own path, another node's refusal on a cycle, or a type's own throw (a failed type is not a
                  # cycle). Nothing reads a cause off a caught failure. A node decided at a level as stating a type gen
                  # constructs is not read again (no level above its deciding one tried it), and raises its own refusal
                  k: i:
                  builtins.seq top (
                    at k i
                    ||
                      builtins.elemAt (builtins.elemAt found k) i == null
                      && builtins.seq (declarationGuard.own (
                        getAttrByPath (builtins.elemAt declarationGuard.pending i).path (builtins.elemAt steps (n - 1))
                      )) false
                  )
                );
              # node i's slot: its declaration read off this evaluation where it is served here, else its refusal.
              # The node is selected from its parent group and forced by one `isAttrs`, so a chain of reads costs one
              # call frame per hop beyond the fold's own
              level = (knot.level or (n + 1)) - 1;
            in
            {
              inherit raw;
              slots = prelude.imap0 (i: y: {
                inherit (y) path;
                v =
                  let
                    parent = if tail y.path == [ ] then raw else getAttrByPath (prelude.init y.path) raw;
                    x = parent.${prelude.last y.path};
                  in
                  if served level i && (!(isAttrs x) || !(declarationGuard.own x)) then x else y.refuse;
              }) declarationGuard.pending;
            };
          allOptions =
            if declarationGuard ? pending then
              declarationGuard.spliced levels.raw levels.slots
            else if declarationGuard ? flat then
              # a closed set's guard filtered these trees already; one tree is the guard's own copy
              if length declarationGuard.trees == 1 then
                declarationGuard.options
              else
                mergeOptionDeclTrees (redeclareDecl sitesAt) prefix declarationGuard.trees
            else
              mergeOptionDeclTrees (redeclareDecl sitesAt) prefix (builtins.catAttrs "options" declEntries);

          # ── warm decision + splice context (design spec §§1-2) ─────────────────────────────────
          # EDITED entries by ORIGIN, from the engine's OWN closure (imports expansion is
          # config-dependent, so a caller count is untrusted): the closure is breadth-first, so an
          # appended module's imports interleave with the base's and are no tail of `flat`. The edited
          # nodes are the closure of the edited roots, moved to the tail `warmDecide` reads. A node
          # reached from both a base root and an edited root has no single origin, so warm is REFUSED
          # (cold fallback, reason stated). `decision` is LAZY — the eval PATH is
          # zero-cost when the knob is off: the cold path (`warmFrom == null`) never forces `decision`
          # (`warmActive` short-circuits on the null check), so no classification/footprint runs. (An
          # explicit read of `.warmDecision.modules` on a cold result DOES force classification — the
          # trace is data on demand, consistent with the `reused`/`remerged` cost note below.) Warm is
          # REFUSED (cold fallback) when the evaluation's `disabledModules` name any module, base or
          # edit (`removal.removes`): a removal moves which base nodes exist, which the footprint
          # cannot see, and the origin split reads the collection's own filtered closure
          # (`removal.closeKept`). It is also refused when an edited entry carries `disabledModules`
          # (§2 guard).
          # Warm is also REFUSED (cold fallback, reason stated) when `warmFrom` was evaluated under a
          # different effective strictness, or records none (a result from an evaluator that predates
          # `warmDecision.strict` reads `null`). Every reused leaf is `getAttrByPath` of the prior's
          # `config`, whose WHNF carries the PRIOR's `_orphanCheck`, so reuse across a change of
          # `check` would refuse where cold is a value, or admit where cold refuses (ADR-0008 item 2:
          # warm is byte-identical to cold). The key is on the admission, not per leaf, for that
          # reason, and it is read inline, here and in `reason`, since a `let` binding costs a thunk
          # per evaluation. At this, the only warm site, `strict` is `check` (`inherited` is `false`
          # at the top). A nested owner's own strictness changing underneath is covered by the
          # plane's standing premises: a dirty declaring module re-merges, and `specialArgs` are
          # unchanged between evaluations.
          origin =
            let
              baseLen = length modList - length editedModules;
              # the node keys come from the identity-keyed closure, in `flat`'s order (`moduleFamily`)
              top0 = moduleTop callM modList;
              graph0 = removal.closeKept flat (removal.rootOrder root top0.roots);
              # the refined graph is spelled at its two reads, so the split binds what it did before
              roots =
                (if length graph0 == length flat then top0 else (a3.refinedGraph root flat callM modList).top)
                .roots;
              aligned = alignedGraph "the warm origin split" flat (
                if length graph0 == length flat then graph0 else (a3.refinedGraph root flat callM modList).graph
              );
              keyAt = i: (builtins.elemAt aligned i).key;
              editKeys = map (e: e.key) (removal.closeKept flat (drop baseLen roots));
              baseKeys = listToAttrs (
                map (e: {
                  name = e.key;
                  value = true;
                }) (removal.closeKept flat (take baseLen roots))
              );
              editSet = listToAttrs (
                map (k: {
                  name = k;
                  value = true;
                }) editKeys
              );
            in
            if editedModules == [ ] then
              {
                inherit flat;
                editedCount = 0;
                collision = false;
              }
            # a list that imports nothing and shares no node keeps every module in order, so its
            # edited entries are its tail
            else if
              length flat == length modList && all (e: !(e.content ? imports || e.content ? require)) flat
            then
              {
                inherit flat;
                editedCount = length editedModules;
                collision = false;
              }
            else
              {
                flat =
                  let
                    at = prelude.imap0 (i: e: {
                      inherit e;
                      k = keyAt i;
                    }) flat;
                  in
                  map (x: x.e) (filter (x: !(editSet ? ${x.k})) at ++ filter (x: editSet ? ${x.k}) at);
                editedCount = length editKeys;
                collision = prelude.any (k: baseKeys ? ${k}) editKeys;
              };
          decision = warmDecide {
            inherit (origin) flat editedCount;
            inherit
              allOptions
              warmFrom
              ;
          };
          warmActive =
            warmFrom != null
            && !((knot.mode or null) == "projection" || (self.projection or false))
            && !(warmFrom.warmDecision.projection or false)
            && warmFrom.warmDecision.strict or null == strict
            && (warmFrom.warmDecision.__stockSurface or false) == (knot.stock or false)
            && !(removal.removes flat modList)
            && !decision.disabledRefusal
            && !origin.collision;
          warmCtx =
            if warmActive then
              {
                active = true;
                inherit (decision) isClean;
                prevConfig = warmFrom.warmDecision.uncheckedConfig;
                prevProv = warmFrom.provenance;
                prevDefs = warmFrom.optionDefs.defs;
                # The prior eval's OWN undeclared report, read by `mergeTree`'s reused leaf only when
                # the leaf's type carries `mergeDefs.reported` (see there). Its paths are absolute, the
                # frame of `mergeTree`'s `reported` channel, so the reader passes them through as is.
                prevUndeclared = warmFrom.undeclared;
                inherit mergeOption;
              }
            else
              {
                active = false;
                inherit mergeOption;
              };
          # The rich option merge (`{ value; prov }`): the realizer reads BOTH the value tree and the
          # provenance tree from one shared discharge/priority pass per declared leaf. It rides the
          # descent's context, with this node's `reader`, through which a declared option that may
          # nest reads its nested trees as this node's `nested` children;
          # `prefix` makes the option's group its path within the tree.
          #
          # On a PARTIAL knot the record's `value` is a definition again, as
          # `mergeDefsPartial`'s is: the winners' value under the priority that selected them (bare at the
          # default priority), and with no winners the monoid's identity. The declared default is one of the
          # definitions, at `mkOptionDefault`, so a default-only option is that definition. `prov`,
          # `undeclared` and `typeDefs` ride through. Selected here, with no binding of its own, so a full
          # evaluation pays nothing for it.
          mergeOption =
            (
              if knot.partial then
                mode: parent: key: optDecl: rawDefs:
                let
                  r = mergeOptionWith mode parent key optDecl rawDefs;
                  asDef =
                    r:
                    # no authored winner (every winner a lift role record: the authored minimum is the
                    # no-definition answer) is no winner: the monoid identity, beside which the lifts ride
                    if r.prov.winners == [ ] || r.prov.priority == null then
                      {
                        _type = "if";
                        condition = false;
                        content = { };
                      }
                    else if r.prov.priority == defaultPriority then
                      r.value
                    else
                      {
                        _type = "override";
                        priority = r.prov.priority;
                        content = r.value;
                      };
                  hasLift = builtins.any (d: priority.isLifted d.value) rawDefs;
                in
                r
                // {
                  value =
                    if r.prov.priority != defaultPriority && hasLift then
                      {
                        _type = "merge";
                        contents = [
                          (asDef (
                            mergeOptionWith mode parent key optDecl (
                              map (
                                d:
                                if priority.isLifted d.value then
                                  d
                                  // {
                                    value = d.value // {
                                      contents = [
                                        (builtins.head d.value.contents)
                                        (map (_: priority.liftPad) (builtins.elemAt d.value.contents 1))
                                      ];
                                    };
                                  }
                                else
                                  d
                              ) rawDefs
                            )
                          ))
                          (priority.liftedMerge false [ ] (
                            concatMap (d: if priority.isLifted d.value then builtins.elemAt d.value.contents 1 else [ ]) rawDefs
                          ))
                        ];
                      }
                    else
                      asDef r;
                }
              else
                mergeOptionWith
            )
              (
                {
                  inherit
                    coreShortCircuit
                    carried
                    strict
                    prefix
                    ;
                  reader = self;
                  inherit result sitesAt;
                }
                // (if knot.stock or false then { stock = true; } else { })
              );
          # Reuse the WHOLE prev freeform layer iff the coarse flag holds (§2, soundness-forced: a
          # single edited freeformType flips every freeform loc). Else re-merge cold. Byte-identical
          # either way when the flag holds; the flag exists to keep the SKIP sound.
          reuseFreeform = warmActive && decision.reuseAllFreeform;

          # Config attrsets (shorthand-aware), config-root properties pushed to keys. Every config
          # read forces this for every entry, so it is where the module-syntax refusals fire.
          pushed = map pushedEntry flat;

          # `_module.args` merges as nixpkgs' `lazyAttrsOf raw`: each module's `_module` and `args`
          # are pushed down a level at a time (so `mkIf`/`mkMerge`/`mkOverride` around them
          # distribute as on any option path), each argument's defs are discharged and
          # priority-filtered, and MORE THAN ONE WINNER REFUSES BY NAME, naming the argument and every
          # winning file in fold order. Identical values refuse too: `raw` merges with
          # `mergeOneOption`, which compares nothing. Different argument names are a union. A
          # last-wins `recursiveUpdate` fold stood here, and the winner of a same-name pair was
          # whichever module came last. Lazy per argument: a value is forced only when it is read.
          #
          # IT IS NOT THE FREEFORM FEEDER: `freeformType` is collected PER MODULE
          # (`moduleFreeformEntries`), so N contributions reach `filterOverrides` as N defs.
          #
          # Where a module declares `options._module`, a re-declared `_module.args`' `apply` maps the
          # merged set, `name` included, as nixpkgs' does (`moduleOwnArgs`). The test is inline, so a
          # tree that declares no `options._module` allocates nothing for it.
          moduleArgs =
            if allOptions ? _module then
              moduleOwnArgs knot.positioned prefix (moduleOwnSites sitesAt prefix allOptions null "args") pushed
            else
              builtins.zipAttrsWith mergeModuleArg (moduleArgSetsOf prefix pushed);
          # freeformType is priority-resolved (nixpkgs treats it as an option): a top-level
          # `freeformType` (bare, prio 100) beats a `_module.freeformType = mkDefault …` (prio 1000)
          # — this is how strict.nix's throw-on-unknown default yields to a kind's own freeform.
          #
          # ★ THE WINNERS ARE MERGED THROUGH THE TYPE ALGEBRA, NEVER SELECTED. `filterOverrides`
          # keeps every def of minimum priority-number and its contract says they are "all kept and
          # merged downstream"; taking `last` of them was the whole of the downstream, so two
          # equal-priority contributions destroyed one declaration with no diagnostic on any channel
          # — not `config`, not `provenance`, not `freeformProv`, not `undeclared`. This is the
          # DEFINITION-side twin of `redeclareDecl`: both read the declared-type list through
          # `mergeDeclaredTypes`, bracketed as nixpkgs' `types.optionType.merge` brackets it (the
          # last winner decides against each earlier one), and turn a refusal into a named one; the
          # two planes give one list one answer. A merge that succeeds displaces nothing, so
          # there is no `overridden` analogue here and none is wanted.
          #
          # The refusal names EVERY contributing file in fold order, undeduplicated — the same
          # convention `declaringSitesAt` gives the declaration plane, and for the same reason: the
          # pair holding the refusal is not the set of modules the author has to reconcile.
          # The refusing pair is the first step that refuses, which under the bracketing is the
          # LAST two contributions first; a relation-worded reason names the deciding (later) type
          # first, and only the null-reason fallback reads in authored order — the same text rule
          # as `redeclareDecl`, by construction, since both report `declaredRefusalText`.
          #
          # The one-winner path attempts no merge: it keeps its current cost and its current type
          # IDENTITY, which is what `strict.nix`'s throw-on-unknown default depends on.
          # The freeform declarations by KEY, value unforced: the candidates below, and the
          # `nested` product's test for a freeform group, which must not force a type.
          freeformDeclared =
            map topFreeformEntry (filter hasTopFreeform flat) ++ concatMap moduleFreeformEntries pushed;
          freeform =
            if allOptions ? _module then
              moduleOwnApply (moduleOwnSites sitesAt prefix allOptions null "freeformType") (
                resolvedFreeform freeformDeclared
              )
            else
              resolvedFreeform freeformDeclared;

          # Definition order is REVERSE flattened-module order — byte-identical to nixpkgs, which
          # collects defs last-module-first (observable in list-typed options: `[a] [b] [c]` merges
          # to `[c b a]`; verified against `lib.evalModules`). Order-independent for scalars
          # (equal-priority ⇒ conflict) and attrsets (`//`), load-bearing only for lists. One reverse
          # here; the per-level descent preserves it (nixpkgs `reverseList` once, then `zipAttrs`).
          pushedRev = reverse pushed;

          # The realizer's def stream: each module's pushed-down config, REVERSED, read through
          # `moduleDefOf` (inlined behind the presence test, so a module with no `_module` pays
          # nothing): the engine's own `_module` keys are taken out, the rest stay config. The
          # `modIndex` (position in reverse-module order) rides each def so the root freeform can
          # coalesce unmatched keys back into one wide def per originating module.
          # `imap0` spelled out: each field reads its module in place, so no element thunk is bound per module
          # defsByKey matches these three fields exactly, including on the appended check definition.
          topDefs = prelude.genList (i: {
            file = (builtins.elemAt pushedRev i)._file;
            modIndex = i;
            value =
              if (builtins.elemAt pushedRev i).attrs ? _module then
                let
                  p = builtins.elemAt pushedRev i;
                in
                moduleRest p._file p.attrs (pushDownProperties p.attrs._module)
              else
                (builtins.elemAt pushedRev i).attrs;
          }) (length pushedRev);

          # Realize config against the option-decl TREE, one path at a time (nixpkgs mergeModules'):
          # a declared LEAF merges via `mergeOption` (the existing per-option behaviour); a declared
          # GROUP recurses; a config key with NO matching declaration is an UNMATCHED def, bubbled up
          # with its FULL (relative) path so the ROOT freeform can absorb it or the orphan check can
          # throw. nixpkgs is strict PER LEVEL, not only at the root — an undeclared key under an
          # intermediate group throws too (a naive recursion that dropped it would diverge). `loc` is
          # RELATIVE to `prefix`; a leaf's absolute option location is `prefix ++ loc ++ [ k ]`, while
          # unmatched paths stay relative (the root reshapes them against `prefix` via `setAttrByPath`).
          # rawDefs carries file, modIndex and value. Root values are already pushed. Child values
          # can still carry properties. The arguments are root, parent, spine, opts and rawDefs.
          # `spine` is this level of a type-free fold of the SAME
          # declarations `opts` folds (`spineRedeclare`: the later operand, no type merged): at the root, a
          # record whose `options` it is; below, the spine group at `loc`. Leafness is read off it, so a
          # redeclared leaf's merged record, whose type merge may refuse, is forced only by the read that
          # reaches it (nixpkgs' `mergeOptionDecls`). The warm-splice context is `warmCtx`
          # `{ active; isClean; prevConfig; prevProv }` (or `{ active = false; }`). At a declared LEAF
          # whose ABSOLUTE loc
          # gen-memo's `isClean` ADMITS (ADR-0008 item 2 — the incremental plane's DECISION over the
          # contribution-relation FACT `warmDecide` computes), warm SPLICES `getAttrByPath` of prev's
          # `config`/`provenance` — lazy attrpath selection, never forcing the reused thunk (spec §2).
          # SPLICE AT LEAVES ONLY: `prev.config`
          # is `recursiveUpdate freeform declared`, so a whole untyped-GROUP splice would capture stale
          # freeform descendants when the freeform plane re-merges; at an `isOptLeaf` loc the prev value is
          # declared-only (freeform never wins a declared leaf), so leaf-granularity splicing is sound —
          # untyped declared groups recurse and splice THEIR leaves.
          # Keep the root flag separate so testing it never forces the suspended parent.
          # Each group suspends [relative path, cursor]. Inspecting the spine must force neither.
          descend = mergeTree false;
          mergeTree =
            root: parent: spine: opts: rawDefs:
            let
              # Push config-node properties down one level (nixpkgs pushes at EACH descent, so a nested
              # `a.b = mkIf c { … }' distributes into `b's keys), yielding plain attrsets per module.
              # `modIndex` (the originating module instance, threaded from `topDefs`) rides every def so
              # unmatched keys can be coalesced per module at the root — see `coalesceUnmatched`.
              # topDefs already holds the lazy pushed root after moduleRest.
              # A descent gets fresh properties and still pushes them here.
              pushed =
                if root then
                  rawDefs
                else
                  map (
                    {
                      file,
                      value,
                      modIndex,
                      ...
                    }:
                    {
                      inherit file modIndex;
                      value = if value ? _type then pushDownProperties value else value;
                    }
                  ) rawDefs;
              # The DECLARED keys' definitions, grouped once per level (nixpkgs `mergeModules'`'s
              # `pushedDownDefinitionsByName`), so each key is answered by a lookup rather than a scan of
              # `pushed`. Only the declared keys are grouped (`intersectAttrs opts`): the undeclared ones
              # are grouped by `unmatched` into their own records, so no definition is recorded twice.
              # Each list keeps `pushed`'s order, the module-union order the merge reads.
              # A definition here is a tree of definitions, so one that is not an attrset once pushed
              # (`config = mkIf c true`, `group = 5` at a declared group) is refused by name, catchable,
              # as nixpkgs' `mergeModules'` refuses it (`checkedConfigs`). The refusal is raised here,
              # and the other reader of `pushed` (the undeclared-key test below) forces this grouping
              # where it meets one, so whichever a read forces first refuses alike.
              defsByKey = builtins.zipAttrsWith (_: vs: vs) (
                map (
                  {
                    value,
                    file,
                    modIndex,
                  }:
                  if { } == value then
                    builtins.seq opts value
                  else if isAttrs value then
                    mapAttrs (_: value: {
                      inherit file modIndex value;
                    }) (builtins.intersectAttrs opts value)
                  else
                    throw "gen-merge: module `${file}' defines ${
                      if prefix ++ (if parent == null then [ ] else builtins.head parent) == [ ] then
                        "its configuration"
                      else
                        "the option group `${
                          showOption (prefix ++ (if parent == null then [ ] else builtins.head parent))
                        }'"
                    } as a value of type `${builtins.typeOf value}', not an attribute set of definitions; a property there (mkIf, mkMerge, mkOverride) wraps an attribute set, and a plain value defines only a declared option"
                ) pushed
              );

              # Share the partial application across siblings without constructing a reader.
              mergeHere = warmCtx.mergeOption parent;
              # Each declared name yields BOTH its merged value and its provenance sub-tree from one
              # descent, as a pair `{ name; m; group? }` carrying the merge record whole: a declared LEAF →
              # `m` = the rich option merge `{ value; prov; undeclared }` (prov = the record); a declared
              # GROUP → `m` = the recursive subtree `{ value; prov; unmatched; reported }` (prov = the
              # sub-tree), marked `group = true`. The pair projects nothing; every reader below projects
              # through `x.m`. Both trees are assembled at this level by the SAME `listToAttrs` pattern, so
              # provenance mirrors config's loc structure attribute-for-attribute.
              # `o` is the declaration `mapAttrs` hands each key, the value `opts.${k}` would select again, so it is
              # passed as it stands rather than re-selected into an argument thunk per declared key
              declaredPairs = mapAttrs (
                k: o:
                # Leafness is a fact of the DECLARATIONS (stratum 1), read off the spine, so a redeclared
                # leaf's merged record (whose type merge may refuse) is forced only by the read that reaches
                # it, as nixpkgs' `mergeOptionDecls` is. A key the spine does not hold (the engine's own
                # `_module` keys) is decided off the merged tree.
                # isOptLeaf inlined, per key: its argument would be a thunk, and so would `isAttrs`'s. A
                # non-attrset's `._type or null` is null on every evaluator (`test-leaf-test-on-non-attrsets`).
                if (spine.${k} or opts.${k})._type or null == "option" then
                  # A root `_module` leaf never splices: prev's returned `config` is `_module`-free. `lk` and
                  # `abs` are bound on the warm path only, where the decision and the splice share them; a
                  # cold merge binds nothing per key (nixpkgs b59a585).
                  if warmCtx.active then
                    let
                      lk = (if parent == null then [ ] else builtins.head parent) ++ [ k ];
                      abs = prefix ++ lk;
                    in
                    if head lk != "_module" && warmCtx.isClean (builtins.toJSON lk) then
                      # REUSABLE — gen-memo admits this location as clean: splice prev's leaf value + provenance record
                      # (the same memoized thunks). `getAttrByPath` is lazy: an unforced prev leaf stays
                      # unforced, a forced one is free. Byte-identical to the cold merge by the §2 predicate
                      # (both the decl set and the def set at this loc come only from CLEAN modules).
                      # The decision and both splices take the RELATIVE `lk`: the footprint `isClean` decides
                      # over (`declLeafPaths`/`moduleDefFootprint`) and prev's `config`/`provenance` are all
                      # rooted at `[ ]` whatever the `prefix`. `abs` names nothing in them.
                      {
                        name = k;
                        m = {
                          value = getAttrByPath lk warmCtx.prevConfig;
                          prov = getAttrByPath lk warmCtx.prevProv;
                          typeDefs = getAttrByPath lk warmCtx.prevDefs;
                          # The reused leaf's findings are the PRIOR eval's report records at and below `abs`,
                          # passed through unchanged: both are in the absolute frame. The same §2 predicate
                          # (decls and defs here come only from clean modules) makes that report the cold
                          # merge's, so reuse survives and nothing is re-merged. The prior report holds entries
                          # at or below `abs` only from this leaf's own channel (an undeclared key elsewhere is
                          # captured above a declared leaf, never below one). Read only through the walk's
                          # declaration guard below, like the cold record's `undeclared`.
                          undeclared =
                            let
                              n = length abs;
                            in
                            filter (u: length u.path >= n && take n u.path == abs) warmCtx.prevUndeclared;
                        };
                      }
                    else
                      {
                        name = k;
                        m = mergeHere k o (defsByKey.${k} or [ ]);
                      }
                  else
                    {
                      name = k;
                      m = mergeHere k o (defsByKey.${k} or [ ]);
                    }
                else if
                  (spine.${k} or opts.${k}) ? _type
                  || (
                    (spine.${k} or opts.${k}) ? type
                    && (spine.${k} or opts.${k}) ? outPath
                    && (spine.${k} or opts.${k}).type == "derivation"
                  )
                then
                  {
                    name = k;
                    group = true;
                    m = {
                      # Declared values win over freeform values. A raw declaration must never win as data.
                      value = throw (
                        let
                          loc = prefix ++ (if parent == null then [ ] else builtins.head parent) ++ [ k ];
                          v = spine.${k} or o;
                          tag = declPlaneMisuseTag v;
                        in
                        if tag != null then
                          declPlaneMisuseMessage loc v tag
                        else
                          "gen-merge: expected an option declaration at `${showOption loc}'; move the value under `config' or declare an option with `mkOption'"
                      );
                      prov = { };
                      typeDefs = { };
                      unmatched = map (d: {
                        inherit (d) file modIndex value;
                        path = (if parent == null then [ ] else builtins.head parent) ++ [ k ];
                      }) (defsByKey.${k} or [ ]);
                      reported = [ ];
                    };
                  }
                else
                  {
                    name = k;
                    group = true;
                    m = descend [
                      ((if parent == null then [ ] else builtins.head parent) ++ [ k ])
                      ((if parent == null then scope.ntaCursor self "nested" else builtins.elemAt parent 1) k)
                    ] (spine.${k} or { }) o (defsByKey.${k} or [ ]);
                  }
              ) opts;

            in
            {
              # each value is the bare selection, never a call, so a chain of value reads holds no frame per hop
              # beyond the merge's own (a `mapAttrs` lambda here costs one call per hop under `max-call-depth`)
              # Only the native root shares its key list with positions. Keep
              # stock first so it never reads parent or allocates a key cache.
              value =
                if !(knot.stock or false) && parent == null then
                  attrNames opts
                else
                  listToAttrs (
                    map (k: {
                      name = k;
                      value = declaredPairs.${k}.m.value;
                    }) (attrNames opts)
                  );
              prov = mapAttrs (_: x: x.m.prov) declaredPairs;
              typeDefs = mapAttrs (_: x: x.m.typeDefs) declaredPairs;
              # TWO CHANNELS, ONE PER KIND OF RECORD, each in exactly one frame.
              # `unmatched` holds DEFINITIONS this level must dispose of, `{ file; modIndex; path; value; }`
              # with paths RELATIVE to `prefix`: this level's own and a group's. A leaf contributes none.
              # `reported` holds FINDINGS a nested tree already settled, `{ path; file; }` with paths
              # ABSOLUTE (the nested eval ran at `prefix = abs`). A finding carries no `modIndex` (it indexes
              # the PARENT's `topDefs`, and the finding came from the nested tree's modules) and no `value`
              # (so reading the report forces no nested definition value), so no definition-kind reader
              # (`coalesceUnmatched`, `freeformProvCold`) may ever meet one, and none can.
              #
              # A leaf's findings are decided from the DECLARATION, `opts.<k> ? type.mergeDefs.reported`,
              # and only where this evaluation's report is `carried`. Without one, a nested tree's leaf
              # folds strictly (`mergeOptionWith`'s `mode.carried`), refusing its own level's findings
              # when that level is read, so a cold leaf's `undeclared` is `[ ]` already, and a
              # warm-reused leaf's is only because an unreported eval is a nested one, which is always
              # cold. The guard states that here, where the walk decides, rather than borrowing it. Decided
              # inside this walk: every ordinary leaf type contributes `[ ]` without its merge record being
              # touched, so no definition is forced to learn it. One reader walks `reported`'s spine, the
              # `undeclared` report (no refusal reads it; see `_orphanCheck`), and a walk that read
              # `x.m.undeclared` for every leaf would force EVERY leaf's merge through it — against this engine's own
              # contract ("undefined+no-default throws only on access"). The decision lives here, and not
              # as a field on the pair, because the walk is already the point that forces it: a per-pair
              # field is a thunk and a record slot on every leaf, and deciding at pair construction would
              # force every declared type whenever `listToAttrs` forces the pairs. `group = true` records
              # the pair's kind where the group/leaf branch was taken, so the walk reads a marker rather
              # than re-deriving leafness.
              unmatched =
                if rawDefs == [ ] then
                  [ ]
                else
                  # Undeclared config keys at THIS level → unmatched defs carrying their full path + value
                  # (+ the originating `modIndex`, for per-module coalescing at the root). Grouped once per
                  # level, like `defsByKey`, over each entry's undeclared keys (its keys less the declared
                  # ones it defines). `attrValues` of the grouping is key order and each group keeps `pushed`'s
                  # order, so the list is key-major; the report and the orphan refusal read that order.
                  # A level whose every definition key is declared groups nothing: the test quantifies over
                  # every key of every definition, so it takes `[ ]` exactly where the grouping would build
                  # it, and it forces each `p.value` in `pushed` order as the grouping does. On a level WITH
                  # an undeclared key (a freeform level) the test is paid in front of the grouping, about 8 B
                  # per key.
                  (
                    if
                      all (
                        { value, ... }:
                        if isAttrs value then all (k: opts ? ${k}) (attrNames value) else builtins.seq defsByKey false
                      ) pushed
                    then
                      [ ]
                    else
                      concatLists (
                        builtins.attrValues (
                          builtins.zipAttrsWith (_: us: us) (
                            map (
                              p:
                              mapAttrs (k: value: {
                                inherit (p) file modIndex;
                                path = (if parent == null then [ ] else builtins.head parent) ++ [ k ];
                                inherit value;
                              }) (builtins.removeAttrs p.value (attrNames (builtins.intersectAttrs opts p.value)))
                            ) pushed
                          )
                        )
                      )
                  )
                  ++ concatMap (x: if x ? group then x.m.unmatched else [ ]) (builtins.attrValues declaredPairs);
              # ROUTED-LEAVES EXPOSURE ("one routing"): `declaredPairs`, `defsByKey`,
              # `opts` and `parent` are the descent this walk already ran to route each def to its declared
              # name. Exposing them by `inherit` binds an attribute directly to the existing thunk (no
              # new allocation); `realizedLeaves` reads them to derive `_nested`'s leaf list instead of
              # re-running `pushDownProperties` and the key walk a second time.
              inherit
                declaredPairs
                defsByKey
                opts
                parent
                rawDefs
                ;
              reported = concatMap (
                x:
                if x ? group then
                  x.m.reported
                else if carried && opts.${x.name} ? type.mergeDefs.reported then
                  x.m.undeclared
                else
                  [ ]
              ) (builtins.attrValues declaredPairs);
            };

          # `_module.check` is an option of this evaluation's own `_module` group (`bool`, default
          # `true`), so a module's definition merges with priorities and a conflicting pair is refused
          # by `bool`'s merge. A passed door enters as one `mkDefault` definition after the modules'.
          #
          # The walk's spine folds the declarations `allOptions` folds. On a closed set those are the
          # guard's own entries, so its record is the spine; on an open set the guard applied the
          # modules to refusing arguments, a different evaluation of them, so the spine is folded here,
          # over the same entries' option trees. `allOptions` validates those trees, which keeps every key
          # and every leaf and refuses a misplaced tag by name, so the two folds agree on leafness.
          realized =
            (
              if check == null then
                if declarationGuard ? flat then
                  mergeTree true null (declarationGuard.options or { })
                else
                  mergeTree true null (
                    if declarationGuard ? pending then
                      declarationGuard.spliced (spineFold (spineRedeclare sitesAt) prefix (
                        builtins.catAttrs "options" declEntries
                      )) levels.slots
                    else
                      spineFold (spineRedeclare sitesAt) prefix (builtins.catAttrs "options" declEntries)
                  )
              else
                o: d:
                (
                  if declarationGuard ? flat then
                    mergeTree true null (declarationGuard.options or { })
                  else
                    mergeTree true null (
                      if declarationGuard ? pending then
                        declarationGuard.spliced (spineFold (spineRedeclare sitesAt) prefix (
                          builtins.catAttrs "options" declEntries
                        )) levels.slots
                      else
                        spineFold (spineRedeclare sitesAt) prefix (builtins.catAttrs "options" declEntries)
                    )
                )
                  o
                  (
                    d
                    ++ [
                      {
                        file = "<gen-merge: evalModuleTree { check }>";
                        modIndex = length d;
                        value._module.check = priority.mkDefault check;
                      }
                    ]
                  )
            )
              (
                if allOptions ? _module then
                  if isOptLeaf allOptions._module then
                    if all (s: (s.decl.type.name or null) == "submodule") (sitesAt (prefix ++ [ "_module" ])) then
                      let
                        # The leaf's sub-options are a nested evaluation: read once for the four keys.
                        leafSub = moduleLeafSubOptions allOptions._module.type (prefix ++ [ "_module" ]);
                      in
                      foldl' (
                        acc: k:
                        builtins.seq (moduleOwnRedeclared {
                          sites = moduleOwnSites sitesAt prefix allOptions leafSub k;
                          loc = prefix ++ [
                            "_module"
                            k
                          ];
                          inherit pushed freeformDeclared;
                        } k) acc
                      ) allOptions moduleOwnKeys
                    else
                      throw "gen-merge: option `${
                        showOption (prefix ++ [ "_module" ])
                      }' is declared as a single option, but the engine owns its sub-keys `args', `freeformType', `check' and `specialArgs': declare `options._module.<name>' instead; declared in ${
                        concatStringsSep ", " (map (s: s.file) (sitesAt (prefix ++ [ "_module" ])))
                      }"
                  else
                    foldl'
                      (
                        acc: k:
                        builtins.seq (moduleOwnRedeclared {
                          sites = moduleOwnSites sitesAt prefix allOptions null k;
                          loc = prefix ++ [
                            "_module"
                            k
                          ];
                          inherit pushed freeformDeclared;
                        } k) acc
                      )
                      (
                        allOptions
                        // {
                          _module = builtins.removeAttrs allOptions._module moduleOwnKeys // {
                            check = {
                              _type = "option";
                              type = types.bool;
                              default = true;
                            };
                          };
                        }
                      )
                      (filter (k: allOptions._module ? ${k}) moduleOwnKeys)
                else if check != null || prelude.any (d: d.value ? _module) topDefs then
                  allOptions
                  // {
                    _module = {
                      check = {
                        _type = "option";
                        type = types.bool;
                        default = true;
                      };
                    };
                  }
                else
                  allOptions
              )
              topDefs;
          # Project the native root here. Like the stock and nested projections
          # above, the value of each entry is a lazy selection.
          declaredConfig =
            if knot.stock or false then
              realized.value
            else
              listToAttrs (
                map (k: {
                  name = k;
                  value = realized.declaredPairs.${k}.m.value;
                }) realized.value
              );
          # This evaluation's strictness for its nested trees, keyed on the door (H′): its own `check`,
          # or a carrying tree's. A module's `_module.check` decides this level's first refusal arm
          # only (`_orphanCheck`). Bound in this `let`, not the outer one, where it costs alloc.
          strict = (check == null || check) || inherited;

          # Unknown keys — at ANY depth — route as ONE freeformType def-set at the ROOT (nixpkgs
          # freeform), each reshaped to its full nested path so lazyAttrsOf/attrsOf owns the per-key
          # merge. With no freeform they are orphans → the option does not exist → throw (per level).
          # A finding is refused at its OWNER's level, when that level is read: nixpkgs' per-level rule
          # (`checkUnmatched` is `seq`'d onto its own evaluation's result only). The owner of a nested
          # tree's finding is the nested evaluation that did not merge the definition, and it refuses
          # under its EFFECTIVE strictness: its own `check` (the first arm, in its own words), or
          # `inherited`, set when an evaluation carrying its report is strict (the second arm). Both
          # arms read the owner's own `freeform`: a key the owner's `freeformType` absorbs is no
          # finding. No level refuses `realized.reported`. Deciding a descendant's findings here would
          # force every carried nested evaluation down to its option merges on this level's WHNF, and
          # a nested `mkIf` reading this tree's own config would close a cycle through the gate. So a
          # read that does not reach the owner's value (a sibling leaf, an `apply` that discards the
          # tree) is not refused, as in nixpkgs. An OUTER `freeformType` never absorbs a nested
          # finding: its key has an associated option (the declared leaf that owns the nested tree),
          # so it lies outside that type's domain ("definitions that don't have an associated
          # option"), and the owner refuses it whatever the outer `freeform` is. This extends the
          # standing divergence from `lib.evalModules` that
          # `test-a-lax-nested-tree-is-still-refused-by-a-strict-parent` pins (nixpkgs admits a strict
          # parent over a lax child) to the freeform regime.
          _orphanCheck =
            if
              (declaredConfig._module or { }).check or (check == null || check)
              && freeform == null
              && realized.unmatched != [ ]
            then
              let
                # imported here, on the refusal path only, so no success path allocates it
                undeclaredText = import ./undeclared-text.nix { inherit prelude showDefLine escapeIdentifier; };
                first = firstUnmatched realized.unmatched;
                optText = showOption (prefix ++ first.path);
                file = toString (first.file or "<unknown-file>");
                # nixpkgs' two contexts: a value that aborts uncatchably inside the print still names
                # the option and its file in the trace
                defText = builtins.addErrorContext "while evaluating the error message for definitions for `${optText}', which is an option that does not exist" (
                  builtins.addErrorContext "while evaluating a definition from `${file}'" (
                    undeclaredText.showDef first
                  )
                );
                parent = prelude.init first.path;
                # the engine-owned `_module.<k>` are declared options in nixpkgs' tree, and in this one
                # only when a module redeclares them, so they join the group's names
                siblings = attrNames (
                  foldl' (acc: seg: if isAttrs acc && acc ? ${seg} then acc.${seg} else { }) allOptions parent
                  // (if parent == [ "_module" ] then prelude.genAttrs moduleOwnKeys (_: null) else { })
                );
                head' = "The option `${optText}' does not exist. Definition values:${defText}${
                  undeclaredText.suggestion (s: showOption (prefix ++ parent ++ [ s ])) (prelude.last first.path) (
                    filter (n: parent != [ ] || n != "_module") siblings
                  )
                }";
              in
              # nixpkgs' hint test is `attrNames options == [ "_module" ]`; this tree carries `_module`
              # only when a module declares under it
              if attrNames (builtins.removeAttrs allOptions [ "_module" ]) != [ ] then
                throw head'
              else if prefix == [ ] then
                throw "${head'}\n\nIt seems as if you're trying to declare an option by placing it into `config' rather than `options'!\n"
              else
                throw "${head'}\n\nHowever there are no options defined in `${showOption prefix}'. Are you sure you've\ndeclared your options properly? This can happen if you e.g. declared your options in `types.submodule'\nunder `config' rather than `options'.\n"
            else if inherited && freeform == null && realized.unmatched != [ ] then
              throw "gen-merge: option `${
                showOption (prefix ++ (head realized.unmatched).path)
              }' is not declared by the nested tree that owns it"
            else
              null;
          # An unmatched def has THREE dispositions and no fourth: a `freeformType` absorbs it (below),
          # `check` refuses it (above), or — with neither — it is not merged into `config` at all. The
          # third is the one that returns neither a value nor a named refusal, and it is why this channel
          # exists — but the report is NOT scoped to it. Every unmatched def the freeform plane did not
          # absorb is REPORTED here, the refused ones included: the report's extension is exactly
          # `_orphanCheck`'s, so under `check = true` the same defs are listed while `config` throws.
          # Always on a result sibling, never inside `config`: `check = false`'s whole purpose is that the
          # merged value does NOT grow the key, and a report living there would change what the flag
          # produces instead of describing it.
          #
          # `check` does not gate the report — whether the engine tells the truth about what it consumed
          # is not a checking question. The freeform plane gates THIS LEVEL's own definitions only
          # (`realized.unmatched`), because there those defs ARE merged and nothing was dropped. A nested
          # tree's findings (`realized.reported`) are never absorbed (see `_orphanCheck`), so they are
          # reported under every regime, and refused by the nested tree that owns them, never here. Order: this level's own definitions first, then nested
          # findings; order is promised per key only.
          #
          # By construction, not a new tracking layer: the first part is `realized.unmatched` (the same
          # records `coalesceUnmatched` and `freeformProvCold` read) minus its `value`s, prefixed into
          # the absolute frame; the second is `realized.reported`, already absolute and appended as is.
          # Names and originating files are already carried; the VALUES are deliberately dropped, so
          # reading the report forces no definition value of this level's own. It DOES force the
          # definitions of every leaf whose declared type carries `mergeDefs.reported` (a nested tree's
          # findings cannot be named without its key set, so a moduleTree def that is a bare `throw`
          # fires here); that set is the report channel's whole domain. Inheriting that list inherits
          # its reach: like `freeformProvCold`'s records the report
          # may be OVER-INCLUSIVE — a false-`mkIf`-wrapped def still shows here, because properties are
          # discharged per key only inside `freeform.merge`, which this pass does not enter. That is the
          # report↔refusal correspondence holding rather than leaking: the same def under `check = true`
          # is refused, and a discharge filter here would desynchronise the two.
          #
          # Paths are absolute against `prefix`, like the refusal message above, and are CAPTURE
          # paths — the first undeclared name on each branch (`mergeTree`'s `unmatched`). An
          # undeclared key is captured with its whole subtree, since with no declaration nothing says
          # where the option path ends and an attrset VALUE begins; a path here therefore means "this
          # loc and everything beneath it was not merged".
          undeclared =
            (
              if freeform == null then
                map (u: {
                  path = prefix ++ u.path;
                  inherit (u) file;
                }) realized.unmatched
              else
                [ ]
            )
            ++ realized.reported;
          # Coalesce the per-key unmatched defs into one wide def per originating module BEFORE the
          # freeform type's fold (see `coalesceUnmatched`) — restores nixpkgs' per-module freeform
          # shape, so `attrsOf`/`lazyAttrsOf` stays linear in sibling-key count (byte-identical
          # output). The fold is `rawFold`, not `ownFold`: nixpkgs merges the freeform plane with the
          # type's raw `merge` (`freeformType.merge prefix defs`), outside `mergeDefinitions`, so a
          # foreign type's `check` and v2 protocol do not apply here. The keys it owns are checked by
          # its own merge, as they are there. The fold demands a type, so a freeform type that is not
          # one is refused here by name, once per evaluation (`interface.typeDefect`). On the stock
          # surface the test runs whether or not a key needs the type, as nixpkgs type-checks the
          # `_module.freeformType` option in every evaluation that defines it: this binding is forced
          # with `config`, and only a defined freeform type reaches the test, so the default pays nothing.
          # There it refuses in nixpkgs' words, naming each winning definition that is not a type.
          # The surface is tested first: placing the keys pushes every module down, and a push-down that reads
          # `config` would re-enter this binding before the refusal (nixpkgs checks the type first too).
          freeformConfigCold =
            if freeform == null || !(knot.stock or false) && realized.unmatched == [ ] then
              { }
            else if interface.typeDefect freeform != null then
              let
                bad = filter (w: interface.typeDefect w.value != null) (
                  filterOverrides (
                    concatMap (c: dischargeIn c._file c.type) (filter (c: c.type != null) freeformDeclared)
                  )
                );
              in
              if knot.stock or false && bad != [ ] then
                throw "gen-merge: a definition for option `${
                  showOption (
                    prefix
                    ++ [
                      "_module"
                      "freeformType"
                    ]
                  )
                }' is not of type `null or optionType'. Definition values:${
                  concatStringsSep "" (map (d: showDefLine d ": ${prelude.renderValue d.value}") bad)
                }"
              else
                throw "gen-merge: the freeform type${
                  if prefix == [ ] then "" else " at `${showOption prefix}'"
                } ${interface.typeDefect freeform}"
            else if realized.unmatched == [ ] then
              { }
            # A type that neither nests nor owes a judgement is its raw fold, by one question (`interface.rebuildClosed.owes`).
            else if
              !(freeform ? verify || freeform ? mergeDefs) && !(interface.rebuildClosed.owes freeform)
            then
              rawFold freeform prefix (coalesceUnmatched false (length topDefs) realized.unmatched)
            # One that does not nest keeps its fold too, judged where something below it owes a judgement the fold does not ask.
            else if !(freeform ? verify) && !(interface.canNest freeform) then
              (
                if
                  freeform ? mergeDefs && !(freeform.mergeDefs ? unchecked)
                  # the walk above may stop at a type it cannot read to its end, which then owes nothing
                  || !(
                    interface.rebuildClosed.pending.copied freeform || interface.rebuildClosed.pending.modules freeform
                  )
                then
                  rawFold freeform
                else
                  interface.rebuildClosed.guard.completed freeform freeform (rawFold freeform)
              )
                prefix
                (coalesceUnmatched false (length topDefs) realized.unmatched)
            else
              (
                if freeform ? verify && !((knot.mode or null) == "projection" || (self.projection or false)) then
                  (
                    type: loc: defs:
                    let
                      fold = interface.rebuildClosed.guard.completed freeform type (rawFold type);
                    in
                    if !(fold ? __functor.unjudged) then
                      { value = fold loc defs; }
                    else
                      let
                        pair = fold.__functor.unjudged loc defs;
                        # Only declared groups can be traversed before the whole freeform verdict is owed.
                        go =
                          declared: v:
                          if isAttrs v && v != { } then
                            mapAttrs (
                              n: x:
                              if declared ? ${n} && isAttrs declared.${n} && isAttrs x then go declared.${n} x else pair.judged x
                            ) v
                          else
                            pair.judged v;
                      in
                      {
                        inherit (pair) judged;
                        value =
                          if pair.value ? _module && builtins.removeAttrs pair.value [ "_module" ] == { } then
                            pair.judged pair.value
                          else
                            go declaredConfig pair.value;
                      }
                  )
                # a type gen folds itself, its own or one it re-homed, asks its own elements
                else if freeform ? mergeDefs && !(freeform ? verify) && !(freeform.mergeDefs ? unchecked) then
                  rawFold
                else
                  (
                    type:
                    if type ? mergeDefs && !(freeform ? verify) && !(type.mergeDefs ? unchecked) then
                      rawFold type
                    else
                      interface.rebuildClosed.guard.completed freeform type (rawFold type)
                  )
              )
                (
                  if !(freeform ? verify) || interface.canNest freeform then
                    threadedAs
                      (evAt {
                        reader = self;
                        inherit result;
                      } "freeform")
                      (
                        (
                          if knot.stock or false then
                            (
                              if stockDoor != null then
                                interface.homedAt stockDoor
                              else
                                interface.homedAt {
                                  __toString = _: "evalModuleTree";
                                  stock = true;
                                }
                            )
                          else
                            interface.homedAt "evalModuleTree"
                        )
                          prefix
                          freeform
                      )
                  else
                    freeform
                )
                prefix
                (coalesceUnmatched false (length topDefs) realized.unmatched);
          freeformConfig =
            if reuseFreeform then
              warmFrom.freeformConfig
            else if
              freeform ? verify && !((knot.mode or null) == "projection" || (self.projection or false))
            then
              freeformConfigCold.value or { }
            else
              freeformConfigCold;

          # Declared wins over freeform at shared paths (nixpkgs `recursiveUpdate freeform declared`);
          # for the common disjoint-key case this is just `//`.
          #
          # The RETURNED/embedded `config` stays `_module`-free, exactly like nixpkgs — its
          # `(evalModules).config` strips `_module`, so the parity oracle and every consumer that reads
          # the merged value never sees it.
          config = builtins.seq _orphanCheck uncheckedConfig;
          # The merged value BEFORE this level's refusal, which its modules receive (`moduleConfig`),
          # as nixpkgs hands them its unchecked fixpoint: a module computing `_module.check` from
          # `config` reads it without forcing the refusal that `check` decides.
          uncheckedConfig =
            if freeformConfig ? _module || declaredConfig ? _module then
              builtins.removeAttrs (recursiveUpdate freeformConfig declaredConfig) [ "_module" ]
            else
              recursiveUpdate freeformConfig declaredConfig;

          # The MODULE-VISIBLE config (`baseArgs.config`) carries `_module` as nixpkgs' does: the four
          # keys its `internalModule` declares, every evaluation, beside whatever `_module.<x>` the
          # modules' own declarations or freeform merged (the returned config drops it). Consumers read
          # the WHOLE `args` map to enumerate args dynamically: gen-schema's `mkInstanceType` sets
          # `config._module.args.${kind} = config` and den's `resolvedCtxModule` reads
          # `config._module.args` to build the entity resolution context (it can't enumerate `...`
          # function args). A positioned evaluation's `args` holds its `name`; where a module declares
          # `options._module`, `moduleArgs` already holds it, after any `apply` (`moduleOwnArgs`).
          # `check` is the strictness that governs this evaluation's refusal of an undeclared key,
          # `_orphanCheck`'s two arms: the merged `_module.check` (a module's value, else the door's,
          # else `true`), or `inherited`. That is what nixpkgs' option reports: a module's own
          # `_module.check` reads back as set, and a child of an unchecked tree's `.type` under a
          # strict parent refuses as strict and reads `true`, as nixpkgs' (whose `.type` omits the
          # legacy `check`). The view forces nothing it names.
          # The view is one expression, never a binding of its own: a binding is a thunk allocated
          # on every evaluation whether or not a module reads `config`. Each branch states its keys
          # as plain references where it can, so only `args`' extension and `specialArgs`' merge
          # are thunks.
          # `args` carries the engine's own `extendModules` (nixpkgs' `internalModule`): a re-evaluation
          # over the published module set with modules appended (nixpkgs' `regularModules ++ modules`),
          # specialArgs merged by `//` and the prefix replaced only where stated. A positioned
          # evaluation's `name` rides as the module that set lists, `last loc` of its position, as
          # nixpkgs' child evaluation carries it. It carries the engine's `moduleType` too, this evaluation's own type
          # (`typeOver`). A module defining either argument adds one definition beside the engine's
          # (`mergeModuleArg`, as `positionNameOf`): `mkForce` wins, `mkDefault` yields, and a plain one
          # refuses as defined twice. The engine's own are bound once, on the `_module` records
          # (`moduleOwn.engine`), which nothing allocates until a record or an engine argument is read.
          # A module whose WHOLE set outranks them (`overridden`) leaves `moduleArgs` alone: the
          # engine's own definitions lost nixpkgs' override pass, `name` among them.
          moduleConfig = uncheckedConfig // {
            _module =
              (
                if !(declaredConfig ? _module) && !(freeformConfig ? _module) then
                  { }
                else
                  recursiveUpdate (freeformConfig._module or { }) (declaredConfig._module or { })
              )
              // (
                if allOptions ? _module then
                  {
                    args =
                      if any overridden pushed then
                        moduleArgs
                      else
                        moduleArgs
                        // {
                          extendModules =
                            if moduleArgs ? extendModules then
                              mergeModuleArg "extendModules" (
                                builtins.catAttrs "extendModules" (moduleArgSetsOf prefix pushed)
                                ++ [
                                  {
                                    _file = "<module system>";
                                    value = result.optionDefs.moduleOwn.engine.extendModules;
                                  }
                                ]
                              )
                            else
                              result.optionDefs.moduleOwn.engine.extendModules;
                          moduleType =
                            if moduleArgs ? moduleType then
                              mergeModuleArg "moduleType" (
                                builtins.catAttrs "moduleType" (moduleArgSetsOf prefix pushed)
                                ++ [
                                  {
                                    _file = "<module system>";
                                    value = result.optionDefs.moduleOwn.engine.moduleType;
                                  }
                                ]
                              )
                            else
                              result.optionDefs.moduleOwn.engine.moduleType;
                        };
                    check = (declaredConfig._module or { }).check or (check == null || check) || inherited;
                    freeformType = freeform;
                    specialArgs = moduleOwnSpecialArgs (
                      prefix
                      ++ [
                        "_module"
                        "specialArgs"
                      ]
                    ) (moduleOwnSites sitesAt prefix allOptions null "specialArgs") specialArgs;
                  }
                else if knot.positioned then
                  {
                    args =
                      if any overridden pushed then
                        moduleArgs
                      else
                        moduleArgs
                        // {
                          extendModules =
                            if moduleArgs ? extendModules then
                              mergeModuleArg "extendModules" (
                                builtins.catAttrs "extendModules" (moduleArgSetsOf prefix pushed)
                                ++ [
                                  {
                                    _file = "<module system>";
                                    value = result.optionDefs.moduleOwn.engine.extendModules;
                                  }
                                ]
                              )
                            else
                              result.optionDefs.moduleOwn.engine.extendModules;
                          moduleType =
                            if moduleArgs ? moduleType then
                              mergeModuleArg "moduleType" (
                                builtins.catAttrs "moduleType" (moduleArgSetsOf prefix pushed)
                                ++ [
                                  {
                                    _file = "<module system>";
                                    value = result.optionDefs.moduleOwn.engine.moduleType;
                                  }
                                ]
                              )
                            else
                              result.optionDefs.moduleOwn.engine.moduleType;
                          name = positionNameOf prefix moduleArgs pushed;
                        };
                    check = (declaredConfig._module or { }).check or (check == null || check) || inherited;
                    inherit specialArgs;
                    freeformType = freeform;
                  }
                else
                  {
                    args =
                      if any overridden pushed then
                        moduleArgs
                      else
                        moduleArgs
                        // {
                          extendModules =
                            if moduleArgs ? extendModules then
                              mergeModuleArg "extendModules" (
                                builtins.catAttrs "extendModules" (moduleArgSetsOf prefix pushed)
                                ++ [
                                  {
                                    _file = "<module system>";
                                    value = result.optionDefs.moduleOwn.engine.extendModules;
                                  }
                                ]
                              )
                            else
                              result.optionDefs.moduleOwn.engine.extendModules;
                          moduleType =
                            if moduleArgs ? moduleType then
                              mergeModuleArg "moduleType" (
                                builtins.catAttrs "moduleType" (moduleArgSetsOf prefix pushed)
                                ++ [
                                  {
                                    _file = "<module system>";
                                    value = result.optionDefs.moduleOwn.engine.moduleType;
                                  }
                                ]
                              )
                            else
                              result.optionDefs.moduleOwn.engine.moduleType;
                        };
                    check = (declaredConfig._module or { }).check or (check == null || check) || inherited;
                    inherit specialArgs;
                    freeformType = freeform;
                  }
              );
          };

          # ── provenance (A2 spec §1) ────────────────────────────────────────────────────────────
          # A lazy tree mirroring `config`'s loc structure. Per DECLARED-option loc the rich record
          # `realized.prov` carries (from mergeTree); per FREEFORM loc a REDUCED record built here
          # from `realized.unmatched`. `defs` = the files of the unmatched defs at that loc
          # (winners/defaulted = null; `priority` with its `priorityState`, below). It reuses `realized.unmatched` — one per-key def per originating module, each
          # carrying its `file`, the SAME structures the value-side freeform coalescing consumes; it
          # does NOT re-walk modules, and `defs` forces no config VALUE (it reads only `file`/`path`). It
          # may be OVER-INCLUSIVE: a false-`mkIf`-wrapped freeform def still shows here (the freeform
          # pass, like nixpkgs, discharges per key only inside its own `.merge`, which provenance does
          # not enter). Records are grouped by their (joined) loc with one `builtins.groupBy`, which
          # keeps each group in list order and copies nothing (as `coalesceUnmatched`), then nested
          # into the attrset by a `zipAttrsWith` trie, one level per path step (as
          # `mergeOptionDeclTrees`), so no step copies a growing accumulator. A depth-1 undeclared key
          # and a deeper one can never collide (a key undeclared HERE is captured whole and never
          # descended; cf. `buildModuleUnmatched`); the mixed arm keeps `recursiveUpdate`'s answer for
          # that case anyway, so the construction is total.
          freeformProvCold =
            if freeform == null then
              { }
            else
              let
                # Does `f`, folding the definitions whose keys are one level's names, select each key's definitions by
                # override priority, key-locally? Only gen's own attribute container (`attrsOf`, `lazyAttrsOf`, `partialAttrsOf`) as its
                # constructor completed it (`mergeDefs.completed`, the witness `threaded` reads), whose every key folds by
                # `mergeDefs` or `mergeDefsPartial` (discharge, then `filterOverrides`), and, below a declared group, `anything`, whose key arm is
                # the same passes over the subtrees the engine built (`buildModuleUnmatched`). Any other fold is
                # unobservable: its override selection, if it has one, is its own. Types are read, never a definition.
                keyed =
                  f:
                  isAttrs f
                  && f ? mergeDefs
                  && isAttrs f.mergeDefs
                  && !(f.mergeDefs ? unchecked)
                  && !(f ? choose || f ? __threadedForeign || f ? __openForeign)
                  && f ? carries.element
                  && (f.mergeDefs.container or null == "attrsOf" || f.mergeDefs.container or null == "lazyAttrsOf")
                  && f.mergeDefs == (f.mergeDefs.completed.mergeDefs or null);
                isAnything = f: isAttrs f && f ? mergeDefs && f.mergeDefs == strategies.anything.mergeDefs;
                # The fold of a group's subtrees, `null` where nothing below it selects. `anything` carries them whole
                # (`mergeLeaf`) when every one holds `__mint` at its top, as a record at or below `__mint` puts it there,
                # read off the records below the group alone.
                childOf =
                  f: deeper:
                  if f == null then
                    null
                  else if keyed f then
                    (
                      let
                        c = f.carries.element;
                      in
                      if isAnything c && mintArm deeper then null else c
                    )
                  else if isAnything f then
                    (if mintArm deeper then null else f)
                  else
                    null;
                mintArm =
                  deeper:
                  let
                    # formals bind `rest` without a thunk for `head`'s argument
                    marked = concatMap ({ rest, us, ... }: if head rest == "__mint" then us else [ ]) deeper;
                    has = listToAttrs (
                      map (u: {
                        name = toString u.modIndex;
                        value = null;
                      }) marked
                    );
                  in
                  marked != [ ] && all (r: all (u: has ? ${toString u.modIndex}) r.us) deeper;
                # one captured key's record: its override selection replayed over the very definitions the value fold
                # reads there, demanded only when `priority` or `priorityState` is read
                recordOf =
                  selects: us:
                  let
                    priority =
                      if !selects then
                        null
                      else if all (u: !(u.value ? _type)) us then
                        defaultPriority
                      else
                        (filterOverridesRich (concatMap (u: dischargeIn u.file u.value) us)).highestPrio;
                  in
                  {
                    defs = map (u: { inherit (u) file; }) us;
                    winners = null;
                    inherit priority;
                    priorityState =
                      if !selects then
                        "unobservable"
                      else if priority == null then
                        "noDefinition"
                      else
                        "observed";
                    defaulted = null;
                  };
                byPath = builtins.groupBy (u: showOption u.path) realized.unmatched;
                # `f` folds this level (`null`: nothing here selects)
                nest =
                  f: rs:
                  builtins.zipAttrsWith
                    (
                      _: sub:
                      let
                        here = filter (r: r.rest == [ ]) sub;
                        deeper = filter (r: r.rest != [ ]) sub;
                        own = recordOf (f != null && (keyed f || isAnything f)) (head here).us;
                      in
                      if deeper == [ ] then
                        own
                      else if here == [ ] then
                        nest (childOf f deeper) deeper
                      else
                        recursiveUpdate own (nest (childOf f deeper) deeper)
                    )
                    (
                      map (r: {
                        ${head r.rest} = r // {
                          rest = tail r.rest;
                        };
                      }) rs
                    );
                # the type the value fold runs (`freeformConfigCold`), restated here so no evaluation pays a binding for it
                folding =
                  if interface.canNest freeform then
                    (
                      if knot.stock or false then
                        (
                          if stockDoor != null then
                            interface.homedAt stockDoor
                          else
                            interface.homedAt {
                              __toString = _: "evalModuleTree";
                              stock = true;
                            }
                        )
                      else
                        interface.homedAt "evalModuleTree"
                    )
                      prefix
                      freeform
                  else
                    freeform;
              in
              # the plane's root selects only as an attribute container: a bare `anything` there is not one
              nest (if keyed folding then folding else null) (
                map (us: {
                  rest = (head us).path;
                  inherit us;
                }) (builtins.attrValues byPath)
              );
          # Warm: the freeform provenance layer rides the same reuse decision as its config layer.
          freeformProv = if reuseFreeform then warmFrom.freeformProv else freeformProvCold;

          # Declared provenance wins over freeform at shared paths (mirrors config's
          # `recursiveUpdate freeform declared`): a declared GROUP's sub-records overlay the freeform
          # records that bubbled through it; a declared LEAF record is never shadowed (a declared key
          # is never also unmatched).
          provenance = recursiveUpdate freeformProv realized.prov;

          # ── deprecated declared types ──────────────────────────────────────────────────────────
          # `deprecationMessage` is one of the 14 protocol fields lib/types.nix stamps onto every
          # completed type, and it was the one field this engine STORED and never read. A stored
          # field nobody consults is not a neutral placeholder: it makes a protocol-conformance
          # check that asserts PRESENCE pass while the BEHAVIOUR the field exists for is absent, so
          # a deprecated type declared here was indistinguishable from an undeprecated one. The
          # reference engine's answer is `warnDeprecation` (nixpkgs lib/modules.nix), which reports
          # the type's NAME, the option LOC and the DECLARING FILES; those are the four data this
          # record carries, from the same source field.
          #
          # ON THE RESULT, NOT ON STDERR, and that is a mechanism decision rather than a taste one:
          # Nix's eval cache swallows `trace`/`warn` output, so a printed deprecation is present on
          # the first eval and gone on every later one — a report that disappears when the answer is
          # reused reports nothing. A field on the result is the shape that needs no new vocabulary
          # and that a consumer cannot silently drop.
          #
          # THE GROUND IS PRESENCE-VS-BEHAVIOUR, DELIBERATELY NOT "a foreign mount needs it": whether
          # a gen type ever enters a nixpkgs options tree is a separate, contested question (see
          # lib/default.nix), and this report is legible either way — it is gen-merge telling the
          # truth about gen-merge's OWN declarations.
          #
          # SERIALISABLE BY CONSTRUCTION — `type` is the type's NAME, never the type VALUE. A report
          # is something a consumer prints, diffs or hands on; a type value carries functions, so a
          # record holding one could not survive `toJSON` at all.
          #
          # SCOPE, one eval: the declared leaves of THIS tree. A `submodule`'s inner options are
          # declared in a NESTED `evalModuleTree` that runs INSIDE the type's `merge`, and `merge`
          # returns the merged VALUE — byte-compat pins that shape, so the nested eval has no way to
          # hand its report back alongside the value it was called for. That is what makes one eval
          # the scope here; it is NOT that the nested view is unreachable. A consumer that wants it
          # re-derives it at the DECLARATION stratum, which the protocol already exposes: the type's
          # `getSubModules` are the sub-modules and `getSubOptions` is the nested decl tree, so
          # `evalModuleTree { } ty.getSubModules` yields the nested records without
          # touching `merge` at all. Worth knowing before reaching for it: those re-derived records
          # report `declarations = [ "<unknown-file>" ]`, because sub-modules carry no `_file` — which
          # is a reason for the parent not to fold that view into its own report rather than a
          # reason it cannot. Stamping the field is this engine's obligation; composing the strata
          # belongs to whoever composes the results (the same boundary `provenance` and the warm
          # path state for nested evals).
          #
          # LAZINESS: reading this forces each declared leaf's TYPE — that is where the field lives —
          # and no DEFINITION value; leaving it unread costs nothing. `declarations` is a per-record
          # thunk over the existing `sitesAt`, so the common case (no deprecated type) never looks a
          # declaring site up.
          deprecations =
            let
              record =
                e:
                let
                  ty = e.opt.type or null;
                  loc = prefix ++ e.path;
                in
                {
                  path = loc;
                  # Total on both: an option may carry no `type` at all (gen-schema's ref-binding
                  # `apply`-override modules), and a type may state no deprecation in either
                  # vocabulary (a bare parametric gen-types constructor states nothing at all) —
                  # neither is deprecated, and neither may abort the report. A gen type says it in
                  # gen's word; a foreign one says it in the foreign protocol's, which is read where
                  # that protocol is spelled.
                  type = ty.name or null;
                  message = if ty == null then null else ty.deprecated or (interface.importedDeprecation ty);
                  declarations = map (s: s.file) (sitesAt loc);
                };
            in
            filter (d: d.message != null) (map record (declLeafEntries allOptions));

          # ── decision trace (design spec §4) — the memoization DECISION, always-on data on the warm
          # path (the eval computes the partition anyway). Consumed by gen-memo's
          # `warmTrace`/`warmAdmits` (ADR-0031: the warm/override/trace arm moved here from
          # gen-flake's dissolved `override`). Laziness contract: `mode`/`modules` are cheap
          # (classification only);
          # `reused`/`remerged` are O(declared-locs) SPINE-forcing when read (they enumerate the loc
          # partition — never leaf values). Cold (`warmFrom == null`, a prior whose `strict` is not
          # this evaluation's, a removal, or a disabledModules refusal) ⇒ nothing spliced ⇒ `reused = [ ]`,
          # `remerged = { }`, with the cold `reason` stated. `strict` is the door-keyed strictness this
          # result was evaluated under, which the next warm admission reads (the effective check can differ).
          # `uncheckedConfig` is the config before its refusal, which a warm evaluation reads for a reused
          # leaf and the identity walk: a prior's refusal is never the next evaluation's.
          #
          # `mode` reports ADMISSION, not reuse: a warm run over a base with no clean module reads
          # "warm" and reuses nothing. `inert` says so at the cheap cost: `true` ⇔ warm was admitted
          # AND no non-edited module is clean (`modules.clean == [ ]`). It forces classification
          # only, never the loc partition. Why `inert` ⇒ `reused == [ ]`: every declared leaf is
          # declared by some module; with none clean, each is declared by a dirty or edited one and
          # so sits in the footprint; and freeform content has no clean contributor to reuse. The
          # implication is one-way: `inert = false` does not promise reuse (a clean base whose every
          # leaf the edit touches reuses nothing too) — only `reused` answers that, at spine cost.
          # A separate field rather than a third `mode` value, so every reader of `mode` as admission
          # keeps its meaning.
          warmDecision =
            let
              reusableLeaves = filter (l: decision.isClean (builtins.toJSON l)) (declLeafPaths allOptions);
              remergedList = decision.footprint ++ (if reuseFreeform then [ ] else decision.freeContribs);
              remerged = foldl' (
                acc: r:
                acc
                // {
                  ${showOption r.path} = acc.${showOption r.path} or r.reason;
                }
              ) { } remergedList;
            in
            {
              mode = if warmActive then "warm" else "cold";
              inert = warmActive && decision.modules.clean == [ ];
              reason =
                if warmFrom == null then
                  "no warmFrom (cold)"
                else if
                  (knot.mode or null) == "projection"
                  || (self.projection or false)
                  || warmFrom.warmDecision.projection or false
                then
                  "a projection cannot reuse a serving evaluation"
                else if warmFrom.warmDecision.strict or null != strict then
                  "check differs from warmFrom's (warm refused)"
                else if (warmFrom.warmDecision.__stockSurface or false) != (knot.stock or false) then
                  "warmFrom was evaluated on the other surface (warm refused)"
                else if removal.removes flat modList then
                  "disabledModules names a module to remove (warm refused)"
                else if decision.disabledRefusal then
                  "disabledModules on an edited module (warm refused)"
                else if origin.collision then
                  "an edited module reaches a module node the base also reaches (warm refused)"
                else
                  null;
              inherit strict uncheckedConfig;
              # this evaluation's identity map as a PRIOR, walked once and shared by every warm
              # evaluation started from it, under the name it is read by (an already-interned symbol)
              inherit priorIdentities;
              # the declaration tree the next warm evaluation walks this one's identities with: the
              # unserved one, as that evaluation walks its own (`nextIdentities`)
              options = allOptions;
              reused = if warmActive then map showOption reusableLeaves else [ ];
              remerged = if warmActive then remerged else { };
              inherit (decision) modules;
            }
            # the surface it was evaluated on, under an internal key: a warm admission reads it (`warmActive`)
            // (
              if (knot.mode or null) == "projection" || (self.projection or false) then
                { projection = true; }
              else
                { }
            )
            // (if knot.stock or false then { __stockSurface = true; } else { });

          # ── the identity FACT (option-set closure, region 2) ───────────────────────────────────
          # This eval is the ONLY binding in the substrate that holds two evaluations of the same
          # module set at once — `warmFrom.config` and the `config` above — so the fact that an
          # instance's minted identity MOVED between them is nameable here and nowhere else. The
          # DECISION over the fact is gen-memo's (`decision.identitiesHeld`), like every other reuse
          # decision this engine takes; what is computed here is the two maps it decides over.
          #
          # WHY AN IDENTITY AND NOT A DECLARATION PATH. `declLeafEntries` stops at `isOptLeaf`, so on
          # the registry shape `options.hosts` IS the declared leaf and an instance's `id_hash` is
          # never a path in `allOptions` at all — `remerged` reads `{aspects, bobbins, hosts, …}` with
          # no `id_hash` key while two hosts' identities move underneath it. Deepening the leaf walk
          # would change the decision fact for every consumer of this engine to serve one predicate
          # that does not need it; the per-instance map reaches the registry shape with that
          # granularity untouched.
          #
          # THE COST, STATED. This traverses the `id_hash`-bearing values of two configs once per
          # warm re-compose, and it FORCES — which the splice deliberately does not (a spliced leaf
          # stays prev's thunk). That forcing is what makes the refusal total: an identity nobody
          # demanded is an identity that can move unobserved, and a refusal reaching only the
          # demanded ones is one a caller evades by not looking. The bound is the number of minted
          # instances, not the option tree. The COLD path is untouched — `warmActive` is false, the
          # walk never runs, and `identityHeld` is `[ ]` for the same zero-behaviour-change reason
          # `warmFrom`/`coreShortCircuit` default off.
          #
          # MEMBERSHIP IS DECIDED BY THE DECLARATION, never by inspecting a value (ADR-0034's three
          # regimes, read onto this walk; owner-ruled 2026-09-25, reversing
          # the earlier value-first rule). An instance is a position whose declaration
          # declares an `id_hash` option — what the one mint stamps (gen-schema `lib/id-hash.nix`).
          # So the walk forces container and group spines and each instance's `id_hash`, and no
          # other declared leaf: an undefined or throwing leaf nobody read stays unread, as cold
          # leaves it (ADR-0008 §2).
          #
          # ── THE BOUND IS THE DECLARATION STRATUM, AND THE CONFIG IS NEVER EXPLORED ──────────────
          # The map is read at positions DERIVED from the declaration side, and the config is read
          # only AT those positions. That is what makes the walk terminate by construction rather
          # than by a cycle guard: a value cycle lives at or below a position whose declared type
          # carries nothing (a derivation is `package`/`raw`/`anything` — and `drv.out == drv`, so
          # every ordinary derivation is self-referential; a completed option type reaches its own
          # cycle at `ty.carries.element.functor.type`, i.e. inside a value sitting at `attrsOf
          # raw`), and a terminal type is where the descent STOPS. An unguarded value walk diverges
          # on both, and `builtins.tryEval` does not contain the abort.
          #
          # Every recursive step consumes either a declaration key (a finite tree), a value key below
          # a container (a finite attrset), or one type constructor (`carries.element` of
          # `carries.element` of … — a finite term). None of them can be renewed by the value.
          #
          # THE POSITIONS ARE NOT `declLeafPaths`, and the paragraph above says why: `declLeafEntries`
          # stops at `isOptLeaf`. The stratum that holds an instance's coordinate is the option tree
          # EXPANDED THROUGH THE TYPE VOCABULARY — a declared leaf is asked what it carries, in the
          # vocabulary `lib/types.nix` already uses to decide the same question at type-construction
          # time (`mkTypeWith`'s `declaresRole`/`carriesSomething`), read through `lib/interface.nix`
          # so a FOREIGN type answers in its own spelling with no second copy of the question — the
          # same boundary call shape `deprecations` above takes for `importedDeprecation`.
          #
          # THE REACH, STATED RATHER THAN LEFT TO BE DISCOVERED. A minted instance must sit at a
          # position whose declared type carries identity; an identity in an untyped slot is not
          # tracked. Not in the map, even when the value there IS an instance on the ecosystem's own
          # `hasId` test: a value AT or BELOW a `raw`/`anything`/`package` leaf, an element of a
          # container of one (`attrsOf raw`), a member of a union (`either` declares nothing of its
          # own, so which member a value is cannot be read off the declaration), and the whole
          # freeform layer, and a foreign module set its declaration does not place at the position
          # (`importedHeldAt`: a container forwarding its element's `getSubModules`, or option records
          # stating no `loc`), at a declared position and as a gen container's element alike. A raw
          # foreign record's `getSubOptions` that reaches no function (a functor set, `applicability`
          # verdict `false`) is not read for the declaration either: the walk reads its rebuild over
          # its own module set, the type nixpkgs' declaration merge holds there
          # (`interface.importedWalkDeclares`, at the two reads below, `edAt` and the module-set arm). A
          # position whose declaration places an instance there and whose value is not one (nixpkgs'
          # `deferredModuleWith` holds a module) is refused by name, never skipped: no declaration
          # field says so. The refusal domain is the MINTED instances of this option tree, which is
          # what the bound above names; a value carried into an untyped slot is
          # compared by the byte oracle and not by this fact. A self-referential value at a typed
          # STRUCTURAL position is still reachable in principle, since the value's own keys guide that
          # arm — it is a strictly smaller residual than a cycle guard's, and neither a derivation nor
          # a completed type can occupy one.
          #
          # THE WALK IS APPLIED HERE, ONCE PER EVALUATION, over `uncheckedConfig`: this record's
          # `priorIdentities` and its own `nextIdentities` read the same map, so a chain's next link
          # never walks its prior again. It is bound under the name the record reads it by, a symbol
          # every evaluation has already interned, so no evaluation pays for a new name.
          priorIdentities =
            (
              declTree: cfg:
              let
                # The lockstep descent: declaration `d` and value `v` at loc `l`, one step each. It
                # answers the map's entries as a list in walk order, built into the map once below.
                # An INSTANCE is a position whose declaration declares an `id_hash` option, which is
                # what the one mint stamps (ADR-0034: decided at the declaration, never by inspecting
                # a value). Only that instance's `id_hash` is read. `null` there is a nullable's
                # absent instance.
                go =
                  loc: d: v:
                  if isOptLeaf d then
                    below loc (d.type or null) v
                  else if isAttrs d && d ? id_hash && isOptLeaf d.id_hash then
                    # The value contradicting its declaration is refused by name, in the VALUE position
                    # so the refusal fires exactly where `v.id_hash` was forced: gen-memo forces a new
                    # position's key, never its value.
                    (
                      if v == null then
                        [ ]
                      else
                        [
                          {
                            name = showOption loc;
                            value =
                              if isAttrs v && v ? id_hash then
                                v.id_hash
                              else
                                throw "gen-merge: `evalModuleTree' at option `${showOption loc}': the warm identity walk reads the option as an instance (its declaration declares `id_hash'), and the value there is ${
                                  if isAttrs v then "a set without `id_hash'" else "a ${builtins.typeOf v}"
                                }: the type declared there holds its module set somewhere its declaration does not say";
                          }
                        ]
                    )
                  else if
                    isAttrs d && !(d ? _type) && !(d ? type && d ? outPath && d.type == "derivation") && isAttrs v
                  then
                    # an evaluation's config holds no `_module` (`uncheckedConfig` drops it), so the engine's group is not read
                    concatMap (
                      k: if k == "_module" && !(v ? _module) then [ ] else go (loc ++ [ k ]) d.${k} (v.${k} or null)
                    ) (attrNames d)
                  else
                    [ ];

                # An ELEMENT position IS a declared leaf whose type is the element type — which is what
                # `attrsOf`/`listOf` say themselves, descending to the element under their placeholder
                # segment in `substructure.declares`. Spelling it as a descriptor keeps ONE entry point
                # into the descent, so the `id_hash` test is not written twice.
                elemDecl = ty: {
                  _type = "option";
                  type = ty;
                };

                # Below a declared leaf, by the TYPE'S OWN ANSWER.
                #
                # A NESTING SEAM STOPS THE WALK, read off the gen-native mark before any protocol read
                # — the fence `mergeTypes` already has. `(evalModuleTree …).type` refuses `functor`, so
                # asking it `importedCarried` would throw on a warm read that cold serves. Its own
                # truthful answer is `nestedTypes = { }` (it wraps no element type), and a nested
                # tree's eval is always cold, the same boundary provenance draws.
                below =
                  loc: ty: v:
                  if !(isAttrs ty) then
                    [ ]
                  else
                    let
                      element = interface.importedCarried "element" ty;
                      # Where the type's own `declares` puts its element: `loc` for a wrapper, one
                      # segment below for a container, `null` for a type carrying no single element.
                      elementAt = interface.importedElementPrefix ty loc;
                    in
                    # AN ELEMENT THAT CARRIES NOTHING declares no instance at any depth (`listOf str`,
                    # `attrsOf raw`, `nullOr str`), so neither the value nor the type's level is read.
                    if
                      element != null
                      && interface.importedCarried "element" element == null
                      && (interface.importedSubstructure element).modules == null
                    then
                      [ ]
                    # A WRAPPER THAT ADDS NO PATH LEVEL (gen's `nullOr`, any type whose `declares`
                    # hands its element the same prefix) holds its element's value AT
                    # this position, so it is re-entered here with the element type rather than
                    # iterated: the value's keys are the element's own options, not entries.
                    else if element != null && elementAt == loc then
                      below loc element v
                    # AN ELEMENT WHOSE POSITION THE TYPE DOES NOT STATE: the type carries an element but
                    # has no rebuild to ask where it sits — a raw foreign record (nixpkgs' `listOf`,
                    # `nullOr`, `uniq`, …), or one that crossed stating its own relation and so owes no
                    # `recarry`. Wrapper and container cannot be told apart, and either guess reads the
                    # wrong level; the functor payload would answer only by being read for what the type
                    # carries, which it does not state. So its entries are not walked: a moved identity
                    # there is served warm, equal to cold. The module-set arm below is not a fallback
                    # either: it would hand the ELEMENT's declarations to the container's value at the
                    # container's own loc, and read an entry name as an instance.
                    else if element != null && elementAt == null then
                      [ ]
                    else if element != null then
                      # A container: one level into the VALUE's keys or indices, each with the element
                      # type. Asked FIRST, because a container's module set IS its element's — a
                      # registry would otherwise answer the module-set arm below and skip the key level
                      # its instances live at.
                      #
                      # ── ONE EXPANSION FOR THE WHOLE CONTAINER, AT THE PLACEHOLDER ────────────────
                      # Handing every key the element DESCRIPTOR re-enters the module-set arm below at
                      # that key's own loc, and `substructure.declares` is a nested `evalModuleTree`
                      # TAKING THE PREFIX — so the element's entire declaration eval re-runs once per
                      # ENTRY and Nix shares nothing between the applications. On a registry that is
                      # the dominant cost of this whole walk, and it buys nothing: what a container's
                      # element declares does not vary with the key, and every vocabulary that answers
                      # this question says so itself. `attrsOf`/`listOf` expose the element's surface
                      # under a LITERAL PLACEHOLDER segment (`lib/types.nix:366` and `:324`), and
                      # nixpkgs' `getSubOptions` appends the same two placeholders — which is what
                      # makes the hoist legible across `interface` rather than a gen-side shortcut.
                      # Expanding at `loc ++ [ placeholder ]` is therefore the DECLARATION STRATUM's
                      # own coordinate for this position, bound once here and shared by every entry;
                      # the per-key coordinate stays on `loc`, which is what the map is keyed by.
                      #
                      # The element's own answer is asked, not the container's, and only when the
                      # element is not ITSELF a container: a nested container's expansion would append
                      # a second placeholder and answer for the element's element, one level below the
                      # keys this arm is walking. That case keeps the descriptor and re-hoists at its
                      # own level. A foreign element is asked where its module set sits, as the
                      # module-set arm below asks, at the placeholder coordinate its declaration was
                      # stamped at: one forwarding its set to a level further down (a `coercedTo` over
                      # a `listOf`, a stripped `listOf`) holds no instance at the entry, and its entries
                      # are not walked.
                      let
                        edAt =
                          ph:
                          let
                            elemSub = interface.importedSubstructure element;
                          in
                          if interface.importedCarried "element" element != null || elemSub.modules == null then
                            elemDecl element
                          else
                            let
                              d = interface.importedWalkDeclares element elemSub (loc ++ [ ph ]);
                            in
                            if element ? substructure || interface.importedHeldAt (loc ++ [ ph ]) d then d else { };
                      in
                      if isAttrs v then
                        let
                          ed = edAt "<name>";
                        in
                        concatMap (k: go (loc ++ [ k ]) ed v.${k}) (attrNames v)
                      else if isList v then
                        let
                          ed = edAt "*";
                        in
                        concatLists (prelude.imap0 (i: x: go (loc ++ [ (toString i) ]) ed x) v)
                      else
                        [ ]
                    else
                      let
                        sub = interface.importedSubstructure ty;
                      in
                      # A type naming a module set: expand what it DECLARES and re-enter the lockstep
                      # descent at the same loc. `substructure.declares` runs a nested `evalModuleTree`
                      # with no defs supplied, so the expansion is a declaration-side spine eval and no
                      # instance-authored value is forced.
                      if sub.modules == null then
                        [ ]
                      else
                        let
                          decl = interface.importedWalkDeclares ty sub loc;
                        in
                        # A gen record states its module set by its own construction; a foreign one is
                        # asked where the set sits, and one holding it below its position is not walked.
                        if ty ? substructure || interface.importedHeldAt loc decl then go loc decl v else [ ];
                entries = go [ ] declTree cfg;
                merged = listToAttrs entries;
              in
              # The LAST entry of a name wins, as a `//` fold keeps it, and `listToAttrs` keeps the first:
              # two locs can print one name, since `showOption` prints a `<…>` segment verbatim. Only a
              # map that lost an entry to such a name is rebuilt reversed.
              if length (attrNames merged) == length entries then merged else listToAttrs (reverse entries)
            )
              allOptions
              uncheckedConfig;

          identityHeld =
            if !warmActive then
              [ ]
            else
              decision.identitiesHeld
                {
                  # Lazy, and read only inside the refusal — see gen-memo's note on the same argument.
                  remerged = attrNames warmDecision.remerged;
                }
                {
                  # EACH CONFIG IS WALKED WITH ITS OWN TREE. `warmFrom` is a prior result record, and its
                  # map is its own `warmDecision.priorIdentities`, walked over its own tree once and shared by
                  # every warm evaluation started from it, so the prior's minted instances are not re-walked
                  # by each evaluation started from it.
                  # Using `allOptions` for both would be wrong and silently so: a decl-side edit that
                  # ADDS an option is the discrimination the warm path exists to make, and one that
                  # REMOVES an option leaves the next tree under-describing the prior config.
                  priorIdentities = warmFrom.warmDecision.priorIdentities;
                  # THIS evaluation's map, the `let` binding above (the set is not recursive), read
                  # after the orphan check as `config` is: `uncheckedConfig` after `_orphanCheck`
                  nextIdentities = builtins.seq _orphanCheck priorIdentities;
                };

        in
        {
          inherit
            config
            identityHeld
            moduleConfig
            moduleArgs
            provenance
            undeclared
            deprecations
            freeformConfig
            freeformProv
            warmDecision
            ;
          optionDefs = {
            defs = realized.typeDefs;
            # The key list is private. Publish the same declared tree on both doors.
            realized =
              let
                tree = if knot.stock or false then realized else realized // { value = declaredConfig; };
              in
              if
                knot.verify or false
                || !(freeform ? verify && !((knot.mode or null) == "projection" || (self.projection or false)))
                || !(freeformConfigCold ? judged)
              then
                tree
              else
                freeformConfigCold.judged tree;
            values = declaredConfig;
            # What the whole-value judgement (`lib/types.nix` `verifyValue`) reads beside them, bound to the
            # evaluation's own values: the declared tree, and the definitions no declared option owns with the
            # freeform type that folds them.
            inherit allOptions freeform topDefs;
            # The evaluated half of the engine's own `_module` records (`moduleOwn.serve`), read only
            # where a record is served: each key's value off the module-visible view, and the
            # definitions nixpkgs' option for it reads. `check` is an option of `realized` wherever a
            # module or the door touches `_module`, and its default alone otherwise.
            moduleOwn =
              let
                # the engine's own arguments, nixpkgs' `internalModule` definition, before a module's
                # definition of one merges over it: the record's definition list, the served values
                # (`moduleConfig`) and the published `extendModules` read this one binding
                engine = {
                  extendModules =
                    let
                      s0 = specialArgs;
                      p0 = prefix;
                    in
                    e@{
                      modules ? [ ],
                      specialArgs ? { },
                      prefix ? [ ],
                    }:
                    (
                      if knot.stock or false then
                        knot.evalModuleTreeWith or (evalModuleTreeWith (knotRoot // { stock = true; }))
                      else
                        evalModuleTreeWith knotRoot
                    )
                      true
                      false
                      (
                        {
                          # nixpkgs' `regularModules ++ modules`: the published module set, extended. The set is
                          # `typeOver`'s `moduleSet`, restated so the extension builds no type to read it, and binds
                          # nothing outside this call
                          modules =
                            (
                              let
                                located =
                                  if root == null then
                                    (ms: ms)
                                  else
                                    map (m: {
                                      _file = root._file;
                                      imports = [ m ];
                                    });
                              in
                              if knot.positioned then
                                [ namePlaceholderModule ]
                                ++ located (take result._own.nOwn modList)
                                ++ [ (positionModule p0) ]
                                ++ drop result._own.nOwn modList
                              else if result._own.holds then
                                [ namePlaceholderModule ] ++ located (prelude.init modList)
                              else if root != null then
                                throw "gen-merge: an evaluation located by its importer (`root') is neither positioned nor closed by the name placeholder, so its module set has no place for the name modules and is not published"
                              else
                                modList
                            )
                            ++ modules;
                          specialArgs = s0 // specialArgs;
                          prefix = if e ? prefix then prefix else p0;
                          inherit check coreShortCircuit;
                        }
                        // (if class == null then { } else { inherit class; })
                        // (if request ? instance then { inherit instance; } else { })
                      );
                  # nixpkgs' `moduleType`: this evaluation's module set as a type, whose fold over no
                  # definitions is a child of this evaluation (`typeOver`)
                  moduleType = typeOver result;
                };
                # GATE PROBE: the four values off their own bindings, never through `moduleConfig`
                m = {
                  # the module-defined set, read off its own binding, beside the served `extendModules`
                  # (a thunk until read, so a module gating on this record's keys does not reach `config`)
                  args =
                    if any overridden pushed then
                      moduleArgs
                    else
                      (
                        if allOptions ? _module || !knot.positioned then
                          moduleArgs
                        else
                          moduleArgs // { name = positionNameOf prefix moduleArgs pushed; }
                      )
                      // {
                        inherit (moduleConfig._module.args) extendModules moduleType;
                      };
                  check = (declaredConfig._module or { }).check or (check == null || check) || inherited;
                  freeformType = freeform;
                  specialArgs =
                    if allOptions ? _module then
                      moduleOwnSpecialArgs (
                        prefix
                        ++ [
                          "_module"
                          "specialArgs"
                        ]
                      ) (moduleOwnSites sitesAt prefix allOptions null "specialArgs") specialArgs
                    else
                      specialArgs;
                };
                realizedCheck = (realized.typeDefs._module or { }).check or null;
                # in nixpkgs' definition order, the module list reversed
                ff = moduleOwn.winners (
                  reverse (
                    map (c: {
                      file = c._file;
                      value = c.type;
                    }) (filter (c: c.type != null) freeformDeclared)
                  )
                );
              in
              {
                inherit engine;
                args = {
                  value = m.args;
                }
                // moduleOwn.winners (
                  moduleOwn.definitions {
                    inherit
                      flat
                      modList
                      callM
                      pushed
                      root
                      ;
                    inherit (knot) positioned;
                    inherit (result._own) holds nOwn;
                    name = (positionArgsAt prefix).name;
                    internal = engine;
                  }
                );
                check =
                  if realizedCheck == null then
                    {
                      value = m.check;
                      defs = [
                        {
                          file = moduleOwn.file;
                          value = true;
                        }
                      ];
                      prio = 1500;
                    }
                  else
                    {
                      value = m.check;
                      defs = map (d: {
                        inherit (d) value;
                        file = if d.file == "<default>" then moduleOwn.file else d.file;
                      }) realizedCheck;
                      prio =
                        let
                          p = provenance._module.check.priority;
                        in
                        if p == null then 9999 else p;
                    };
                freeformType = {
                  value = m.freeformType;
                }
                // (
                  if ff.defs == [ ] then
                    {
                      defs = [
                        {
                          file = moduleOwn.file;
                          value = null;
                        }
                      ];
                      prio = 1500;
                    }
                  else
                    ff
                );
                specialArgs = {
                  value = m.specialArgs;
                  defs = [
                    {
                      file = moduleOwn.file;
                      value = specialArgs;
                    }
                  ];
                  prio = 100;
                };
              };
          };
          options = allOptions;
          # THE NESTED POSITIONS OF THIS TREE: one group per declared
          # option, in declaration order, and one for the freeform plane, last. Read by the minting
          # knot alone, and built only on an evaluation that mints.
          # THE MODULE GRAPH OF THIS TREE: the closure the family `nta.modules` mints
          # from, one node per entry, and only when the family is read (`knotModules`).
          _flat = flat;
          # this evaluation's declaration-site trie, which the published `options` serve from
          _sitesAt = sitesAt;
          # this evaluation's resolution levels, whose `raw` the level that drives it reads (`steps`); the
          # record holds `levels` itself, since a selection here would cost a thunk on every evaluation
          _levels = levels;
          _modList = modList;
          # The top level as the `_module.args` record groups it, read by the record and by the published
          # module set (`typeOver`), so the two place the name modules by one derivation: how many leading
          # modules are the type's own (`nOwn`), and whether the last is the name placeholder (`holds`). An
          # inner child's seeds are its position's definitions, the trailing top-level modules; the export
          # bridge's child's are on its knot (`nestedTreeAt`). `holds` is the knot's too (`closedTree`):
          # comparing the last module by `==` would force its values in the evaluator's symbol order.
          _own =
            let
              nTop = length modList;
              seeds =
                if knot.inner && knot.positioned then
                  length (self.getHostAt "positions").defs
                else
                  knot.seeds or null;
            in
            {
              holds = knot.closed;
              nOwn =
                if seeds != null then
                  nTop - seeds
                else if knot.positioned then
                  0
                else
                  nTop;
            };
          _root = root;
          _callM = callM;
          _nested =
            if knot.mints then
              nestedGroups (
                {
                  inherit
                    prefix
                    carried
                    strict
                    sitesAt
                    ;
                  # A child's own run is on its position record; a root counts `0` (item 4).
                  emptyRun = if knot.inner then (self.getHostAt "positions").emptyRun else 0;
                  # This evaluation's own type, the member of its `type` position, and that child read
                  # off this node (`evAt`'s read).
                  selfType = typeOver result;
                  emptySelf = self.getNta "type" "empty" "[]" knotAttr;
                  anchors =
                    let
                      parentPos = if knot.inner then self.getHostAt "positions" else null;
                      seeds = if knot.positioned then seedDeclAts.localSeeds parentPos else [ ];
                    in
                    if parentPos == null && knot ? open then
                      let
                        own = seedDeclAts.declAnchorOf result parentPos seeds;
                      in
                      i: knot.open ++ own i
                    else
                      seedDeclAts.declAnchorOf result parentPos seeds;
                  tree = realized;
                  normalize =
                    if coreShortCircuit then
                      map (d: if isCoreValue d.value then d // { value = d.value.values; } else d)
                    else
                      defs: defs;
                  freeform = {
                    declared = freeformDeclared != [ ];
                    type = freeform;
                    defs =
                      if freeform == null || realized.unmatched == [ ] then
                        [ ]
                      else
                        coalesceUnmatched true (length topDefs) realized.unmatched;
                  };
                }
                // (if knot.stock or false then { stock = true; } else { })
              )
            else
              null;
        }
      );
      result = knot.drive body;
    in
    # A CHILD of the one evaluation is its knot's own node, so its evaluation is the BODY, which the
    # child applies to its reader and its own attribute (`childTree`): the evaluation that holds it
    # reads `config` and `undeclared` off that record, and nothing reads the rest of the published one.
    if knot.inner then
      body
    else if knot.declares or false then
      # The stratum-1 door (`declaredOptions`): the value path's declarations stamped as `declarationsOf` stamps
      # them, each record's type nixpkgs' fixup as `.options`' is. Bound here, so the value path pays nothing.
      let
        # the entries carry `content`, never an `options` thunk: only the trie reads their options (`declaringSitesAt`)
        sitesAt = declaringSitesAt (length prefix) (
          prelude.imap0 (
            i:
            { _file, content, ... }:
            {
              idx = i;
              file = _file;
              inherit content;
            }
          ) result._flat
        );
        # each leaf's type is `servedType`'s
        serveStampedTypes =
          loc: tree:
          mapAttrs (
            k: v:
            let
              lk = loc ++ [ k ];
            in
            if isOptLeaf v then
              v // { type = servedType (reverse (sitesAt lk)) v; }
            else if v ? _type || (v ? type && v ? outPath && v.type == "derivation") then
              v
            else
              serveStampedTypes lk v
          ) tree;
        # the four `_module` records typed as `moduleOwn.serve` types them: the engine's stated type, else a
        # re-declaration's, else nixpkgs' `fixupOptionType` default
        typed =
          stamped:
          if isOptLeaf (stamped._module or { }) then
            stamped
          else
            stamped
            // {
              _module =
                stamped._module
                // mapAttrs (
                  k: _:
                  stamped._module.${k}
                  // {
                    type = (moduleOwn.options prefix).${k}.type or stamped._module.${k}.type or strategies.unspecified;
                  }
                ) moduleOwnDecls;
            };
      in
      typed (
        moduleOwn.stamp prefix (serveStampedTypes prefix (stampOptions sitesAt prefix result.options))
      )
    else
      {
        # ── the refusal's forcing sites: `config` here, `options` and `_module` below ─────────────
        # Interposed on the EXPORTED config, never on `result.config`. The two are the same value, and
        # the difference is who reads which: modules inside the fixpoint see `result.moduleConfig`,
        # which is built FROM the unchecked config, so seq-ing the identity verdict onto the inner binding
        # would make a module's ordinary `config.x` read force a walk over the config that read is
        # helping to produce — infinite recursion, not a refusal. Out here nothing in the fixpoint can
        # reach it, and every consumer of a warm re-compose goes through this attribute.
        #
        # Cold costs nothing: `identityHeld` is `[ ]` without touching either config.
        config = builtins.seq result.identityHeld result.config;
        _type = "configuration";
        inherit class;
        # nixpkgs' `extendModules`, which forces no fixpoint. A positioned evaluation's extension places its
        # name modules by the served `_own` grouping, so it reads the engine's own binding. Any other
        # evaluation's module set is closed by the name placeholder exactly when its knot states it
        # (`closedTree`, what `_own.holds` reads), so an evaluation that is only extended (nixpkgs'
        # `submoduleWith` docs, `base.extendModules`) drives no knot. Restated from the engine's binding,
        # whose module argument keeps reading the served `_own`, so that neither binds a name per evaluation.
        extendModules =
          if knot.positioned then
            result.optionDefs.moduleOwn.engine.extendModules
          else
            let
              s0 = specialArgs;
              p0 = prefix;
            in
            e@{
              modules ? [ ],
              specialArgs ? { },
              prefix ? [ ],
            }:
            (
              if knot.stock or false then
                knot.evalModuleTreeWith or (evalModuleTreeWith (knotRoot // { stock = true; }))
              else
                evalModuleTreeWith knotRoot
            )
              true
              false
              (
                {
                  modules =
                    (
                      if knot.closed then
                        [ namePlaceholderModule ]
                        ++ (
                          if root == null then
                            prelude.init modList
                          else
                            map (m: {
                              _file = root._file;
                              imports = [ m ];
                            }) (prelude.init modList)
                        )
                      else if root != null then
                        throw "gen-merge: an evaluation located by its importer (`root') is neither positioned nor closed by the name placeholder, so its module set has no place for the name modules and is not published"
                      else
                        modList
                    )
                    ++ modules;
                  specialArgs = s0 // specialArgs;
                  prefix = if e ? prefix then prefix else p0;
                  inherit check coreShortCircuit;
                }
                // (if class == null then { } else { inherit class; })
                // (if request ? instance then { inherit instance; } else { })
              );
        # nixpkgs' `graph`: `toGraph` over `collectStructuredModules`, the import TREE (one node per occurrence), over
        # this tree's identity-keyed import levels. key: a path's string, else `key`, else `<parent>:anon-<n>`; file:
        # `_file`, else the path, else the parent's. `disabled`: the key is in the set the collection removed by
        # (`removal.walk.keysOfTree`), bound once, and a tree that removed nothing is built with `false`.
        graph =
          let
            dis = removal.walk.keysOfTree specialArgs result._callM result._flat modList;
            mark =
              n:
              n
              // {
                disabled = dis ? ${builtins.unsafeDiscardStringContext n.key};
                imports = map mark n.imports;
              };
            go =
              parent: n:
              let
                m = result._callM n.m0;
                isPath = builtins.isPath n.m0 || isPathString n.m0;
                file = toString (m._file or (if isPath then n.m0 else parent.file));
                key = toString (
                  m.key or (if isPath then toString n.m0 else "${parent.key}:anon-${toString (n.i + 1)}")
                );
              in
              {
                inherit key file;
                imports = map (go { inherit file key; }) n.next;
                disabled = false;
              };
          in
          builtins.seq result._flat (
            (if dis == { } then (x: x) else map mark) (
              map (go {
                file = "<unknown-file>";
                key = "";
              }) (moduleTop result._callM modList).roots
            )
          );
        options =
          # Read through this evaluation's refusal, as nixpkgs' `options = checked options`: `result.config`'s
          # WHNF is `_orphanCheck`.
          builtins.seq result.config moduleOwn.serve prefix result.optionDefs.moduleOwn (
            serveOptions result._sitesAt prefix result.provenance result.optionDefs.defs
              (builtins.seq result.identityHeld result.optionDefs.values)
              result.options
          );
        # nixpkgs' `_module = checked config._module`: the module-visible `_module` its modules read,
        # behind the same refusal.
        _module = builtins.seq result.config result.moduleConfig._module;
        # The attributes carrying a definition VALUE are read through the refusal the exported `config`
        # carries (its identity verdict, then `_orphanCheck`), as `options` is: serving one where `config`
        # refuses would serve a value no check enforced (ADR-0039 (b′)).
        optionDefs = builtins.seq result.identityHeld (
          builtins.seq result.config (
            if result.optionDefs.freeform ? verify then
              result.optionDefs
              // {
                topDefs = builtins.seq result.optionDefs.realized result.optionDefs.topDefs;
              }
            else
              result.optionDefs
          )
        );
        freeformConfig = builtins.seq result.identityHeld (
          builtins.seq result.config result.freeformConfig
        );
        # The memoization decision trace (spec §4); `mode = "cold"` on a plain compose (no warmFrom). Only
        # `uncheckedConfig` carries values; the rest is the decision's metadata, served as it is.
        warmDecision = result.warmDecision // {
          uncheckedConfig = builtins.seq result.identityHeld (
            builtins.seq result.config result.warmDecision.uncheckedConfig
          );
          # the prior identity map carries instance values too, so it is read through the same refusal
          priorIdentities = builtins.seq result.identityHeld (
            builtins.seq result.config result.warmDecision.priorIdentities
          );
          # The warm continuation, an internal memo field: the published door over `o`, warm-started from
          # THIS evaluation's own record, unread through its refusal, so a prior's refusal is never the
          # next evaluation's and reading it forces nothing. It refuses what the door refuses, so
          # `next o m` is `evalModuleTree (o // { warmFrom = r; }) m`: it returns an evaluation and never
          # a value of this one, and what that evaluation serves is read through ITS refusal and equals
          # its cold evaluation (ADR-0008 item 2). The record carries no `next`, so the door runs the
          # engine over it.
          next = o: evalModuleTree (o // { warmFrom = result; });
        };
        # Metadata only, served past the refusal: what the engine read and from where is a different
        # question from whether it checks (see `undeclared`).
        inherit (result)
          provenance
          # The unmatched definitions this eval did not merge into `config`, the REFUSED ones included —
          # `check` does not gate it (see above) — empty whenever a freeformType absorbed them, and empty
          # for a fully-declared config.
          undeclared
          # The declared options of this eval whose TYPE carries a `deprecationMessage`, each with the
          # message, the type's name and the files that declared the option — empty when no declared
          # type is deprecated, which is the ordinary case.
          deprecations
          # The freeform layer's provenance, an internal memo field (a chained warm re-eval reuses the
          # prior's freeform layers through `warmDecision.next`).
          freeformProv
          ;
        # The tree AS a type — lets a parent tree nest this one (submodule recursion / freeform). Nested
        # evals are always COLD (no `warmFrom` threaded) — a documented boundary, like provenance's.
        #
        # ── AN OPTION TYPE, BUILT AT THE CROSSING SITE ─────────
        # The value is a type of the vocabulary's own kind, built by `strategies.defineType` exactly as
        # `submodule` is (`lib/types.nix` `mkSubmodule`): a fold, a domain, a carried module set and its
        # rebuild, a relation, and the substructure triple. `defineType` is the one crossing site, so
        # the type answers the whole foreign protocol by derivation (`lib/interface.nix` `exportType`),
        # and a real `lib.evalModules` mounts it: bare, inside every member-taking combinator, and in
        # its docs.
        #
        #   * THE NAME IS `submodule`, nixpkgs' name for a type whose definitions are modules: nixpkgs
        #     merges raw sub-option declarations into an option whose type is named `submodule`
        #     (`mergeModules'`), and its container phrases and refusals name it so. The name carries
        #     nixpkgs' `submoduleWith` payload with it (`exportType`, role `moduleSet`), whose
        #     `shorthandOnlyDefinesConfig` is `false` here: every definition is read as a module, as
        #     the reference `(evalModules …).type` reads it. `submodule` states `true`, and each
        #     relation refuses the other's datum by name, as nixpkgs refuses two such declarations.
        #   * THE RELATION unions in authored order (`pm ++ modList`), as nixpkgs' `binOp` does, and
        #     merges `specialArgs` by `//`, refusing a key both state.
        #   * THE FREEFORM DATUM is this evaluation's resolved freeform type, `unroledNested`, derived
        #     from the published closure (`_flat`) by the body's own functions when the type is read,
        #     never carried as a field of every evaluation result.
        #   * `getSubOptions` is the tree's declarations under the foreign prefix, a standalone
        #     evaluation (`evalModuleTreeUnchecked`), as nixpkgs' `extendModules { prefix }` is, so it
        #     evaluates its own nested trees, whose records are the evaluated ones (`serveOptions`).
        type = typeOver result;
      }
      // (if (knot.mode or null) == "expose" then { inherit (result) _evaluation; } else { });
  # The published door's engine: a ROOT evaluation, which mints its nested positions.
  evalModuleTreeUnchecked = evalModuleTreeWith knotRoot true false;
  # The same, with the gen-scope evaluation on the result as `_evaluation` (this library's suites).
  evalModuleTreeExposed =
    let
      knotExposed = {
        partial = false;
        mints = true;
        mode = "expose";
        inner = false;
        positioned = false;
        closed = false;
        drive = driveKnotMinting true;
      };
    in
    evalModuleTreeWith knotExposed true false;
  # The root evaluation, and a NESTED one made by a nesting type's called fold (`lib/types.nix`
  # `submodule`), which mints nothing because its tree is a position of the evaluation that holds it,
  # each over a module set its caller closes with the name placeholder.
  evalModuleTreeClosed = closedRoot true false;
  evalModuleTreeNestedClosed =
    let
      knotNested = {
        partial = false;
        mints = false;
        mode = "serve";
        inner = false;
        positioned = false;
        closed = false;
        drive = driveKnot;
      };
    in
    closedTree knotNested true false;

  # The published door is OPTIONS FIRST, `modules` LAST: the closed options
  # set is a `prelude.door`, refused by name and catchably at `evalModuleTree opts`'s own WHNF, so
  # `evalModuleTree { specialArgs = …; }` is a value a caller can map over module lists. The module
  # list is the subject, a positional operand with no field contract. The `{ }` options call takes
  # the constructor's fast path and runs no check. The nesting seam and every internal caller call
  # `evalModuleTreeUnchecked` (or `evalModuleTreeWith`) with a record built here, not a caller's.
  evalModuleTreeOptions = [
    "specialArgs"
    "check"
    "prefix"
    "coreShortCircuit"
    "warmFrom"
    "editedModules"
    "class"
  ];
  evalModuleTree =
    if stockSurface then
      prelude.door
        {
          name = "gen-merge.evalModuleTree";
          optional = evalModuleTreeOptions;
        }
        (
          # the stock surface's root knot, bound once per instance and only on a stock-surface instance (a native
          # one allocates nothing here); it names itself, so every evaluation it roots finds it as `knot.root`
          # instead of building its own
          let
            root = knotRoot // {
              stock = true;
              inherit root;
              # its two doors, applied once here, so a site on this surface calls a field instead of passing a
              # knot it builds (an argument expression is a thunk per call)
              evalModuleTreeWith = evalModuleTreeWith root;
              closedTree = closedTree root;
            };
          in
          o: modules:
          # a warm evaluation runs through its prior's own continuation, which holds the prior's unread record;
          # a prior of the other surface is not continued: this door evaluates, and its warm admission falls back cold
          if
            o.warmFrom or null != null
            && o.warmFrom ? warmDecision.next
            && o.warmFrom.warmDecision.__stockSurface or false
          then
            o.warmFrom.warmDecision.next o modules
          else
            evalModuleTreeWith root true false (o // { inherit modules; })
        )
    else
      prelude.door
        {
          name = "gen-merge.evalModuleTree";
          optional = evalModuleTreeOptions;
        }
        (
          o: modules:
          if
            o.warmFrom or null != null
            && o.warmFrom ? warmDecision.next
            && !(o.warmFrom.warmDecision.__stockSurface or false)
          then
            o.warmFrom.warmDecision.next o modules
          else
            evalModuleTreeUnchecked (o // { inherit modules; })
        );
in
{
  # The instance a `submodule` built on this engine states in its `nests` (lib/types.nix `submodule`), one
  # of two literals chosen once per engine and never per construction: the key is present iff the engine
  # was given a `lib`, and its value is never forced here.
  instanceKey = if engine ? lib then { instance = lib; } else { };
  inherit
    evalModuleTree
    # The nested evaluation a nesting type's called fold makes (lib/types.nix): it builds its record
    # literally, so the door's caller check has nothing to decide. Not published.
    evalModuleTreeClosed
    evalModuleTreeNestedClosed
    evalModuleTreeExposed
    # The declared option records alone, without values: the evaluation's own declarations, read
    # off the same knot `evalModuleTree` drives, so the two can never answer differently about which
    # options a module set declares. Public (see lib/default.nix).
    declaredOptions
    mergeDefs
    mergeDefsPublished
    mergeDefsPartial
    # The passes alone, whether a type has a value with no definition, and the freeform definitions as the
    # freeform fold reads them: the whole-value judgement's
    # (lib/types.nix `verifyValue`).
    settledDefs
    hasEmptyValue
    coalesceUnmatched
    mergeOption
    mergeOneOption
    # This engine's own no-`.merge` default — one winner passes, equal winners collapse, unequal
    # winners are refused by option path. Exported for the same reason `mergeTypes` is: a type in
    # lib/types.nix asks the identical question at the identical stratum (`anything`'s
    # non-structural arm, where a "merge" of two scalars degenerates to agree-or-refuse), and one
    # binding is what keeps the vocabulary's answer and the engine's from drifting apart. Internal
    # seam only — the public `lib/default.nix` surface is unchanged.
    mergeLeaf
    # The shared-key "differ" notion, exported for the same reason: `unionAgreeing`'s shared keys
    # and the `withArgs` relation's base arguments (lib/types.nix `mkSubmodule`) ask one question,
    # and one binding keeps the two answers from drifting apart.
    slotsDiffer
    # The per-key union both attrset folds return: `mergeDescriptorDefault` here and the `attrs`
    # type (lib/types.nix). They differ only in the refusal text, which each passes in.
    unionAgreeing
    isDefinedValue
    isDefinedBy
    # The shape-directed default-merge law (nixpkgs `lib.mergeDefaultOption` parity) — a surface
    # BESIDE `mergeLeaf`, which stays this engine's own no-`.merge` default. See the public export
    # in lib/default.nix.
    mergeDefaultOption
    # `types.unspecified`'s fold and `types.optionType`'s (lib/types.nix), the engine's own untyped
    # fold and freeform-type merge, so a served record's type folds as the engine does.
    mergeUntyped
    mergeTypeDefs
    showOption
    setDefaultModuleLocation
    defsAsModules
    # The module question's fourth shape, read by `isModuleValue` and the lint's `collect` as well
    # as the loader, so the admission predicate cannot fall behind what `callM` imports.
    isPathString
    # The module-value domain and the structural fold's domain guard, read by `./types.nix`'s
    # module-valued types and by the tree's own `type`, so the two files state one domain.
    isModuleValue
    refusingOutside
    # The walk's spelling of the door's quantifier, read by the agreement cell beside the door.
    admitsAll
    mkCoreValue
    # `pureModule` (design spec §3 / §5) — the author's clean-module assertion; wraps a function module
    # in the `{ __pureModule = true; __functor = …; }` shape `classifyModule` reads pre-application.
    pureModule
    # Classification/collection predicates shared with the portable-subset lint (lib/lint.nix) so the
    # lint's view of "declared leaf vs group / config-shorthand / imports / decl-tree merge" cannot
    # DRIFT from the engine's. This group is EXACTLY what the lint consumes, and none of it is on the
    # public `lib/default.nix` surface.
    isOptLeaf
    # The module-classification key lists themselves — published on `core` so the
    # public `moduleSyntax` record (lib/default.nix) can be built from the SAME bindings `configOf`
    # enforces with, never a second spelling of them.
    structuringKeys
    moduleDefOf
    # The option names the engine serves beside the declared ones, for the public record of the
    # same name (lib/default.nix), built from the constructors that serve them.
    engineOptionNames
    # The base module argument names the engine supplies, read by `refusingSubmodule` (lib/default.nix).
    baseArgNames
    structuredKeys
    shorthandMetaKeys
    functorRecordKeys
    configOf
    moduleSyntaxChecked
    notAModule
    importsOf
    mergeOptionDecls
    # The guarded pair-merge of two TYPES. It lives here rather than in lib/types.nix because the
    # DECLARATION stratum asks the same question as the ELEMENT stratum, and one binding is what
    # keeps their answers identical; lib/types.nix consumes it back through this seam.
    mergeTypes
    # The same relation answering with its REASON — for a caller that reports rather than dispatches.
    mergeTypesReason
    # Their descent past the pre-flight, for a relation's own recursion (`lib/types.nix`
    # `mergeElemTypes`): an operand there is a sub-tree of one the entry already walked.
    mergeTypesWithin
    mergeTypesReasonWithin
    # The nested tree's door and the engine's threaded twin: the
    # containers in `./types.nix` fold each element through the twin, and the suites read the door.
    nestedTreeAt
    emptyTreeAt
    mergeDefsThreaded
    mergeDefsThreadedPartial
    # The step-free containers' element fold over resolved definitions (`mergeDefsResolved`).
    mergeDefsResolved
    readsMintedNode
    calledNestingRefusal
    noCheckForDocsModule
    # The nixpkgs `optionType` PROTOCOL BOUNDARY (lib/interface.nix), reached through this seam by
    # everything above it — the type vocabulary exports through it, this engine reads foreign types
    # through it, and the public surface stamps through it. ONE binding, so the library cannot hold
    # two views of what the foreign protocol says.
    interface
    # Warm re-eval decision layer (design spec §§1-2) — the pure `warmDecide` predicate and its footprint
    # helpers, and `moduleKeyOf`, the identity rule the lint shares. On the internal core seam only;
    # the splice EXECUTION rides `evalModuleTree`.
    moduleKeyOf
    warmDecide
    moduleDefFootprint
    ;
}
