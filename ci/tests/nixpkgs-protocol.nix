# nixpkgs optionType PROTOCOL completion — gen-merge types mount inside a REAL nixpkgs `lib.evalModules`.
#
# The FORWARD boundary (compat-nixpkgs-types.nix pins the REVERSE: nixpkgs types run INSIDE gen-merge).
# This is the ship-gate seam: gen-schema injects gen-merge-typed options — mkIdentityModule's `id_hash`
# (`types.str`), mkStrictModule's freeform (`attrsOf anything`) — into an instance submodule that a
# consumer (nix-config's `mkInstanceRegistry` in flake-parts) evaluates with NIXPKGS. Before the protocol
# completion those types carried only the merge half, so nixpkgs' module system threw
# `error: attribute 'deprecationMessage' missing` reading the type. gen-merge now stamps the full
# nixpkgs optionType shape (purely, no nixpkgs import) so the SAME type value serves both engines.
{
  evalRequest,
  genMerge,
  genTypes,
  nixpkgsLib,
  interface,
  genMergeCore,
  genMergeWithLib,
  ...
}:
let
  gmT = genMerge.types;
  prefixed = k: builtins.substring 0 1 k == "_";

  # Mount a gen-merge-typed option in a REAL nixpkgs `lib.evalModules` (the exact corpus path: a nixpkgs
  # option whose `type` is a gen-merge type), read back the resolved config value.
  mount =
    type: def:
    (nixpkgsLib.evalModules {
      modules = [
        { options.x = nixpkgsLib.mkOption { inherit type; }; }
        { config.x = def; }
      ];
    }).config.x;

  # The 14-field nixpkgs `mkOptionType` protocol (lib/types.nix at the corpus pin).
  protocolFields = [
    "_type"
    "name"
    "description"
    "descriptionClass"
    "deprecationMessage"
    "check"
    "merge"
    "emptyValue"
    "getSubOptions"
    "getSubModules"
    "substSubModules"
    "typeMerge"
    "nestedTypes"
    "functor"
  ];
  hasAll = t: builtins.all (f: t ? ${f}) protocolFields;

  # ── the completed record's EXACT key set ─────────────────────────────────────────────────────────
  # `hasAll` is a PRESENCE predicate: it says the 14 protocol fields are there and says nothing about
  # what else is. Under it a stray key lands green, so "the suite stayed green" is not evidence that the
  # completion's surface is what it was intended to be. The cells below supply the missing half.
  #
  # The oracle is RELATIONAL and both sides are PINNED: `completedKeysBefore` is the base key set each
  # class carries, and `substrateKeys` is what the export adds beside it. The assertion is that today's
  # exported type is exactly those two sets, per class. Pinning the RELATION rather than the absolute
  # set is what makes it useful in both directions — a stray key fails as `extra`, a protocol field
  # lost to a refactor fails as `missing`.
  #
  # ★ THE BASE IS EXACTLY THE FOREIGN PROTOCOL, PARTITIONED BY VOCABULARY RATHER THAN BY WHERE A KEY
  # WAS FIRST PINNED. For the three classes built from an INJECTED gen-types leaf, the completed
  # record ALSO carries that library's own fields — `__mint`, `__name`, `__sealed`, `verify` — which are
  # not protocol names at all: they ride onto the gen record through the import environment's
  # passthrough (`lib/interface.nix` `importType` removes the protocol names and the marker, and
  # carries everything else across untouched) and out again on the export. A gen-types field appearing
  # here is the passthrough working, not a leak — so it belongs beside the other substrate fields in
  # `substrateKeys.leaf`, not folded into the foreign base. With the four moved, `completedKeysBefore`
  # is the protocol's fourteen (`protocolFields`) UNCHANGED, per class, and is derived as exactly that
  # below rather than restated as a ~250-line table: the base was never fourteen-per-class BY
  # COINCIDENCE, it is fourteen BY DEFINITION, and a table that duplicated the same fourteen names
  # thirteen times could drift from `protocolFields` without either side noticing.
  #
  # ★ THE HAZARD THIS PARTITION CARRIES: `completedKeysBefore` and `substrateKeys` are complementary in
  # `test-completed-attrnames-exact` below — a key wrongly left on one side and also claimed on the
  # other cancels out arithmetically (18 = 14+4 partitions the same 18 keys as 18 = 18+0 would), which
  # is exactly how the pre-repartition table stayed green while mis-describing where the four gen-types
  # fields belonged. `test-control-mispartitioned-substrate-key-reddens` arms the discrimination: it
  # rebuilds the wrong (pre-repartition-shaped) base for one class and asserts it no longer agrees with
  # `substrateKeys`, so a future silent re-introduction of the same mistake fails a cell instead of
  # passing one.
  #
  # ★ THE BASE MOVED ONCE BEFORE, AND IT MOVED BY SUBTRACTION: the containers used to carry a bare
  # `elemType` beside the introspection alias that states the same thing, and the export is now derived
  # from the gen record's own `carries` instead. One key, in one direction, restated here rather than
  # absorbed by loosening the predicate.
  without = xs: ys: builtins.filter (k: !(builtins.elem k ys)) xs;
  keysOf = builtins.attrNames;

  # EVERYTHING ON AN EXPORTED TYPE THAT IS NOT ONE OF THE FOURTEEN. Pinned per class for the same
  # reason the foreign half is: a field silently gained or lost changes what the translation is made
  # of, and a source that moved unnoticed is the shape this whole seam exists to make visible.
  #
  # ★ IT IS NOT ALL SUBSTRATE, AND SAYING SO WOULD BE WRONG IN THE DIRECTION THAT MISLEADS. Every
  # class below includes `_protoLeafMerge`, `_checkWitness` and
  # `_substSubModulesWitness`, which the boundary
  # MINTS (`interface.nix`, `_protoLeafMerge`, true exactly where `t` has no `mergeDefs`) and is never handed — a reader
  # told this set is "what the boundary is handed" would conclude `mkType` stamps the marker, which
  # it does not. The rest of each
  # list IS gen's own record, and `test-the-fourteen-are-minted-at-the-boundary-and-nowhere-else`
  # (ci/tests/interface.nix) is where the handed-versus-minted split is asserted rather than described.
  substrateKeys =
    let
      # A leaf brings a domain predicate and nothing else; its substructure and empty answer are the
      # leaf ones, stated rather than inherited. `__mint`/`__name`/`__nameWithin`/`__payload`/
      # `__sealed`/`verify` are gen-types' own fields riding the import-environment passthrough (see the header comment
      # above) — substrate, not foreign protocol, so they belong here rather than in
      # `completedKeysBefore`.
      leaf = [
        "__mint"
        "__name"
        "__nameWithin"
        "__payload"
        "__phraseWithin"
        "__sealed"
        "__stampReads"
        "__typeSelf"
        "__witness"
        "_checkWitness"
        "_protoLeafMerge"
        "_substSubModulesWitness"
        "substructure"
        "typeMergeRel"
        "verify"
        "whenEmpty"
      ];
      # A declared gain: a composite's identity fields, built by gen-types'
      # exported identity half (`mkIdentity`), and the completion stamp's slot. `__okAt` rides only
      # a composite with a type member, so `submodule` (whose module set is sealed) has none.
      minted = [
        "__mint"
        "__payload"
        "__sealed"
        "__stampReads"
        "__typeSelf"
        "__witness"
      ];
      sorted = builtins.sort builtins.lessThan;
      # A type parameterised by one thing: what it carries, how to rebuild it over another, its own
      # domain, its own fold, its own relation.
      wrapper = sorted (
        minted
        ++ [ "__okAt" ]
        ++ [
          "__phraseWithin"
          "_checkWitness"
          "_protoLeafMerge"
          "_substSubModulesWitness"
          "admits"
          "carries"
          "mergeDefs"
          "recarry"
          # A declared gain: a container's element positions (`split`)
          "split"
          "substructure"
          "typeMergeRel"
          "whenEmpty"
        ]
      );
      submodule = sorted (
        minted
        ++ [
          "__phraseWithin"
          "_checkWitness"
          "_protoLeafMerge"
          "_substSubModulesWitness"
          "admits"
          "carries"
          "mergeDefs"
          # A declared gain: the nested tree stated as data (`nests`)
          "nests"
          "recarry"
          # How a definition is read (as config), which the
          # module-set payload publishes and the relation keys on, and the resolved freeform type
          "shorthandOnlyDefinesConfig"
          "specialArgs"
          "substructure"
          "typeMergeRel"
          "unroledNested"
          "whenEmpty"
          "withArgs"
        ]
      );
    in
    {
      str = leaf;
      int = leaf;
      bool = leaf;
      raw = [
        "__phraseWithin"
        "_checkWitness"
        "_protoLeafMerge"
        "_substSubModulesWitness"
        "typeMergeRel"
      ];
      anything = [
        "__phraseWithin"
        "_checkWitness"
        "_protoLeafMerge"
        "_substSubModulesWitness"
        "mergeDefs"
        "typeMergeRel"
      ];
      custom = [
        "__phraseWithin"
        "_checkWitness"
        "_protoLeafMerge"
        "_substSubModulesWitness"
        "admits"
        "mergeDefs"
        "substructure"
        "typeMergeRel"
        "whenEmpty"
      ];
      # No empty value: an undefined option of this type is a mistake, not an empty container.
      # A declared gain: the completion stamp's slot, with no mint, so that
      # re-completing it returns it as it is
      deferredModule = [
        "__phraseWithin"
        "__stampReads"
        "__typeSelf"
        "__witness"
        "_checkWitness"
        "_protoLeafMerge"
        "_substSubModulesWitness"
        "admits"
        "mergeDefs"
        "substructure"
        "typeMergeRel"
      ];
      either = sorted (
        minted
        ++ [ "__okAt" ]
        ++ [
          "__phraseWithin"
          "_checkWitness"
          "_protoLeafMerge"
          "_substSubModulesWitness"
          "admits"
          "carries"
          # A declared gain: the union's member choice (`choose`)
          "choose"
          "mergeDefs"
          "recarry"
          # A declared gain: its one member position (`split`)
          "split"
          "substructure"
          "typeMergeRel"
        ]
      );
      attrsOf = wrapper;
      lazyAttrsOf = wrapper;
      listOf = wrapper;
      nullOr = wrapper;
      # A wrapper PLUS the base-module-arg inlet, and the two keys are stated here rather than
      # appended to `wrapper` because they are NOT a wrapper's fields — only `submodule` has an
      # inlet. `specialArgs` is the plain descriptor attribute a caller's args ride on: a second
      # CARRIED ROLE is refused by construction (`roleOf` throws when `carries` names more than one),
      # while the export is a pass-through, so an ordinary attribute is how the args cross and how a
      # partner's become readable from the relation. `withArgs` is the method that states them.
      # Both are gen's own words; neither is a protocol field, which is why they land in this half.
      inherit submodule;
      # A partial submodule is a submodule on every field; only its mint differs
      partialSubmodule = submodule;
    };

  # a representative type of every constructor class the completion reaches, INCLUDING a consumer type
  # built through the `mkOptionType` escape hatch — the shape with a custom `merge` of its own.
  completedByClass = {
    inherit (gmT)
      str
      int
      bool
      raw
      anything
      deferredModule
      ;
    submodule = gmT.submodule { options = { }; };
    # Its own constructor (the tag enters the mint), so its own class
    partialSubmodule = genMerge.partialSubmodule { options = { }; };
    attrsOf = gmT.attrsOf gmT.str;
    lazyAttrsOf = gmT.lazyAttrsOf gmT.str;
    listOf = gmT.listOf gmT.str;
    nullOr = gmT.nullOr gmT.str;
    either = gmT.either gmT.str gmT.int;
    custom = gmT.mkOptionType {
      name = "ref";
      check = v: builtins.isString v;
      merge = _loc: defs: (builtins.head defs).value;
    };
  };

  # THE COLLAPSED TABLE: `completedKeysBefore` is `protocolFields` — the protocol's fourteen names,
  # stated outside the library that mints them — for every class `completedByClass` names. Anchoring
  # both the VALUE (`protocolFields`) and the CLASS SET (`completedByClass`'s own keys) means a class
  # silently added, dropped, or a foreign field silently added, dropped or renamed at the boundary
  # shows up here without this table being touched — there is no per-class copy left to drift.
  completedKeysBefore = builtins.mapAttrs (_class: _t: protocolFields) completedByClass;

  strMod = {
    options.y = nixpkgsLib.mkOption { type = gmT.str; };
  };

  # Report a protocol answer's SHAPE and LENGTH. `isNull` cannot separate "propagates a module list"
  # from "returns an empty list" — both are `false` under it — and reading that predicate is what
  # produced two withdrawn measurements of this very surface. An answer that is empty is visible as
  # such here.
  shape =
    v:
    if v == null then
      "NULL"
    else if builtins.isList v then
      "LIST[${toString (builtins.length v)}]"
    else if builtins.isFunction v then
      "FUNCTION"
    else if builtins.isAttrs v then
      "ATTRS{${toString (builtins.length (builtins.attrNames v))}}"
    else
      "OTHER";

  # Render a type as its NAME plus the names of the types it is parameterised BY, recursively. Pinning
  # this string pins the merged type's CONTENTS: a `typeMerge` that returns the right container over the
  # wrong element reads differently from one that returns the right container over the right element,
  # where a bare `!= null` or a name-only check would call both green.
  describe =
    t:
    let
      nested = t.nestedTypes or { };
    in
    if t == null then
      "<not-mergeable>"
    else if nested ? elemType then
      "${t.name} of ${describe nested.elemType}"
    else if nested ? left then
      "${t.name} of ${describe nested.left} | ${describe nested.right}"
    else
      t.name;

  # Declare ONE option TWICE, with a type each — the exact site nixpkgs `mergeOptionDecls` reaches for
  # `type.typeMerge`. Callers pass element types the definition `"s"` satisfies on BOTH sides, so an
  # ACCEPTED result can only mean the two declarations were reconciled, never that the surviving
  # declaration's type happened to reject the value.
  declTwice =
    t1: t2:
    (nixpkgsLib.evalModules {
      modules = [
        { options.x = nixpkgsLib.mkOption { type = t1; }; }
        { options.x = nixpkgsLib.mkOption { type = t2; }; }
        { config.x.k = "s"; }
      ];
    }).config.x;
  resolves = e: (builtins.tryEval (builtins.deepSeq e e)).success;

  subA = gmT.submodule { options.a = genMerge.mkOption { type = gmT.str; }; };
  subB = gmT.submodule { options.b = genMerge.mkOption { type = gmT.str; }; };

  # A NESTING TYPE'S `name`. One construction
  # of a KIND read on a SIDE: the kind `tree` is nixpkgs' `(lib.evalModules …).type` against gen's
  # tree type, the kind `submodule` nixpkgs' `submodule` (`submoduleWith`, its caller's `specialArgs`)
  # against gen's (`withArgs`). `ref` is nixpkgs' type in nixpkgs' eval, `own` gen's type in gen's
  # eval, `foreign` gen's type in nixpkgs' eval; `voc` is the container vocabulary. A cell is
  # `e: { mods; specialArgs; types; defs; root; rootSpecialArgs; docs; }`, read over `e`, the side's
  # vocabulary, and defaults to a name-reading module under `attrsOf` with `{ x = { }; }`. The answer
  # is `{ v; }` or `{ refused = true; }`, so a refusal compares beside a value.
  nameCellOf =
    kind: side: voc: cell:
    let
      isRef = side == "ref";
      e = {
        L = if isRef then nixpkgsLib else genMerge;
        leaf = if isRef then nixpkgsLib.types else gmT;
        ty = if voc == "np" then nixpkgsLib.types else gmT;
        R = if side == "own" then genMerge else nixpkgsLib;
        plain =
          { name, ... }:
          {
            options.a = e.L.mkOption {
              type = e.leaf.str;
              default = name;
            };
          };
        treeOf =
          mods: specialArgs:
          (if isRef then nixpkgsLib.evalModules else evalRequest) {
            modules = mods;
            inherit specialArgs;
          };
        T =
          if kind == "tree" then
            (e.treeOf c.mods c.specialArgs).type
          else if isRef then
            nixpkgsLib.types.submoduleWith {
              modules = c.mods;
              inherit (c) specialArgs;
              shorthandOnlyDefinesConfig = true;
            }
          else
            (gmT.submodule c.mods).withArgs c.specialArgs;
      };
      c = {
        mods = [ e.plain ];
        specialArgs = { };
        types = [ (e.ty.attrsOf e.T) ];
        defs = [ { x = { }; } ];
        root = [ ];
        docs = false;
      }
      // cell e;
      engine = if side == "own" then evalRequest else nixpkgsLib.evalModules;
      r =
        if c.docs then
          (e.T.getSubOptions [ "s" ]).a.default
        else
          (engine (
            {
              modules =
                map (type: { options.s = e.R.mkOption { inherit type; }; }) c.types
                ++ map (d: { s = d; }) c.defs
                ++ c.root;
            }
            // (if c ? rootSpecialArgs then { specialArgs = c.rootSpecialArgs; } else { })
          )).config.s;
      t = builtins.tryEval (builtins.deepSeq r r);
    in
    if t.success then { v = t.value; } else { refused = true; };
  nameCell = nameCellOf "tree";
  # A container cell: nixpkgs, and gen's type in both engines under both container vocabularies.
  nameClassOf = kind: cell: answer: {
    expr = {
      ref = nameCellOf kind "ref" "np" cell;
      own = nameCellOf kind "own" "gen" cell;
      ownNp = nameCellOf kind "own" "np" cell;
      foreign = nameCellOf kind "foreign" "gen" cell;
      foreignNp = nameCellOf kind "foreign" "np" cell;
    };
    expected = {
      ref = answer;
      own = answer;
      ownNp = answer;
      foreign = answer;
      foreignNp = answer;
    };
  };
  # An edge cell: each engine under its own container vocabulary.
  nameEdgeOf = kind: cell: answer: {
    expr = {
      ref = nameCellOf kind "ref" "np" cell;
      own = nameCellOf kind "own" "gen" cell;
      foreign = nameCellOf kind "foreign" "np" cell;
    };
    expected = {
      ref = answer;
      own = answer;
      foreign = answer;
    };
  };
  nameClass = nameClassOf "tree";
  nameEdge = nameEdgeOf "tree";
  subNameClass = nameClassOf "submodule";
  subNameEdge = nameEdgeOf "submodule";
in
{
  flake.tests.nixpkgs-protocol = {
    # A gen `oneOf` declared beside nixpkgs' `oneOf` over the same members is ONE
    # type, in gen's evaluation and in nixpkgs', because both fold their `either`s LEFT. A two-member
    # list nests no deeper in either fold, so its rows are the control.
    test-oneOf-beside-nixpkgs-oneOf-merges-in-both-engines =
      let
        twice =
          ev: mk: ts:
          (builtins.tryEval
            (ev {
              modules = [
                { options.x = mk { type = gmT.oneOf ts; }; }
                { options.x = mk { type = nixpkgsLib.types.oneOf ts; }; }
                { x = "s"; }
              ];
            }).config.x
          ).value;
        lists = {
          two = [
            gmT.int
            gmT.str
          ];
          three = [
            gmT.int
            gmT.str
            gmT.bool
          ];
          four = [
            gmT.int
            gmT.str
            gmT.bool
            gmT.float
          ];
        };
      in
      {
        expr = {
          gen = builtins.mapAttrs (_: twice evalRequest genMerge.mkOption) lists;
          nixpkgs = builtins.mapAttrs (_: twice nixpkgsLib.evalModules nixpkgsLib.mkOption) lists;
        };
        expected = {
          gen = {
            two = "s";
            three = "s";
            four = "s";
          };
          nixpkgs = {
            two = "s";
            three = "s";
            four = "s";
          };
        };
      };
    # every completed type carries the full protocol — leaf (gen-types-injected), structural values, and
    # the results of the structural constructors.
    test-protocol-complete = {
      expr = {
        str = hasAll gmT.str;
        submodule = hasAll (gmT.submodule { });
        listOf = hasAll (gmT.listOf gmT.str);
        attrsOf = hasAll (gmT.attrsOf gmT.str);
        raw = hasAll gmT.raw;
        anything = hasAll gmT.anything;
      };
      expected = {
        str = true;
        submodule = true;
        listOf = true;
        attrsOf = true;
        raw = true;
        anything = true;
      };
    };

    # The exact-key half of the completion's surface, stated as the DIFF against the pinned base so
    # both directions are visible: `extra` is what the completion now stamps that it did not before,
    # `missing` is any pinned key it stopped stamping. The marker is the whole of the former and the
    # latter is empty, on every class.
    test-completed-attrnames-exact = {
      expr = builtins.mapAttrs (n: t: {
        extra = without (keysOf t) completedKeysBefore.${n};
        missing = without completedKeysBefore.${n} (keysOf t);
      }) completedByClass;
      expected = builtins.mapAttrs (n: _t: {
        extra = substrateKeys.${n};
        missing = [ ];
      }) completedByClass;
    };

    # The class set the cell above quantifies over, pinned separately: a class that stops constructing
    # (or is dropped from the table) removes cells from that oracle silently, and a shrinking universe
    # reads exactly like a passing test.
    test-completed-attrnames-classes = {
      expr = keysOf completedByClass;
      expected = [
        "anything"
        "attrsOf"
        "bool"
        "custom"
        "deferredModule"
        "either"
        "int"
        "lazyAttrsOf"
        "listOf"
        "nullOr"
        "partialSubmodule"
        "raw"
        "str"
        "submodule"
      ];
    };

    # THE ARMED DISCRIMINATION for the cell above: `completedKeysBefore` and `substrateKeys` are
    # COMPLEMENTARY there, so a key wrongly counted on both sides (or on neither) can cancel out
    # arithmetically — eighteen keys split 14+4 reads the same as eighteen split 18+0. That is exactly
    # the shape of the mistake this file's collapse fixes: `verify` (and its three siblings) used to sit
    # in `completedKeysBefore` for the gen-types-injected leaves, which passed only because
    # `substrateKeys` was built to agree with the wrong split, not because the partition was correct.
    #
    # This cell rebuilds that PRE-REPARTITION base for `str` — the fourteen protocol fields plus
    # `verify` left in the foreign half — and asserts the diff it produces no longer agrees with the
    # corrected `substrateKeys.str`. A future silent re-introduction of the same mis-partition (moving
    # `verify` back into `completedKeysBefore`, say, without also removing it from `leaf`) reddens this
    # cell instead of passing `test-completed-attrnames-exact` unnoticed, the way it did before this
    # landing.
    test-control-mispartitioned-substrate-key-reddens = {
      expr =
        (without (keysOf completedByClass.str) (protocolFields ++ [ "verify" ])) == substrateKeys.str;
      expected = false;
      # `expected = false` is the assertion that the WRONG partition (built inline, above) and the
      # CORRECT one (`substrateKeys.str`) disagree. A change that made them agree — `verify` dropped
      # from `substrateKeys.leaf` while staying out of `completedKeysBefore`, say, which is exactly
      # what a value-collapsing mistake looks like — would flip `expr` to `true` and redden this cell,
      # rather than the discrimination silently stopping and nothing noticing.
    };

    # The marker is the type record's answer to "is my `.merge` the core's own default fold?", so it
    # tracks whether the DESCRIPTOR brought a merge — not whether the type is a leaf by any other
    # reading. `raw` is the cell that matters: a descriptor with neither its own `merge` nor a `verify`,
    # which is what `mkOptionType { name = …; }` produces, and the shape a `verify`-based proxy for this
    # question gets wrong.
    test-leaf-merge-marker = {
      expr = builtins.mapAttrs (_n: t: t._protoLeafMerge) completedByClass;
      expected = {
        str = true;
        int = true;
        bool = true;
        raw = true;
        anything = false;
        deferredModule = false;
        submodule = false;
        partialSubmodule = false;
        attrsOf = false;
        lazyAttrsOf = false;
        listOf = false;
        nullOr = false;
        either = false;
        custom = false;
      };
    };

    # THE DEFINITIVE WITNESS — a gen-merge leaf mounts in nixpkgs `evalModules` (the corpus's
    # deprecationMessage crash is gone) and resolves its value.
    test-leaf-mounts-in-nixpkgs = {
      expr = mount gmT.str "hi";
      expected = "hi";
    };
    # structural types mount + merge faithfully through nixpkgs (attrsOf per-key, listOf concat) — and a
    # SUBMODULE mount exercises `getSubModules`/`substSubModules` (nixpkgs' `fixupOptionType`) end to end, with a
    # gen-merge `str` nested inside it.
    test-attrsOf-mounts = {
      expr = mount (gmT.attrsOf gmT.str) { a = "x"; };
      expected = {
        a = "x";
      };
    };
    test-listOf-mounts = {
      expr = mount (gmT.listOf gmT.str) [
        "a"
        "b"
      ];
      expected = [
        "a"
        "b"
      ];
    };
    test-submodule-mounts = {
      expr = mount (gmT.submodule strMod) { y = "v"; };
      expected = {
        y = "v";
      };
    };
    # A container of submodules under `lazyAttrsOf` mounts through the bridge, which holds no
    # container node: each tree is one root evaluation, as nixpkgs' value.
    test-lazy-container-of-submodules-mounts = {
      expr = {
        attrs = mount (gmT.lazyAttrsOf (gmT.attrsOf (gmT.submodule strMod))) { k.k.y = "v"; };
        list = mount (gmT.lazyAttrsOf (gmT.listOf (gmT.submodule strMod))) { k = [ { y = "v"; } ]; };
        lazy = mount (gmT.lazyAttrsOf (gmT.lazyAttrsOf (gmT.submodule strMod))) { k.k.y = "v"; };
        inner = mount (gmT.attrsOf (gmT.lazyAttrsOf (gmT.attrsOf (gmT.submodule strMod)))) {
          k.k.k.y = "v";
        };
      };
      expected = {
        attrs.k.k.y = "v";
        list.k = [ { y = "v"; } ];
        lazy.k.k.y = "v";
        inner.k.k.k.y = "v";
      };
    };

    # `getSubOptions` — the INTROSPECTION half of the protocol, previously stubbed `_prefix: { }` on every
    # type. A consumer that reads a registry's DECLARED instance surface off the option type (rather than
    # off an instance VALUE) got an empty set and could conclude nothing about it. Now a submodule reports
    # what it declares, and the containers descend to their element type.
    #
    # The key sets are pinned EXACTLY, not merely asserted non-empty: `builtins.attrNames { }` is `[ ]`,
    # so a membership-only or all-of check would pass vacuously against the very regression this guards.
    test-getSubOptions-submodule = {
      expr = builtins.attrNames ((gmT.submodule strMod).getSubOptions [ ]);
      expected = [
        "_module"
        "y"
      ];
    };
    # attrsOf/listOf descend to the element type under the nixpkgs placeholder segments, so an
    # `attrsOf (submodule …)` registry exposes its per-instance option surface.
    test-getSubOptions-containers-descend = {
      expr = {
        attrs = builtins.attrNames ((gmT.attrsOf (gmT.submodule strMod)).getSubOptions [ ]);
        list = builtins.attrNames ((gmT.listOf (gmT.submodule strMod)).getSubOptions [ ]);
      };
      expected = {
        attrs = [
          "_module"
          "y"
        ];
        list = [
          "_module"
          "y"
        ];
      };
    };
    # The FAIL-FOR-ITS-OWN-REASON control: a container over a LEAF element still reports no sub-options,
    # so a green result above is the submodule descent working, not the walk returning something constant.
    test-getSubOptions-leaf-stays-empty = {
      expr = {
        leaf = (gmT.attrsOf gmT.str).getSubOptions [ ];
        str = gmT.str.getSubOptions [ ];
        nullOrLeaf = (gmT.nullOr gmT.str).getSubOptions [ ];
        # `deferredModule` reports nothing because it HAS nothing: nixpkgs' sub-options for this type are
        # its `staticModules`, and gen-merge ships no `deferredModuleWith`/`staticModules` parameter, so
        # the static module set is empty by construction. nixpkgs' plain `deferredModule` likewise
        # declares only its synthesized `_module`. This is the correct answer, not the `_prefix: { }`
        # stub — recorded here so it is not "fixed" into something wrong later.
        deferredModule = gmT.deferredModule.getSubOptions [ ];
        # a PARAMETRIC gen-types leaf is never protocol-completed and carries no `getSubOptions` of its
        # own; wrapping one must report "declares nothing", not abort on a missing attribute.
        nullOrParametricLeaf = (gmT.nullOr (gmT.enum "e" [ "a" ])).getSubOptions [ ];
      };
      expected = {
        leaf = { };
        str = { };
        nullOrLeaf = { };
        deferredModule = { };
        nullOrParametricLeaf = { };
      };
    };

    # The two halves of the protocol must agree about what a `deferredModule` IS. `check` decides which
    # DEFINITIONS are admissible (a path, a function, a `__functor` attrset, a plain attrset);
    # `getSubOptions` reports what the TYPE declares with no value in hand. They agree by saying
    # different things about different questions: accepting a module-shaped VALUE does not make the type
    # DECLARE that module's options, because a definition is not a static module. gen-merge ships no
    # `deferredModuleWith`/`staticModules`, so the declared set is empty however many modules are later
    # defined into it.
    #
    # The control is the load-bearing row: a `submodule` over the SAME module DOES declare `y`, so the
    # `{ }` above is `deferredModule`'s own answer rather than the walk returning something constant.
    # Without it, an accidental `getSubOptions = _: { }` on every type would satisfy this test.
    test-deferredModule-check-and-getSubOptions-agree = {
      expr =
        let
          m = {
            options.y = genMerge.mkOption { type = gmT.str; };
          };
        in
        {
          checkAcceptsModule = gmT.deferredModule.check m;
          checkRejectsNonModule = gmT.deferredModule.check 3;
          declaresNothing = gmT.deferredModule.getSubOptions [ ];
          # the accepted module still rides through to the value, unexamined and unforced
          mergedImportsCount = builtins.length (mount gmT.deferredModule m).imports;
          submoduleOverSameModuleDeclares = builtins.attrNames ((gmT.submodule m).getSubOptions [ ]);
        };
      expected = {
        checkAcceptsModule = true;
        checkRejectsNonModule = false;
        declaresNothing = { };
        mergedImportsCount = 1;
        submoduleOverSameModuleDeclares = [
          "_module"
          "y"
        ];
      };
    };

    # `nullOr` was the last STRUCTURAL type left on the `_prefix: { }` default, so a `nullOr`-wrapped
    # registry reported "declares nothing" — indistinguishable from one that genuinely declares nothing,
    # the same fail-closed shape the containers had. It passes straight through to its element.
    #
    # Each read is guarded (`or "<no y>"`) rather than selected bare: a regression that stops descending
    # yields a readable diff instead of `attribute 'y' missing`, which would take the whole asserter down
    # instead of failing this one test.
    test-getSubOptions-nullOr-descends = {
      expr = {
        submodule = builtins.attrNames ((gmT.nullOr (gmT.submodule strMod)).getSubOptions [ ]);
        throughContainer = builtins.attrNames (
          (gmT.nullOr (gmT.attrsOf (gmT.submodule strMod))).getSubOptions [ ]
        );
        nested = builtins.attrNames ((gmT.nullOr (gmT.nullOr (gmT.submodule strMod))).getSubOptions [ ]);
      };
      expected = {
        submodule = [
          "_module"
          "y"
        ];
        throughContainer = [
          "_module"
          "y"
        ];
        nested = [
          "_module"
          "y"
        ];
      };
    };

    # WHICH prefix segment each constructor contributes, pinned by CONTENTS. A nullable introduces no
    # path level, so it must pass the caller's prefix through UNCHANGED — the containers do not. The
    # observable is the declared option's `loc`: `attrsOf` contributes `<name>`, `listOf` contributes
    # `*`, and `submodule`/`nullOr` contribute nothing. This discriminates all four from each other — a
    # `nullOr` that wrongly added a segment reads differently from one that adds none, where a key-set
    # check would call both green. (The submodule's `name` is no observable here: `getSubOptions` reads
    # nixpkgs' `‹name›` placeholder at every prefix, `test-submodule-name-docs`.)
    test-getSubOptions-prefix-segments = {
      expr =
        let
          locMod = {
            options.y = genMerge.mkOption { type = gmT.str; };
          };
          seg = t: ((t.getSubOptions [ "root" ]).y.loc or "<no y>");
        in
        {
          submodule = seg (gmT.submodule locMod);
          nullOr = seg (gmT.nullOr (gmT.submodule locMod));
          attrsOf = seg (gmT.attrsOf (gmT.submodule locMod));
          listOf = seg (gmT.listOf (gmT.submodule locMod));
          nullOrAtRoot = ((gmT.nullOr (gmT.submodule locMod)).getSubOptions [ ]).y.loc or "<no y>";
        };
      expected = {
        submodule = [
          "root"
          "y"
        ];
        nullOr = [
          "root"
          "y"
        ];
        attrsOf = [
          "root"
          "<name>"
          "y"
        ];
        listOf = [
          "root"
          "*"
          "y"
        ];
        nullOrAtRoot = [ "y" ];
      };
    };

    # `_type` marks a nixpkgs option type; `deprecationMessage` is present-and-null (the field that threw).
    test-type-tag = {
      expr = {
        t = gmT.str._type;
        dep = gmT.str.deprecationMessage;
      };
      expected = {
        t = "option-type";
        dep = null;
      };
    };
    # SEMANTIC (ecosystem-owes-it, though the corpus declares these once): a leaf `typeMerge` self-merges
    # (same functor name → the type), and returns null across names ("not mergeable").
    test-typeMerge-leaf = {
      expr = {
        self = (gmT.str.typeMerge gmT.str.functor) != null;
        cross = gmT.str.typeMerge gmT.anything.functor;
      };
      expected = {
        self = true;
        cross = null;
      };
    };

    # gen-types exports NULLARY leaves as attrsets and PARAMETRIC ones as constructors. Only the first
    # shape was protocol-completed, so `enum`/`struct`/`union`/`tuple`/`refined`/`optionalAttr` returned a
    # bare gen-types record — no `deprecationMessage`, no `functor`, no `getSubOptions`. Mounting one in a
    # nixpkgs `evalModules` reproduced the exact crash the protocol completion exists to prevent.
    #
    # Both halves are asserted: the completed set carries the full protocol AND the nullary leaves are
    # unchanged, so a regression that completes nothing and one that over-completes both redden.
    test-parametric-leaf-protocol-complete = {
      expr = {
        enum = builtins.filter (f: !((gmT.enum "e" [ "a" ]) ? ${f})) protocolFields;
        struct = builtins.filter (f: !((gmT.struct "s" { a = gmT.str; }) ? ${f})) protocolFields;
        refined = builtins.filter (f: !((gmT.refined gmT.str [ ]) ? ${f})) protocolFields;
        optionalAttr = builtins.filter (f: !((gmT.optionalAttr gmT.str) ? ${f})) protocolFields;
        nullaryStillComplete = builtins.filter (f: !(gmT.str ? ${f})) protocolFields;
      };
      expected = {
        enum = [ ];
        struct = [ ];
        refined = [ ];
        optionalAttr = [ ];
        nullaryStillComplete = [ ];
      };
    };

    # THE WITNESS: a parametric leaf mounts in a REAL nixpkgs `lib.evalModules` and still CHECKS. The
    # rejecting row is the one that proves the mount did not simply stop validating on the way through.
    test-parametric-leaf-mounts-in-nixpkgs = {
      expr = {
        accepts = mount (gmT.enum "e" [
          "a"
          "b"
        ]) "a";
        rejectsResolves = resolves (
          mount (gmT.enum "e" [
            "a"
            "b"
          ]) "zzz"
        );
        structAccepts = mount (gmT.struct "s" { a = gmT.str; }) { a = "v"; };
      };
      expected = {
        accepts = "a";
        rejectsResolves = false;
        structAccepts = {
          a = "v";
        };
      };
    };

    # A parametric leaf's `typeMerge`: a checker's identity is minted over its CONSTRUCTION, so a
    # MINTED leaf (`enum`, `struct` without a caller `verify`, …) merges when the two operands are the
    # SAME construction (`enumSelf`/`structSelf`, each built from two textually-identical but
    # SEPARATELY EVALUATED calls). Two same-named `enum`s over DIFFERING value sets merge to their
    # ordered union, read back through gen-types' certifying `payloadOf` — nixpkgs' `enum` functor
    # `binOp`, `unique (a ++ b)`, left operand first (`enumDiffering`, `enumReversed`, `enumOverlap`).
    # Two DIFFERENTLY-named `enum`s union too, under the left operand's name (`enumCrossName`; owner
    # ruling: nixpkgs' `enum`, which has no name, unions any two).
    # Every other differing pair still refuses: a differing `struct` (no law), and an enum against a same-named SEALED partner
    # (`enumVsSealed`), whose payload cannot be certified — the relation reads it totally and answers
    # `null`, never the reader's throw.
    #
    # A SEALED leaf (`refined`, a `struct` carrying a caller `verify`, `typedef`/`typedef'`) keeps
    # refusing UNCHANGED and unconditionally (`sealedSelfStillRefuses`, built the same
    # separately-evaluated way as the minted self-merge rows) — its `check` is a bare lambda rebuilt
    # per call, so nothing published distinguishes two such constructions at all, identical-looking or
    # not.
    #
    # The nullary rows are the control and they must NOT refuse: a type with no parameters has nothing to
    # compare, so its self-merge is correct. A completion that stamped the refusal onto every leaf would
    # redden here.
    test-parametric-leaf-typeMerge-relation =
      let
        elemsOf = m: if m == null then null else (gmT.payloadOf m).args.elems;
        merge = a: b: a.typeMerge b.functor;
      in
      {
        expr = {
          enumSelf = (merge (gmT.enum "e" [ "a" ]) (gmT.enum "e" [ "a" ])) != null;
          enumDiffering = elemsOf (merge (gmT.enum "e" [ "a" ]) (gmT.enum "e" [ "b" ]));
          enumReversed = elemsOf (merge (gmT.enum "e" [ "b" ]) (gmT.enum "e" [ "a" ]));
          enumOverlap = elemsOf (
            merge
              (gmT.enum "e" [
                "a"
                "b"
              ])
              (
                gmT.enum "e" [
                  "b"
                  "c"
                ]
              )
          );
          # the union merges again: it carries its own certified payload
          enumUnionRemerges = elemsOf (
            merge (merge (gmT.enum "e" [ "a" ]) (gmT.enum "e" [ "b" ])) (gmT.enum "e" [ "c" ])
          );
          enumCrossName = elemsOf (merge (gmT.enum "e" [ "a" ]) (gmT.enum "f" [ "b" ]));
          enumVsSealed = merge (gmT.enum "e" [ "a" ]) (gmT.typedef' "e" (_: null));
          structSelf = (merge (gmT.struct "s" { a = gmT.str; }) (gmT.struct "s" { a = gmT.str; })) != null;
          structDiffering = merge (gmT.struct "s" { a = gmT.str; }) (gmT.struct "s" { a = gmT.int; });
          nullaryLeafStillSelfMerges = (gmT.str.typeMerge gmT.str.functor) != null;
          nullaryLeafCrossName = gmT.str.typeMerge gmT.int.functor;
          sealedSelfStillRefuses =
            (gmT.refined gmT.str {
              check = v: true;
              message = "always true";
            }).typeMerge
              (gmT.refined gmT.str {
                check = v: true;
                message = "always true";
              }).functor;
        };
        expected = {
          enumSelf = true;
          enumDiffering = [
            "a"
            "b"
          ];
          enumReversed = [
            "b"
            "a"
          ];
          enumOverlap = [
            "a"
            "b"
            "c"
          ];
          enumUnionRemerges = [
            "a"
            "b"
            "c"
          ];
          enumCrossName = [
            "a"
            "b"
          ];
          enumVsSealed = null;
          structSelf = true;
          structDiffering = null;
          nullaryLeafStillSelfMerges = true;
          nullaryLeafCrossName = null;
          sealedSelfStillRefuses = null;
        };
      };

    # A self-referential leaf (`r = union [ int (listOf r) ]`) has no identity: gen-types' type-identity
    # bound tags it `unmintable`, so the relation reads a `null` digest and refuses BY NAME, where it
    # used to re-enter `r`'s own mint and abort uncatchably. The bound is 128 levels, so an identical
    # redeclaration of a type nested deeper than that is refused too (`chain200`), while one within it
    # still merges (`chain100`, and the flat twin). `listOf` is gen-types' predicate, not the strategy
    # this namespace publishes under that name.
    test-parametric-leaf-typeMerge-bounds-type-nesting = {
      expr =
        let
          r = gmT.union [
            gmT.int
            (genTypes.checkedListOf r)
          ];
          flat = gmT.union [
            gmT.int
            (genTypes.checkedListOf gmT.int)
          ];
          chain = n: if n == 0 then gmT.int else genTypes.checkedListOf (chain (n - 1));
          rel = t: builtins.attrNames (t.typeMergeRel t);
          deep =
            n:
            rel (
              gmT.union [
                gmT.int
                (chain n)
              ]
            );
          redeclare =
            ty:
            (genMerge.evalModuleTree { } [
              { options.tree = genMerge.mkOption { type = ty; }; }
              { options.tree = genMerge.mkOption { type = ty; }; }
              { config.tree = [ 1 ]; }
            ]).config.tree;
        in
        {
          selfReferential = rel r;
          redeclareSelfReferentialIsCatchable =
            (builtins.tryEval (builtins.deepSeq (redeclare r) true)).success;
          flatControl = rel flat;
          redeclareFlatControl = redeclare flat;
          chain100 = deep 100;
          chain200 = deep 200;
        };
      expected = {
        selfReferential = [ "refused" ];
        redeclareSelfReferentialIsCatchable = false;
        flatControl = [ "merged" ];
        redeclareFlatControl = [ 1 ];
        chain100 = [ "merged" ];
        chain200 = [ "refused" ];
      };
    };

    # gen-types HELPERS must pass through uncompleted. `mkValidator { name; pred; message; }` returns
    # `{ message; name; pred; }` — it carries `name` but NOT `verify`, so a completion keyed on the
    # top-level rule (`? verify || ? name`) would stamp `_type = "option-type"` onto a validator and make
    # `isOptionType` lie about it. The parametric arm keys on `verify` alone for exactly this reason.
    test-parametric-completion-skips-helpers = {
      expr = {
        mkValidatorKeys = builtins.attrNames (
          gmT.mkValidator {
            name = "n";
            pred = _: true;
            message = "msg";
          }
        );
        mkValidatorIsNotAType =
          (gmT.mkValidator {
            name = "n";
            pred = _: true;
            message = "msg";
          })
            ? _type;
        formatErrorsType = builtins.typeOf (gmT.formatErrors [ ]);
        refinementsKeys = builtins.attrNames gmT.refinements;
      };
      expected = {
        mkValidatorKeys = [
          "message"
          "name"
          "pred"
        ];
        mkValidatorIsNotAType = false;
        formatErrorsType = "string";
        refinementsKeys = [
          "nonEmpty"
          "positive"
          "tcpPort"
        ];
      };
    };

    # `emptyValue` — the field that decides whether "no surviving definition" is a legitimate empty
    # container or an error. It was `{ }` (no `value` attr) on every type, which reads as "this type
    # declares no empty value" and made every undefined option an error. Pinned as the full table
    # against nixpkgs rather than for the four that changed: the types that must declare NONE are the
    # other half of the contract, and a regression that hands every type an `emptyValue.value` would
    # pass a four-row test. The `submodule { }` row reads `{ }` because that module set declares
    # nothing; its empty value is `base.config`, pinned over a declaring set in `empty-definitions.nix`.
    test-emptyValue-matches-nixpkgs = {
      expr =
        let
          e = t: if t.emptyValue ? value then t.emptyValue.value else "<declares none>";
          row = T: {
            attrsOf = e (T.attrsOf T.str);
            lazyAttrsOf = e (T.lazyAttrsOf T.str);
            listOf = e (T.listOf T.str);
            nullOr = e (T.nullOr T.str);
            submodule = e (T.submodule { });
            deferredModule = e T.deferredModule;
            either = e (T.either T.str T.int);
            raw = e T.raw;
            anything = e T.anything;
          };
        in
        {
          gen = row gmT;
          matchesNixpkgs = row gmT == row nixpkgsLib.types;
        };
      expected = {
        gen = {
          attrsOf = { };
          lazyAttrsOf = { };
          listOf = [ ];
          nullOr = null;
          submodule = { };
          deferredModule = "<declares none>";
          either = "<declares none>";
          raw = "<declares none>";
          anything = "<declares none>";
        };
        matchesNixpkgs = true;
      };
    };

    # `deferredModule.check` — a check that CANNOT FAIL is not a check. `lib/interface.nix`
    # `exportType` derives the foreign `check` from a gen type's `verify`, else its `admits`, else
    # `_: true` — right for a type whose merge accepts any value; `deferredModule`'s does not. Its merge wraps each def into an `imports` list, and the
    # engine's `callM` applies only a path, a string naming an absolute path, a function, a `__functor`
    # attrset or a plain attrset — so a
    # wrong-shaped definition was accepted here and detonated later, at whoever imported it, carrying no
    # option path and no definition file.
    #
    # BOTH halves of the table are populated on purpose: a regression to `_: true` reddens the rejected
    # rows, an over-strict check reddens the accepted ones. No constant satisfies it.
    test-deferredModule-check-shapes = {
      expr = builtins.mapAttrs (_: gmT.deferredModule.check) {
        attrs = { };
        fn = _: { };
        functorAttrs = {
          __functor = _self: (_: { });
        };
        path = ./nixpkgs-protocol.nix;
        int = 3;
        str = "hi";
        list = [ { } ];
        isNull = null;
        bool = true;
        # nixpkgs reuses `types.path.check`, which admits a STRING beginning with `/` as a module,
        # context irrelevant; `callM` imports it, so the domain admits it. A relative string is
        # neither, and stays refused.
        absolutePathString = "/abs/path.nix";
        storePathString = "${./nixpkgs-protocol.nix}";
        relativeString = "m.nix";
      };
      expected = {
        attrs = true;
        fn = true;
        functorAttrs = true;
        path = true;
        int = false;
        str = false;
        list = false;
        isNull = false;
        bool = false;
        absolutePathString = true;
        storePathString = true;
        relativeString = false;
      };
    };

    # A gen `submodule` mounted in nixpkgs takes a def naming its module file by a store-path STRING
    # as nixpkgs' own `submodule` does, beside the path-literal control. Refused before `admits`
    # carried the loader's path-string shape.
    test-submodule-path-string-def-mounted-in-nixpkgs = {
      expr =
        let
          sub = gmT.submodule {
            options.a = genMerge.mkOption {
              type = gmT.int;
              default = 0;
            };
          };
          a5 = ./_fixtures/def-reading-a5.nix;
          read = def: builtins.tryEval (builtins.deepSeq (mount sub def) (mount sub def));
        in
        {
          pathString = read "${a5}";
          pathLiteral = read a5;
        };
      expected = {
        pathString = {
          success = true;
          value.a = 5;
        };
        pathLiteral = {
          success = true;
          value.a = 5;
        };
      };
    };

    # END TO END: a wrong-shaped definition is REFUSED through nixpkgs' own located path
    # (`A definition for option 'x' is not of type 'deferredModule'. Definition values: - In '…': 3`)
    # instead of resolving to a structurally invalid module value. The well-formed def is pinned by
    # VALUE, and additionally shown byte-identical to nixpkgs', so neither row can go green by the
    # option failing — or succeeding — for an unrelated reason.
    test-deferredModule-rejects-in-nixpkgs = {
      expr = {
        wrongShapeResolves = resolves (mount gmT.deferredModule 3);
        nixpkgsWrongShapeResolves = resolves (mount nixpkgsLib.types.deferredModule 3);
        okResolves = resolves (mount gmT.deferredModule (_: { }));
        ok = mount gmT.deferredModule { imports = [ ]; };
        okMatchesNixpkgs =
          (mount gmT.deferredModule { imports = [ ]; })
          == (mount nixpkgsLib.types.deferredModule { imports = [ ]; });
      };
      expected = {
        wrongShapeResolves = false;
        nixpkgsWrongShapeResolves = false;
        okResolves = true;
        ok = {
          imports = [
            {
              _file = "<unknown-file>, via option x";
              imports = [ { imports = [ ]; } ];
            }
          ];
        };
        okMatchesNixpkgs = true;
      };
    };

    # THE SAME RULE FOR THE REST OF THE STRUCTURAL SURFACE — `listOf`, `attrsOf`/`lazyAttrsOf` and
    # `submodule` state the domain their merge can consume (in gen's words, `admits`), where they used
    # to inherit the leaf default the boundary supplies for a type stating neither `verify` nor
    # `admits` (`lib/interface.nix` `exportType`). Each merge says what that domain is: `listOf` walks every definition with
    # `imap0`, the attrs containers take a key union with `//`, and a submodule's definitions ARE modules.
    # A container left on `_: true` claimed to accept values it then detonated on — and the cost is not
    # only its own diagnostic, because a union's `check` is the DISJUNCTION over its members, so one member
    # answering "yes" to everything made `either` unable to refuse anything (ci/tests-error.nix
    # `union-merge`).
    #
    # THE WHOLE TABLE IS PINNED AGAINST NIXPKGS' OWN CHECKS rather than the rows that changed: a
    # regression to `_: true` reddens the rejected rows, an over-strict check reddens the accepted ones,
    # and the cross-engine comparison is the control that neither half is merely gen-merge agreeing with
    # itself. `either` is in the table as the consumer of the other three, and `raw`/`anything` are the
    # armed opposite control — types whose merge really does accept any value, which must still say so.
    test-structural-check-shapes-match-nixpkgs = {
      expr =
        let
          shapeNames = [
            "attrs"
            "fn"
            "path"
            "absolutePathString"
            "list"
            "str"
            "int"
            "isNull"
          ];
          shapes =
            c:
            builtins.mapAttrs (_: c) {
              attrs = {
                a = "x";
              };
              fn = _: { };
              path = ./nixpkgs-protocol.nix;
              absolutePathString = "/abs/path.nix";
              list = [ "a" ];
              str = "b";
              int = 3;
              isNull = null;
            };
          row = T: {
            listOf = shapes (T.listOf T.str).check;
            attrsOf = shapes (T.attrsOf T.str).check;
            lazyAttrsOf = shapes (T.lazyAttrsOf T.str).check;
            submodule = shapes (T.submodule { }).check;
            either = shapes (T.either (T.listOf T.str) T.str).check;
          };
          gen = row gmT;
          np = row nixpkgsLib.types;
        in
        {
          inherit gen;
          # `raw`/`anything` are the armed OPPOSITE control: types whose merge really does accept any
          # value, which must still say so. Read on gen-merge alone — neither is a value predicate
          # nixpkgs spells the same way — so they control the default's reachability, not parity.
          anyValue = builtins.mapAttrs (_: t: shapes t.check) { inherit (gmT) raw anything; };
          matchesNixpkgs = builtins.mapAttrs (n: v: v == np.${n}) gen;
          # Any divergence, read as a list rather than eyeballed off two tables: the submodule rows
          # differ on no shape.
          submoduleDiffers = builtins.filter (n: gen.submodule.${n} != np.submodule.${n}) shapeNames;
        };
      expected =
        let
          accepts =
            names:
            builtins.listToAttrs (
              map
                (n: {
                  name = n;
                  value = builtins.elem n names;
                })
                [
                  "attrs"
                  "fn"
                  "path"
                  "absolutePathString"
                  "list"
                  "str"
                  "int"
                  "isNull"
                ]
            );
        in
        {
          gen = {
            listOf = accepts [ "list" ];
            attrsOf = accepts [ "attrs" ];
            lazyAttrsOf = accepts [ "attrs" ];
            # A submodule definition is a module: an attrset, a function, a path, or a string naming
            # an absolute path. The same shapes as `deferredModule` above, and nixpkgs' own through
            # its `types.path.check`.
            submodule = accepts [
              "attrs"
              "fn"
              "path"
              "absolutePathString"
            ];
            # The union accepts exactly what one of its members accepts, which is the property its
            # merge's dispatch rests on. `absolutePathString` is in because `str` takes it.
            either = accepts [
              "list"
              "str"
              "absolutePathString"
            ];
          };
          anyValue = {
            raw = accepts [
              "attrs"
              "fn"
              "path"
              "absolutePathString"
              "list"
              "str"
              "int"
              "isNull"
            ];
            anything = accepts [
              "attrs"
              "fn"
              "path"
              "absolutePathString"
              "list"
              "str"
              "int"
              "isNull"
            ];
          };
          matchesNixpkgs = {
            listOf = true;
            attrsOf = true;
            lazyAttrsOf = true;
            submodule = true;
            either = true;
          };
          submoduleDiffers = [ ];
        };
    };

    # A type merge on a PARAMETERISED type must compare the PARAMETERS, not the container name alone. The
    # nullary default answers the receiver's own type for ANY same-named partner — so an option declared
    # in two modules as `attrsOf` over DIFFERENT element types reported "mergeable", one declaration was
    # dropped, and nothing was raised. Each container now states its own relation (`lib/types.nix`
    # `elementRel`), so the two merge iff their elements do, recursively — and the foreign `typeMerge`
    # exercised below is DERIVED from that relation at the boundary, so this cell reads the same rule
    # through the foreign protocol that the engine reads directly.
    #
    # Every divergent case is paired with its own same-shape agreeing case: a regression that returned
    # `<not-mergeable>` for everything would redden the `*Same` half, and one that merged everything would
    # redden the `*Diff` half. The `attrsOfVsLazy` row is the pre-existing name discrimination, held.
    test-typeMerge-container-elements = {
      expr = {
        attrsOfSame = describe ((gmT.attrsOf gmT.str).typeMerge (gmT.attrsOf gmT.str).functor);
        attrsOfDiff = describe ((gmT.attrsOf gmT.str).typeMerge (gmT.attrsOf gmT.int).functor);
        lazyAttrsOfSame = describe ((gmT.lazyAttrsOf gmT.str).typeMerge (gmT.lazyAttrsOf gmT.str).functor);
        lazyAttrsOfDiff = describe ((gmT.lazyAttrsOf gmT.str).typeMerge (gmT.lazyAttrsOf gmT.int).functor);
        listOfSame = describe ((gmT.listOf gmT.str).typeMerge (gmT.listOf gmT.str).functor);
        listOfDiff = describe ((gmT.listOf gmT.str).typeMerge (gmT.listOf gmT.int).functor);
        nullOrSame = describe ((gmT.nullOr gmT.str).typeMerge (gmT.nullOr gmT.str).functor);
        nullOrDiff = describe ((gmT.nullOr gmT.str).typeMerge (gmT.nullOr gmT.int).functor);
        # `either`'s payload is the member PAIR, positional: swapping the arms is a different type.
        eitherSame = describe ((gmT.either gmT.str gmT.int).typeMerge (gmT.either gmT.str gmT.int).functor);
        eitherDiff = describe (
          (gmT.either gmT.str gmT.int).typeMerge (gmT.either gmT.bool gmT.path).functor
        );
        eitherSwapped = describe (
          (gmT.either gmT.str gmT.int).typeMerge (gmT.either gmT.int gmT.str).functor
        );
        # the element merge RECURSES — a container over a container compares the innermost type.
        nestedSame = describe (
          (gmT.attrsOf (gmT.listOf gmT.str)).typeMerge (gmT.attrsOf (gmT.listOf gmT.str)).functor
        );
        nestedDiff = describe (
          (gmT.attrsOf (gmT.listOf gmT.str)).typeMerge (gmT.attrsOf (gmT.listOf gmT.int)).functor
        );
        attrsOfVsLazy = describe ((gmT.attrsOf gmT.str).typeMerge (gmT.lazyAttrsOf gmT.str).functor);
      };
      expected = {
        attrsOfSame = "attrsOf of string";
        attrsOfDiff = "<not-mergeable>";
        lazyAttrsOfSame = "lazyAttrsOf of string";
        lazyAttrsOfDiff = "<not-mergeable>";
        listOfSame = "listOf of string";
        listOfDiff = "<not-mergeable>";
        nullOrSame = "nullOr of string";
        nullOrDiff = "<not-mergeable>";
        eitherSame = "either of string | int";
        eitherDiff = "<not-mergeable>";
        eitherSwapped = "<not-mergeable>";
        nestedSame = "attrsOf of listOf of string";
        nestedDiff = "<not-mergeable>";
        attrsOfVsLazy = "<not-mergeable>";
      };
    };

    # A submodule's parameter is its MODULE LIST, so nixpkgs `submoduleWith`'s functor concatenates the
    # two declarations' modules and the merged type declares the UNION of what they declare. Blind on the
    # nullary functor, the merged type declares only the receiver's half. The sub-option names are pinned
    # exactly — `builtins.attrNames { }` is `[ ]`, so a membership check would pass against the very
    # regression this guards.
    test-typeMerge-submodule-unions-declarations = {
      expr =
        let
          merged = subA.typeMerge subB.functor;
        in
        {
          name = merged.name;
          subOptions = builtins.attrNames (merged.getSubOptions [ ]);
          # control on the same instrument: each half alone declares only its own.
          left = builtins.attrNames (subA.getSubOptions [ ]);
          right = builtins.attrNames (subB.getSubOptions [ ]);
        };
      expected = {
        name = "submodule";
        subOptions = [
          "_module"
          "a"
          "b"
        ];
        left = [
          "_module"
          "a"
        ];
        right = [
          "_module"
          "b"
        ];
      };
    };

    # THE ARMING CONTROL for the group above: a NULLARY type has no parameters to compare, so the
    # payload-free functor is correct for it and self-merge must still answer the type. A fix that turned
    # `typeMerge` into a constant `null` would redden here and nowhere else.
    test-typeMerge-nullary-self-merges = {
      expr = {
        raw = describe (gmT.raw.typeMerge gmT.raw.functor);
        deferredModule = describe (gmT.deferredModule.typeMerge gmT.deferredModule.functor);
        anything = describe (gmT.anything.typeMerge gmT.anything.functor);
        leaf = describe (gmT.str.typeMerge gmT.str.functor);
        crossName = describe (gmT.raw.typeMerge gmT.anything.functor);
      };
      expected = {
        raw = "raw";
        deferredModule = "deferredModule";
        anything = "anything";
        leaf = "string";
        crossName = "<not-mergeable>";
      };
    };

    # FOREIGN functors. nixpkgs asserts payload-presence symmetry because every functor it meets is its
    # own; gen-merge meets nixpkgs' by construction (a gen type mounted in `lib.evalModules`, where the
    # same option may also be declared with a nixpkgs type). Each row would otherwise abort on a missing
    # attribute or silently rebuild a gen container from a payload it does not understand:
    #   listOf   — names agree and payload shapes agree, so the ELEMENTS are compared; gen-types names its
    #              string type `string` and nixpkgs names it `str`, so they do not merge.
    #   submodule— names agree, payload SHAPES do not (nixpkgs `submoduleWith` carries `class`/
    #              `specialArgs`/… beside `modules`); truncating that into a gen-merge submodule would
    #              drop them silently, so gen's relation hands the pair to the partner's own `binOp`,
    #              which reads both payloads whole, and the answer is nixpkgs' `submodule`.
    #   enumElem — a gen-types PARAMETRIC leaf IS protocol-completed, so it has a `functor`. Since gen-types'
    #              construction mint (43adfdc), its `typeMerge` decides by MINTED CONSTRUCTION: the two element enums here
    #              are separately-built but IDENTICAL, so they mint the same digest and merge — and the
    #              container inherits that success through `mergeElemTypes`, exactly as it inherits a
    #              refusal for a DIFFERING pair (pinned at `test-parametric-leaf-typeMerge-relation`'
    #              `structDiffering`). This particular pair is gen-native on both sides, not a foreign one
    #              — it rides this suite because it is the same element-guard path the row above pins,
    #              and it is where the completion and the element guard are pinned to AGREE: the guard
    #              handles a missing half, the completion removes the missing half, and a construction
    #              match now merges through the container rather than the leaf's own answer being lost.
    test-typeMerge-foreign-functor = {
      expr = {
        listOf = describe (
          (gmT.listOf gmT.str).typeMerge (nixpkgsLib.types.listOf nixpkgsLib.types.str).functor
        );
        submodule = describe (subA.typeMerge (nixpkgsLib.types.submodule { }).functor);
        enumElem = describe (
          (gmT.attrsOf (gmT.enum "e" [ "a" ])).typeMerge (gmT.attrsOf (gmT.enum "e" [ "a" ])).functor
        );
        # control: the SAME probe over an element that IS protocol-complete does merge.
        completeElem = describe ((gmT.attrsOf gmT.str).typeMerge (gmT.attrsOf gmT.str).functor);
      };
      expected = {
        listOf = "listOf of str";
        submodule = "submodule";
        enumElem = "attrsOf of e";
        completeElem = "attrsOf of string";
      };
    };

    # END TO END, inside a REAL nixpkgs `lib.evalModules`: one option, two declarations. Agreeing element
    # types reconcile and the option RESOLVES — the value is pinned, not a boolean — while disagreeing
    # element types are refused by nixpkgs' own already-declared path instead of one declaration being
    # dropped and the survivor deciding the option's type.
    #
    # The clash is `str` against `either str int` DELIBERATELY: the definition `"s"` is valid under BOTH
    # element types, so a blind container merge ACCEPTS and this row reddens. A clash whose definition
    # only type-checks on one side (`str` vs `int`) would abort under the blind merge too — for the
    # value's reason, not the type's — and could not tell the two behaviours apart.
    test-typeMerge-two-declarations-in-nixpkgs = {
      expr = {
        agree = declTwice (gmT.attrsOf gmT.str) (gmT.attrsOf gmT.str);
        clashResolves = resolves (
          declTwice (gmT.attrsOf gmT.str) (gmT.attrsOf (gmT.either gmT.str gmT.int))
        );
        # control: the same shape under NIXPKGS types answers identically, so the rows above are the
        # protocol being reproduced rather than gen-merge failing for an unrelated reason.
        nixpkgsAgree = declTwice (nixpkgsLib.types.attrsOf nixpkgsLib.types.str) (
          nixpkgsLib.types.attrsOf nixpkgsLib.types.str
        );
        nixpkgsClashResolves = resolves (
          declTwice (nixpkgsLib.types.attrsOf nixpkgsLib.types.str) (
            nixpkgsLib.types.attrsOf (nixpkgsLib.types.either nixpkgsLib.types.str nixpkgsLib.types.int)
          )
        );
      };
      expected = {
        agree = {
          k = "s";
        };
        clashResolves = false;
        nixpkgsAgree = {
          k = "s";
        };
        nixpkgsClashResolves = false;
      };
    };
    # BOUNDARY REGRESSION (den's `den.schema._kindNames`): a gen-merge submodule whose base module sets a
    # `readOnly` config value, mounted in a nixpkgs `evalModules`. nixpkgs `fixupOptionType`
    # round-trips the type's OWN `getSubModules` (relocated) back through
    # `substSubModules`. A CONCAT (`mods ++ m`) duplicates the base module → the readOnly config is emitted
    # twice → "read-only … defined 2 times". `substSubModules` must REPLACE (nixpkgs `submoduleWith`), so
    # the base runs exactly once and the readOnly value resolves.
    test-readonly-base-single-eval = {
      expr =
        let
          roMod =
            { config, ... }:
            {
              freeformType = gmT.lazyAttrsOf gmT.str;
              options._keys = genMerge.mkOption {
                type = gmT.listOf gmT.str;
                internal = true;
                readOnly = true;
              };
              config._keys = builtins.filter (k: !prefixed k) (builtins.attrNames config);
            };
          sub = mount (gmT.submodule roMod) {
            a = "x";
            b = "y";
          };
        in
        {
          keys = sub._keys;
          a = sub.a;
        };
      expected = {
        keys = [
          "a"
          "b"
        ];
        a = "x";
      };
    };

    # The four ELEMENT-WRAPPING containers answer the sub-protocol from their ELEMENT, not from the
    # leaf defaults: `getSubModules` is the element's module set and `substSubModules` rebuilds THIS
    # container over the substituted element. A consumer walking a declared surface through an
    # `attrsOf (submodule …)` registry — the shape gen-schema's `mkInstanceRegistry` mounts — reached
    # `null` before this and could not tell "no module set" from "protocol unimplemented here".
    #
    # THE ORACLE IS SHAPE-AND-LENGTH, never `isNull`: `LIST[0]` and `LIST[1]` are the same answer to
    # `isNull`, and collapsing them is what made two earlier readings of this surface wrong. The
    # rebuilt side is pinned by `describe`, which renders the container AND its element, so rebuilding
    # the right container over the wrong element reads differently from rebuilding it over the right one.
    #
    # EVERY ROW BELOW THE FOUR IS AN ARMED CONTROL and the cell is invalid without them:
    #   · `submodule` — the row that already propagated, unchanged;
    #   · `strLeaf` — `NULL` is the correct answer FOR A LEAF, and it stays;
    #   · `deferredModule` — carries no ELEMENT type, so it MUST NOT be made to propagate one. Its
    #     own module set is empty by construction (gen-merge ships no
    #     `deferredModuleWith`/`staticModules`) and reads `LIST[0]`: having an empty module set is a
    #     different question from propagating an element's, and it is pinned by its own cell below;
    #   · `either`/`oneOf` — they wrap MEMBERS, introduce no path level, and `{ }` is their answer on
    #     nixpkgs too, so they are outside the domain as well;
    #   · `…OverLeaf` — the four over a LEAF element report the LEAF's `NULL`. Without this row a green
    #     result above is equally consistent with a container that answers non-null unconditionally.
    test-containers-propagate-their-element-sub-protocol = {
      expr =
        let
          elem = gmT.submodule strMod;
          row = ty: {
            subModules = shape ty.getSubModules;
            rebuilt = describe (ty.substSubModules [ strMod ]);
          };
        in
        {
          attrsOf = row (gmT.attrsOf elem);
          lazyAttrsOf = row (gmT.lazyAttrsOf elem);
          listOf = row (gmT.listOf elem);
          nullOr = row (gmT.nullOr elem);
          submodule = row elem;
          strLeaf = shape gmT.str.getSubModules;
          deferredModule = shape gmT.deferredModule.getSubModules;
          eitherSubOptions = shape ((gmT.either elem gmT.str).getSubOptions [ ]);
          oneOfSubOptions = shape (
            (gmT.oneOf [
              elem
              gmT.str
            ]).getSubOptions
              [ ]
          );
          attrsOfOverLeaf = shape (gmT.attrsOf gmT.str).getSubModules;
          lazyAttrsOfOverLeaf = shape (gmT.lazyAttrsOf gmT.str).getSubModules;
          listOfOverLeaf = shape (gmT.listOf gmT.str).getSubModules;
          nullOrOverLeaf = shape (gmT.nullOr gmT.str).getSubModules;
        };
      expected = {
        attrsOf = {
          subModules = "LIST[1]";
          rebuilt = "attrsOf of submodule";
        };
        lazyAttrsOf = {
          subModules = "LIST[1]";
          rebuilt = "lazyAttrsOf of submodule";
        };
        listOf = {
          subModules = "LIST[1]";
          rebuilt = "listOf of submodule";
        };
        nullOr = {
          subModules = "LIST[1]";
          rebuilt = "nullOr of submodule";
        };
        submodule = {
          subModules = "LIST[1]";
          rebuilt = "submodule";
        };
        strLeaf = "NULL";
        deferredModule = "LIST[0]";
        eitherSubOptions = "ATTRS{0}";
        oneOfSubOptions = "ATTRS{0}";
        attrsOfOverLeaf = "NULL";
        lazyAttrsOfOverLeaf = "NULL";
        listOfOverLeaf = "NULL";
        nullOrOverLeaf = "NULL";
      };
    };

    # AN EMPTY MODULE SET REPORTS AS EMPTY; A LEAF REPORTS AS ABSENT. `null` was doing two jobs here —
    # "this type has no sub-module concept" and "this type has a module set with nothing in it" — so a
    # `deferredModule` and a `str` gave a consumer the same answer to two different questions. The
    # missing distinction is the design choice, and the encoding now states it: `null` means the leaf's
    # fact and only that, `LIST[0]` means a set that exists and is empty.
    #
    # ★ THE DISCRIMINATING CELL IS THE PAIR, NOT EITHER HALF. `deferredModule ⇒ LIST[0]` on its own is
    # equally consistent with an implementation that answers `LIST[0]` for everything, so the leaf's
    # `NULL` is asserted in the SAME cell — the two rows only both pass if the two facts are actually
    # encoded apart. Shape-and-length throughout: `isNull` cannot see the difference this cell exists
    # to pin, and reading it is what produced two withdrawn measurements of this surface.
    #
    # The nixpkgs rows are an INSTRUMENT control, not the justification: they show the same predicate
    # separating the same two facts on an engine that already does, so a green pair here is the
    # encoding and not `shape` collapsing. What grounds the change is the encoding decision above —
    # gen-merge's empty set is empty because it ships no `staticModules` parameter, which is a fact
    # about its own constructor.
    test-empty-module-set-reports-empty-and-a-leaf-reports-absent = {
      expr = {
        deferredModule = shape gmT.deferredModule.getSubModules;
        strLeaf = shape gmT.str.getSubModules;
        nixpkgsDeferredModule = shape nixpkgsLib.types.deferredModule.getSubModules;
        nixpkgsStrLeaf = shape nixpkgsLib.types.str.getSubModules;
      };
      expected = {
        deferredModule = "LIST[0]";
        strLeaf = "NULL";
        nixpkgsDeferredModule = "LIST[0]";
        nixpkgsStrLeaf = "NULL";
      };
    };

    # The encoding and the REBUILD are one decision, not two: nixpkgs `fixupOptionType` branches on
    # `getSubModules == null` and, for every other type, REPLACES the option's type with
    # `substSubModules opt.options`. A non-null module set left on the leaf's `_m: null` rebuild would
    # therefore hand every mounted option a null type. Measured, that is the plain-mount path: what
    # nixpkgs passes back is the option's own set, `[ ]`.
    #
    # Control rows, same cell: the rebuilt type still MERGES (so it is a type, not a shape that merely
    # looks like one), and the value it produces is the one the un-rebuilt type produces.
    test-deferredModule-rebuilds-over-its-own-empty-set = {
      expr =
        let
          m = {
            options.y = genMerge.mkOption { type = gmT.str; };
          };
          rebuilt = gmT.deferredModule.substSubModules [ ];
        in
        {
          name = rebuilt.name;
          isType = rebuilt._type or "<none>";
          subModules = shape rebuilt.getSubModules;
          rebuiltMergesLikeTheOriginal =
            builtins.length (mount rebuilt m).imports == builtins.length (mount gmT.deferredModule m).imports;
        };
      expected = {
        name = "deferredModule";
        isType = "option-type";
        subModules = "LIST[0]";
        rebuiltMergesLikeTheOriginal = true;
      };
    };

    # SEMANTIC: `submodule.substSubModules` rebuilds a submodule type extended with the option's modules.
    test-substSubModules-rebuilds = {
      expr =
        let
          rebuilt = (gmT.submodule { }).substSubModules [ strMod ];
        in
        {
          name = rebuilt.name;
          isType = rebuilt._type or "<none>";
        };
      expected = {
        name = "submodule";
        isType = "option-type";
      };
    };

    # LAZINESS: nixpkgs' `fixupOptionType` hands `substSubModules` a real module list; the thread
    # marker's recogniser reads the item's `_file` before its imports, so the caller's module is not
    # forced where nixpkgs' own `submodule` does not force it.
    test-substSubModules-does-not-force-the-callers-module = {
      expr =
        (nixpkgsLib.evalModules {
          modules = [
            {
              options.s = nixpkgsLib.mkOption {
                type = gmT.submodule [ (throw "nixpkgs-protocol: the caller's module was forced") ];
              };
            }
          ];
        }).options.s.type.name;
      expected = "submodule";
    };

    # A copy of a built submodule record re-entered through gen's `mkOptionType` door with its
    # `substSubModules` rewritten: an applicable rewrite is taken (`mark` adds `y = 7`), in both
    # engines, and a non-applicable one over a copy stating `getSubModules = null` is never called,
    # as nixpkgs never calls it, so the copy is served (its refusals: `ci/tests-error.nix`,
    # `copy-rebuild`).
    test-a-door-copy-takes-an-applicable-rebuild-and-never-calls-one-without-a-module-set =
      let
        base = gmT.submodule {
          options.x = genMerge.mkOption {
            type = gmT.int;
            default = 1;
          };
        };
        orig = base.substSubModules;
        copies = {
          unmodified = { };
          lambda.substSubModules = m: orig m;
          twoLevel.substSubModules = {
            __functor = _: {
              __functor = _: m: orig m;
            };
          };
          mark.substSubModules =
            m:
            orig (
              m
              ++ [
                {
                  options.y = genMerge.mkOption {
                    type = gmT.int;
                    default = 7;
                  };
                }
              ]
            );
          noModuleSet = {
            substSubModules = 5;
            getSubModules = null;
          };
        };
        door =
          over:
          genMerge.mkOptionType (
            builtins.removeAttrs (base // over) [
              "functor"
              "typeMerge"
              "__mint"
              "__okAt"
              "__payload"
              "__sealed"
              "__typeSelf"
            ]
          );
        read =
          eng: over:
          let
            mods = mkOption: [
              {
                options.o = mkOption {
                  type = door over;
                  default = { };
                };
                config.o.x = 2;
              }
            ];
            c =
              if eng == "np" then
                (nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption; }).config
              else
                (genMerge.evalModuleTree { } (mods genMerge.mkOption)).config;
          in
          {
            inherit (c.o) x;
            y = c.o.y or "absent";
          };
        row = v: {
          gen = v;
          np = v;
        };
      in
      {
        expr = builtins.mapAttrs (_: over: {
          gen = read "gen" over;
          np = read "np" over;
        }) copies;
        expected = {
          unmodified = row {
            x = 2;
            y = "absent";
          };
          lambda = row {
            x = 2;
            y = "absent";
          };
          twoLevel = row {
            x = 2;
            y = "absent";
          };
          mark = row {
            x = 2;
            y = 7;
          };
          noModuleSet = row {
            x = 2;
            y = "absent";
          };
        };
      };

    # The same door copy, with a rewrite whose applicability the door's walk cannot settle, or must not
    # read: a chain of 33 or 40 `__functor` steps ending in the `mark` rebuild is applied as given (past
    # gen-prelude's 32-step fuel; a depth refusal is barred at this interface, ADR-0033), and a functor
    # that throws when applied, over a copy stating `getSubModules = null`, is never run, so the option,
    # its type's name and its description are served as nixpkgs serves them. Both engines.
    test-a-door-copy-applies-a-chain-past-the-walks-fuel-and-never-runs-a-functor-without-a-module-set =
      let
        base = gmT.submodule {
          options.x = genMerge.mkOption {
            type = gmT.int;
            default = 1;
          };
        };
        mark =
          m:
          base.substSubModules (
            m
            ++ [
              {
                options.y = genMerge.mkOption {
                  type = gmT.int;
                  default = 7;
                };
              }
            ]
          );
        chain = k: if k == 0 then mark else { __functor = _: chain (k - 1); };
        copies = {
          chain33.substSubModules = chain 33;
          chain40.substSubModules = chain 40;
          throwingNoModuleSet = {
            substSubModules = {
              __functor = _: throw "nixpkgs-protocol: the copy's functor was run";
            };
            getSubModules = null;
          };
          lambdaNoModuleSet = {
            substSubModules = m: base.substSubModules m;
            getSubModules = null;
          };
        };
        door =
          over:
          genMerge.mkOptionType (
            builtins.removeAttrs (base // over) [
              "functor"
              "typeMerge"
              "__mint"
              "__okAt"
              "__payload"
              "__sealed"
              "__typeSelf"
            ]
          );
        eval =
          eng: over:
          let
            mods = mkOption: [
              {
                options.o = mkOption {
                  type = door over;
                  default = { };
                };
                config.o.x = 2;
              }
            ];
          in
          if eng == "np" then
            nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption; }
          else
            genMerge.evalModuleTree { } (mods genMerge.mkOption);
        read = eng: over: {
          inherit ((eval eng over).config.o) x;
          y = (eval eng over).config.o.y or "absent";
        };
        # the throwing copy's type reads as the lambda copy's does, in the same engine
        typeReads =
          eng:
          let
            ty = over: (eval eng over).options.o.type;
          in
          {
            name = (ty copies.throwingNoModuleSet).name == (ty copies.lambdaNoModuleSet).name;
            description =
              (ty copies.throwingNoModuleSet).description == (ty copies.lambdaNoModuleSet).description;
          };
        both = f: {
          gen = f "gen";
          np = f "np";
        };
      in
      {
        expr = {
          chain33 = both (e: read e copies.chain33);
          chain40 = both (e: read e copies.chain40);
          throwingNoModuleSet = both (e: read e copies.throwingNoModuleSet);
          throwingNoModuleSetType = both typeReads;
        };
        expected = {
          chain33 = both (_: {
            x = 2;
            y = 7;
          });
          chain40 = both (_: {
            x = 2;
            y = 7;
          });
          throwingNoModuleSet = both (_: {
            x = 2;
            y = "absent";
          });
          throwingNoModuleSetType = both (_: {
            name = true;
            description = true;
          });
        };
      };

    # A FOREIGN option root (a nixpkgs submodule copy, never through gen's door) whose `substSubModules`
    # is a chain of 33 `__functor` steps ending in a rebuild that adds `y = 7`: past gen-prelude's
    # 32-step fuel the root's walk has no verdict, and it is mounted as nixpkgs mounts it, not refused
    # (ADR-0033). Both engines.
    test-a-foreign-root-mounts-a-rebuild-chain-past-the-walks-fuel =
      let
        np = nixpkgsLib.types;
        mark =
          m:
          np.submoduleWith {
            modules = m ++ [
              {
                options.y = nixpkgsLib.mkOption {
                  type = np.int;
                  default = 7;
                };
              }
            ];
          };
        chain = k: if k == 0 then mark else { __functor = _: chain (k - 1); };
        root = np.submodule { options.x = nixpkgsLib.mkOption { type = np.int; }; } // {
          substSubModules = chain 33;
        };
        read =
          eng:
          let
            mods = mkOption: [
              {
                options.o = mkOption {
                  type = root;
                  default = { };
                };
                config.o.x = 2;
              }
            ];
            c =
              if eng == "np" then
                (nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption; }).config
              else
                (genMerge.evalModuleTree { } (mods genMerge.mkOption)).config;
          in
          {
            inherit (c.o) x;
            y = c.o.y or "absent";
          };
      in
      {
        expr = {
          gen = read "gen";
          np = read "np";
        };
        expected = {
          gen = {
            x = 2;
            y = 7;
          };
          np = {
            x = 2;
            y = 7;
          };
        };
      };

    # ── THE TREE-AS-A-TYPE IS AN OPTION TYPE ──────────────
    # `(evalModuleTree …).type` is built at the crossing site (`defineType`), under nixpkgs' name for
    # a type whose definitions are modules, `submodule`, so it answers the whole protocol a foreign
    # engine reads. The mounts themselves are asserted in `ci/tests-error.nix` (`tree-type`), where a
    # refusal can be read beside a value.
    #
    # Read through `or`, the way every consumer of an optional protocol field reads it, so an ANSWER
    # of `null` stays distinguishable from a missing attribute.
    test-tree-type-is-an-option-type = {
      expr =
        let
          tree = genMerge.evalModuleTree { } [ { options.a = genMerge.mkOption { type = gmT.str; }; } ];
          ty = tree.type;
        in
        {
          isType = (ty._type or null) == "option-type";
          name = ty.name or "<absent>";
          answered = {
            deprecationMessage = ty.deprecationMessage or "<absent>";
            emptyValue = (ty.emptyValue or { }) ? value;
            nestedTypes = ty.nestedTypes or "<absent>";
            description = ty.description or "<absent>";
            subOptions = builtins.attrNames (ty.getSubOptions [ "s" ]);
          };
          # Every field of the fourteen is present.
          unanswered = builtins.filter (f: !(ty ? ${f})) protocolFields;
        };
      expected = {
        isType = true;
        name = "submodule";
        answered = {
          deprecationMessage = null;
          emptyValue = true;
          nestedTypes = { };
          description = "submodule";
          subOptions = [
            "_module"
            "a"
          ];
        };
        unanswered = [ ];
      };
    };

    # DEEP-FORCING A PUBLISHED DECLARATION TREE OF GEN TYPES REFUSES, for every such tree and not for the
    # tree-type: a published option record of a gen type refuses `valueMeta` by name (`lib/modules.nix`
    # `serveOptions`), and a deep force reads it. With the evaluated keys set aside, a declaration tree of leaf types
    # deep-forces, and so does one holding a free-standing `submodule`: a deep force reaches its empty
    # value, which the bridge's one root evaluation serves. So does one holding an
    # evaluation's own type: its empty value is that evaluation's on-demand `type` child (C). A
    # shallow read of the tree-type answers its name.
    test-a-deep-force-of-a-declaration-tree-meets-the-unanswered-keys = {
      expr =
        let
          child = genMerge.evalModuleTree { } [
            {
              options.a = genMerge.mkOption {
                type = gmT.str;
                default = "x";
              };
            }
          ];
          parentTree = genMerge.evalModuleTree { } [
            { options.inner = genMerge.mkOption { type = child.type; }; }
            {
              config.inner = {
                a = "set";
              };
            }
          ];
          parentSub = genMerge.evalModuleTree { } [
            {
              options.inner = genMerge.mkOption {
                type = gmT.submodule {
                  options.a = genMerge.mkOption {
                    type = gmT.str;
                    default = "x";
                  };
                };
              };
            }
          ];
          parentPlain = genMerge.evalModuleTree { } [
            {
              options.inner = genMerge.mkOption {
                type = gmT.str;
                default = "p";
              };
            }
          ];
          # the engine's own `_module` group is a group of records, not a record
          declarationOnly =
            opts:
            builtins.mapAttrs (
              _: o:
              builtins.removeAttrs o [
                "value"
                "isDefined"
                "definitions"
                "definitionsWithLocations"
                "files"
                "highestPrio"
                "declarationPositions"
                "options"
                "valueMeta"
              ]
            ) (builtins.removeAttrs opts [ "_module" ]);
        in
        {
          deepForceOfDeclTree = resolves parentTree.options;
          plainTypeDeclTree = resolves parentPlain.options;
          declarationsOfTreeTyped = resolves (declarationOnly parentTree.options);
          declarationsOfSubmoduleTyped = resolves (declarationOnly parentSub.options);
          declarationsOfPlainTyped = resolves (declarationOnly parentPlain.options);
          valueSideControl = resolves parentTree.config;
          shallowReadControl = parentTree.options.inner.type.name;
        };
      expected = {
        deepForceOfDeclTree = false;
        plainTypeDeclTree = false;
        declarationsOfTreeTyped = true;
        declarationsOfSubmoduleTyped = true;
        declarationsOfPlainTyped = true;
        valueSideControl = true;
        shallowReadControl = "submodule";
      };
    };

    # The nesting seam in gen's own evaluation: a parent tree declares an option typed with a child
    # tree's `.type` and the child merges the parent's definition.
    test-tree-type-still-nests-in-gen-merge-control = {
      expr =
        let
          child = genMerge.evalModuleTree { } [
            {
              options.a = genMerge.mkOption {
                type = gmT.str;
                default = "x";
              };
            }
          ];
        in
        (genMerge.evalModuleTree { } [
          { options.inner = genMerge.mkOption { type = child.type; }; }
          {
            config.inner = {
              a = "set";
            };
          }
        ]).config;
      expected = {
        inner = {
          a = "set";
        };
      };
    };

    # ── INSIDE gen's OWN EVAL, UNION MEMBERSHIP IS NOT MOUNTING ─────────────────────────────────
    # The boundary is the eval (ADR-0014), so a gen union folded by this engine holds the tree as
    # nesting and owes nixpkgs' answer over the same construction. The family is every
    # member-taking combinator at depth 1 and 2 over the tree, both member orders, with a module and
    # a string definition (`_fixtures/tree-union-family.nix`); a refusal on either side reads
    # `"REFUSED"`, so a construction both engines refuse agrees. Before the tree answered `admits`,
    # 68 of the 180 differed, every one of them this engine's `check` refusal of a union member.
    #
    # The hand cells are the definition shapes the family does not carry — a module written as
    # config, a function, a path, an absolute path string, a relative string and `null` — over the
    # binary union and a three-member one.
    test-tree-union-member-parity-over-the-class =
      let
        family = import ./_fixtures/tree-union-family.nix { inherit evalRequest genMerge nixpkgsLib; };
        try =
          v:
          let
            r = builtins.tryEval (builtins.deepSeq v v);
          in
          if r.success then r.value else "REFUSED";
        referenceTree =
          (nixpkgsLib.evalModules {
            modules = [
              {
                options.a = nixpkgsLib.mkOption {
                  type = nixpkgsLib.types.int;
                  default = 0;
                };
              }
            ];
          }).type;
        hand = {
          either = ts: x: ts.either x ts.str;
          oneOf3 =
            ts: x:
            ts.oneOf [
              ts.str
              ts.int
              x
            ];
        };
        shapes = {
          configAttrset = {
            config.a = 5;
          };
          function = _: { a = 5; };
          pathLiteral = ./_fixtures/def-reading-a5.nix;
          absString = toString ./_fixtures/def-reading-a5.nix;
          relString = "def-reading-a5.nix";
          null = null;
        };
        differs = gen: reference: try gen != try reference;
      in
      {
        expr = {
          family = map (c: "${c.construction}/${c.definition}") (
            builtins.filter (
              c: differs (family.gen c.gen c.value) (family.foreign c.reference c.value)
            ) family.cells
          );
          hand = builtins.concatMap (
            h:
            builtins.concatMap (
              s:
              if
                differs (family.gen (hand.${h} gmT family.T) shapes.${s}) (
                  family.foreign (hand.${h} nixpkgsLib.types referenceTree) shapes.${s}
                )
              then
                [ "${h}/${s}" ]
              else
                [ ]
            ) (builtins.attrNames shapes)
          ) (builtins.attrNames hand);
          cells = builtins.length family.cells;
        };
        # No construction differs. A container of trees under `lazyAttrsOf` (S1 class (a)) answers
        # as nixpkgs does: its position is a container node.
        expected = {
          family = [ ];
          hand = [ ];
          cells = 180;
        };
      };

    # The tree states its gen domain: the module-value domain, the `check` of its reference
    # `(lib.evalModules …).type` — attrset, function, path, absolute path string — and publishes it as
    # its `check`, read off `admits` at the crossing site.
    test-tree-type-states-its-module-domain = {
      expr =
        let
          ty = (genMerge.evalModuleTree { } [ { options.a = genMerge.mkOption { type = gmT.str; }; } ]).type;
        in
        {
          admits = map ty.admits [
            { }
            (_: { })
            ./_fixtures/plain-config.nix
            "/abs"
            "hello"
            3
          ];
          check = map ty.check [
            { }
            "hello"
          ];
        };
      expected = {
        admits = [
          true
          true
          true
          true
          false
          false
        ];
        check = [
          true
          false
        ];
      };
    };

    # ── THE TREE STATES `name` AS NIXPKGS' `submoduleWith` DOES
    # Every cell reads nixpkgs' answer for the same construction in the same cell, beside the
    # literal. The position's last step under every container, `‹name›` over no definitions and in
    # the docs, and the definition's priority: a module's `mkForce`/`mkDefault`/`mkOptionDefault` on
    # `_module.args.name`, or a plain definition, resolves against the position's normal priority.
    test-tree-type-name-bare = nameClass (e: {
      types = [ e.T ];
      defs = [ { } ];
    }) { v.a = "s"; };
    test-tree-type-name-empty = nameClass (e: {
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "‹name›"; };
    test-tree-type-name-attrsOf = nameClass (_: { }) { v.x.a = "x"; };
    test-tree-type-name-lazyAttrsOf = nameClass (e: {
      types = [ (e.ty.lazyAttrsOf e.T) ];
    }) { v.x.a = "x"; };
    test-tree-type-name-listOf =
      nameClass
        (e: {
          types = [ (e.ty.listOf e.T) ];
          defs = [
            [
              { }
              { }
            ]
          ];
        })
        {
          v = [
            { a = "[definition 1-entry 1]"; }
            { a = "[definition 1-entry 2]"; }
          ];
        };
    test-tree-type-name-nullOr = nameClass (e: {
      types = [ (e.ty.nullOr e.T) ];
      defs = [ { } ];
    }) { v.a = "s"; };
    test-tree-type-name-either = nameClass (e: {
      types = [ (e.ty.either e.T e.ty.int) ];
      defs = [ { } ];
    }) { v.a = "s"; };
    test-tree-type-name-oneOf = nameClass (e: {
      types = [
        (e.ty.oneOf [
          e.ty.int
          e.T
        ])
      ];
      defs = [ { } ];
    }) { v.a = "s"; };
    test-tree-type-name-attrsOf-attrsOf = nameClass (e: {
      types = [ (e.ty.attrsOf (e.ty.attrsOf e.T)) ];
      defs = [ { x.y = { }; } ];
    }) { v.x.y.a = "y"; };
    test-tree-type-name-docs = {
      expr = {
        ref = nameCell "ref" "np" (_: {
          docs = true;
        });
        gen = nameCell "own" "gen" (_: {
          docs = true;
        });
      };
      expected = {
        ref.v = "‹name›";
        gen.v = "‹name›";
      };
    };

    test-tree-type-name-control-reads-no-name = nameEdge (e: {
      mods = [
        {
          options.a = e.L.mkOption {
            type = e.leaf.str;
            default = "k";
          };
        }
      ];
    }) { v.x.a = "k"; };
    test-tree-type-name-nested-tree-takes-its-own-position =
      nameEdge
        (e: {
          mods = [
            (
              { name, ... }:
              {
                options.a = e.L.mkOption {
                  type = e.leaf.str;
                  default = name;
                };
                options.t = e.L.mkOption {
                  type = e.leaf.attrsOf (e.treeOf [ e.plain ] { }).type;
                };
                config.t.y = { };
              }
            )
          ];
        })
        {
          v.x = {
            a = "x";
            t.y.a = "y";
          };
        };
    test-tree-type-name-mkIf-false-element = nameEdge (e: {
      defs = [
        {
          x = e.R.mkIf false { };
          y = { };
        }
      ];
    }) { v.y.a = "y"; };
    test-tree-type-name-mkIf-false-bare = nameEdge (e: {
      types = [ e.T ];
      defs = [ (e.R.mkIf false { }) ];
    }) { v.a = "‹name›"; };
    test-tree-type-name-mkIf-false-list = nameEdge (e: {
      types = [ (e.ty.listOf e.T) ];
      defs = [
        [ { } ]
        (e.R.mkIf false [ { } ])
      ];
    }) { v = [ { a = "[definition 1-entry 1]"; } ]; };
    test-tree-type-name-nullOr-null = nameEdge (e: {
      types = [ (e.ty.nullOr e.T) ];
      defs = [ null ];
    }) { v = null; };
    test-tree-type-name-args-mkDefault-yields-to-the-position = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkDefault "dflt"; }
      ];
    }) { v.x.a = "x"; };
    test-tree-type-name-args-plain-is-defined-twice = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = "plain"; }
      ];
    }) { refused = true; };
    test-tree-type-name-args-mkOptionDefault-yields-to-the-position = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkOptionDefault "od"; }
      ];
    }) { v.x.a = "x"; };
    test-tree-type-name-args-mkForce-wins = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkForce "forced"; }
      ];
    }) { v.x.a = "forced"; };
    test-tree-type-name-args-mkDefault-over-the-placeholder = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkDefault "dflt"; }
      ];
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "dflt"; };
    test-tree-type-name-args-plain-over-the-placeholder = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = "plain"; }
      ];
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "plain"; };
    test-tree-type-name-args-mkOptionDefault-ties-the-placeholder = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkOptionDefault "od"; }
      ];
      types = [ e.T ];
      defs = [ ];
    }) { refused = true; };
    test-tree-type-name-args-mkDefault-in-the-docs = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkDefault "dflt"; }
      ];
      docs = true;
    }) { v = "dflt"; };
    test-tree-type-name-caller-specialArgs-wins = nameEdge (_: {
      specialArgs.name = "caller";
    }) { v.x.a = "caller"; };
    test-tree-type-name-caller-specialArgs-wins-over-no-definitions = nameEdge (e: {
      specialArgs.name = "caller";
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "caller"; };
    test-tree-type-name-root-args-do-not-reach-the-child = nameEdge (_: {
      root = [ { _module.args.name = "root"; } ];
    }) { v.x.a = "x"; };
    test-tree-type-name-root-specialArgs-do-not-reach-the-child = nameEdge (_: {
      rootSpecialArgs.name = "rootSA";
    }) { v.x.a = "x"; };
    test-tree-type-name-is-a-config-value = nameEdge (e: {
      mods = [
        (
          { config, ... }:
          {
            options.a = e.L.mkOption {
              type = e.leaf.str;
              default = config._module.args.name;
            };
          }
        )
      ];
    }) { v.x.a = "x"; };
    test-tree-type-name-functor-module = nameEdge (e: {
      mods = [ { __functor = _: e.plain; } ];
    }) { v.x.a = "x"; };
    test-tree-type-name-two-declarations-union-and-name =
      nameEdge
        (e: {
          types = [
            (e.ty.attrsOf e.T)
            (e.ty.attrsOf
              (e.treeOf [
                {
                  options.b = e.L.mkOption {
                    type = e.leaf.str;
                    default = "b";
                  };
                }
              ] { }).type
            )
          ];
        })
        {
          v.x = {
            a = "x";
            b = "b";
          };
        };
    test-tree-type-name-freeform =
      nameEdge
        (e: {
          mods = [
            (
              { name, ... }:
              {
                freeformType = e.leaf.attrsOf e.leaf.str;
                options.a = e.L.mkOption {
                  type = e.leaf.str;
                  default = name;
                };
              }
            )
          ];
          defs = [ { x.extra = "e"; } ];
        })
        {
          v.x = {
            a = "x";
            extra = "e";
          };
        };

    # ── `submodule` STATES `name` AS NIXPKGS' `submoduleWith` DOES ───────────────
    # The tree's construction, on `submodule`: the position's `_module.args.name` definition over the
    # `‹name›` placeholder, so a module's override resolves by priority and a caller's `name`
    # (`withArgs`, nixpkgs' `specialArgs`) outranks both. Each cell reads nixpkgs' answer beside it.
    test-submodule-name-bare = subNameClass (e: {
      types = [ e.T ];
      defs = [ { } ];
    }) { v.a = "s"; };
    test-submodule-name-empty = subNameClass (e: {
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "‹name›"; };
    test-submodule-name-attrsOf = subNameClass (_: { }) { v.x.a = "x"; };
    test-submodule-name-listOf = subNameClass (e: {
      types = [ (e.ty.listOf e.T) ];
      defs = [ [ { } ] ];
    }) { v = [ { a = "[definition 1-entry 1]"; } ]; };
    test-submodule-name-docs = {
      expr = {
        ref = nameCellOf "submodule" "ref" "np" (_: {
          docs = true;
        });
        gen = nameCellOf "submodule" "own" "gen" (_: {
          docs = true;
        });
      };
      expected = {
        ref.v = "‹name›";
        gen.v = "‹name›";
      };
    };
    test-submodule-name-control-reads-no-name = subNameEdge (e: {
      mods = [
        {
          options.a = e.L.mkOption {
            type = e.leaf.str;
            default = "k";
          };
        }
      ];
    }) { v.x.a = "k"; };
    test-submodule-name-args-mkForce-wins = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkForce "forced"; }
      ];
    }) { v.x.a = "forced"; };
    test-submodule-name-args-mkDefault-yields-to-the-position = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkDefault "dflt"; }
      ];
    }) { v.x.a = "x"; };
    test-submodule-name-args-plain-is-defined-twice = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = "plain"; }
      ];
    }) { refused = true; };
    test-submodule-name-args-mkOptionDefault-yields-to-the-position = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkOptionDefault "od"; }
      ];
    }) { v.x.a = "x"; };
    test-submodule-name-args-mkDefault-over-the-placeholder = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkDefault "dflt"; }
      ];
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "dflt"; };
    test-submodule-name-args-mkOptionDefault-ties-the-placeholder = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkOptionDefault "od"; }
      ];
      types = [ e.T ];
      defs = [ ];
    }) { refused = true; };
    test-submodule-name-args-mkDefault-in-the-docs = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkDefault "dflt"; }
      ];
      docs = true;
    }) { v = "dflt"; };
    # A structured module's top-level `meta` is one more definition beside its `config`, as nixpkgs'
    # `unifyModuleSyntax` adds it (`addMeta`: `mkMerge [ config { meta = m.meta; } ]`), so a `config` that is a
    # property or defines `meta` itself keeps both. nixos' acme/default.nix is the `merge` shape; the plain one is
    # the control. Each shape is read against nixpkgs' own evaluation.
    test-a-modules-meta-is-a-definition-beside-its-config =
      let
        L = nixpkgsLib;
        decl = {
          options.meta.doc = L.mkOption {
            type = L.types.path // {
              merge = loc: defs: defs;
            };
            default = [ ];
          };
          options.meta.k = L.mkOption {
            type = L.types.listOf L.types.str;
            default = [ ];
          };
          options.x = L.mkOption { default = 0; };
        };
        meta = {
          doc = "/x/a.md";
          k = [ "m" ];
        };
        shapes = {
          plain = {
            options = { };
            config.x = 1;
            inherit meta;
          };
          merge = {
            options = { };
            config = L.mkMerge [ { x = 1; } ];
            inherit meta;
          };
          ifTrue = {
            options = { };
            config = L.mkIf true { x = 1; };
            inherit meta;
          };
          configHasMeta = {
            options = { };
            config.meta.k = [ "c" ];
            inherit meta;
          };
        };
        read =
          ev: m:
          let
            c =
              (ev [
                decl
                m
              ]).config;
          in
          {
            doc = map (d: d.value) c.meta.doc;
            inherit (c.meta) k;
            inherit (c) x;
          };
      in
      {
        expr = builtins.mapAttrs (_: read (genMerge.evalModuleTree { })) shapes;
        expected = builtins.mapAttrs (_: read (modules: L.evalModules { inherit modules; })) shapes;
      };
    # A nixpkgs constructor that states its own phrase over its container's (`nonEmptyListOf`)
    # keeps it where gen's evaluation rebuilds the declared type over its module set, as nixpkgs' `fixupOptionType`
    # serves that record's own rebuild. Nested in a container, around itself, and over a leaf (no rebuild: the
    # control that the phrase was never lost there), each read against nixpkgs' own evaluation of the same option.
    test-a-rebuilt-container-keeps-its-constructors-phrase =
      let
        t = nixpkgsLib.types;
        sub = t.submodule { options.x = nixpkgsLib.mkOption { type = t.int; }; };
        shapes = {
          overSubmodule = t.nonEmptyListOf sub;
          nested = t.attrsOf (t.nonEmptyListOf sub);
          twice = t.nonEmptyListOf (t.nonEmptyListOf sub);
          overLeaf = t.nonEmptyListOf t.int;
        };
        phrase =
          ev: ty:
          (ev { modules = [ { options.o = nixpkgsLib.mkOption { type = ty; }; } ]; })
          .options.o.type.description;
      in
      {
        expr = builtins.mapAttrs (_: phrase (r: genMerge.evalModuleTree { } r.modules)) shapes;
        expected = builtins.mapAttrs (_: phrase nixpkgsLib.evalModules) shapes;
      };
    # A caller's `config`, `options` and `prefix` are served as nixpkgs serves them
    # (ADR-0039's serve half), at every door a caller's set enters and on every module-set shape: a
    # module reading the key reads the CALLER's value, and a set with no reader evaluates as without
    # it. The fresh key `argand` is the live control: the channel works and the expected table is not
    # vacuous. Each gen door is read against nixpkgs' own door of that shape, in one cell.
    # `baseArgNames` (lib/modules.nix), the one list `refusingSubmodule` reads, is every base
    # module argument a module receives: root and positioned, declaration and value strata, an engine built
    # with nixpkgs' `lib` and one built with none, no caller key. A key added to or dropped from `declArgs` or
    # `baseArgs` without the list reds here.
    test-baseArgNames-is-every-key-the-engine-supplies =
      let
        keysOf =
          gm:
          let
            T = gm.types;
            decl = a: {
              options = builtins.listToAttrs (
                map (k: {
                  name = "d_${k}";
                  value = gm.mkOption {
                    type = T.raw;
                    default = null;
                  };
                }) (builtins.attrNames a)
              );
            };
            val = a: {
              options.v = gm.mkOption {
                type = T.raw;
                default = builtins.attrNames a;
              };
            };
            mods = [
              (a@{ ... }: decl a)
              (a@{ ... }: val a)
            ];
            root = (gm.evalModuleTree { } mods).config;
            sub =
              (gm.evalModuleTree { } [
                {
                  options.s = gm.mkOption {
                    type = T.attrsOf (T.submodule mods);
                    default = { };
                  };
                  config.s.x = { };
                }
              ]).config.s.x;
            dk =
              c:
              map (n: builtins.substring 2 (-1) n) (
                builtins.filter (n: builtins.substring 0 2 n == "d_") (builtins.attrNames c)
              );
          in
          dk root ++ root.v ++ dk sub ++ sub.v;
      in
      {
        expr = builtins.attrNames (
          builtins.listToAttrs (
            map (k: {
              name = k;
              value = null;
            }) (keysOf genMerge ++ keysOf (genMergeWithLib nixpkgsLib))
          )
        );
        expected = genMergeCore.baseArgNames;
      };
    test-reserved-specialArgs-are-served-as-nixpkgs-serves =
      let
        keys = [
          "config"
          "options"
          "prefix"
          "argand"
        ];
        shapes =
          mk: k:
          let
            decl = {
              options.sel = mk {
                type = gmT.raw;
                default = 0;
              };
            };
            reader = args: {
              options.sel = mk {
                type = gmT.raw;
                default = args.${k}.tag or "LOST";
              };
            };
          in
          {
            closed = [ decl ];
            importsAttrs = [ { imports = [ decl ]; } ];
            fnNoRead = [ (_: decl) ];
            fnReader = [ reader ];
            importsReader = [ { imports = [ reader ]; } ];
            mixedReader = [
              { options.other = mk { default = 0; }; }
              reader
            ];
          };
        try =
          e:
          let
            r = builtins.tryEval (builtins.deepSeq e e);
          in
          if r.success then r.value else "REFUSED";
        table =
          mk: door:
          builtins.listToAttrs (
            map (k: {
              name = k;
              value = builtins.mapAttrs (_: ms: try (door ms { ${k}.tag = "CALLER"; })) (shapes mk k);
            }) keys
          );
        nested =
          ev: mkOpt: type: ms: sa:
          (ev {
            modules = [
              { options.t = mkOpt { type = type ms sa; }; }
              { t = { }; }
            ];
          }).config.t.sel;
        npSub =
          ms: sa:
          nixpkgsLib.types.submoduleWith {
            modules = ms;
            specialArgs = sa;
          };
        genSub = ms: sa: (gmT.submodule ms).withArgs sa;
        root =
          mk: ev: ms: sa:
          (ev {
            modules = ms;
            specialArgs = sa;
          }).config.sel;
        npDoors = {
          evalModules = table nixpkgsLib.mkOption (root nixpkgsLib.mkOption nixpkgsLib.evalModules);
          submoduleWith = table nixpkgsLib.mkOption (nested nixpkgsLib.evalModules nixpkgsLib.mkOption npSub);
        };
      in
      {
        expr = {
          evalModuleTree = table genMerge.mkOption (root genMerge.mkOption evalRequest);
          declaredOptions = table genMerge.mkOption (
            ms: sa: (genMerge.declaredOptions { specialArgs = sa; } ms).sel.default
          );
          withArgs = table genMerge.mkOption (nested evalRequest genMerge.mkOption genSub);
          withArgsInNixpkgs = table genMerge.mkOption (
            nested nixpkgsLib.evalModules nixpkgsLib.mkOption genSub
          );
        };
        expected = {
          evalModuleTree = npDoors.evalModules;
          declaredOptions = npDoors.evalModules;
          withArgs = npDoors.submoduleWith;
          withArgsInNixpkgs = npDoors.submoduleWith;
        };
      };
    test-submodule-name-caller-specialArgs-wins = subNameEdge (_: {
      specialArgs.name = "caller";
    }) { v.x.a = "caller"; };
    test-submodule-name-caller-specialArgs-wins-over-no-definitions = subNameEdge (e: {
      specialArgs.name = "caller";
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "caller"; };
    test-submodule-name-is-a-config-value = subNameEdge (e: {
      mods = [
        (
          { config, ... }:
          {
            options.a = e.L.mkOption {
              type = e.leaf.str;
              default = config._module.args.name;
            };
          }
        )
      ];
    }) { v.x.a = "x"; };

    # A SELF-REFERENTIAL type folds in gen's eval and mounts abroad, to the definition itself. The
    # foreign face rebuilds `attrsOf j` over `j`'s own face one level at a time and lazily, so it is
    # unfolded only as deep as the definition reaches; a fence that walked the carried closure to
    # ask whether a tree is inside would not terminate here.
    test-a-self-referential-union-folds-and-mounts = {
      expr =
        let
          j = gmT.either gmT.str (gmT.attrsOf j);
          def = {
            a = {
              b = "x";
            };
            c = "y";
          };
        in
        {
          gen =
            (genMerge.evalModuleTree { } [
              { options.s = genMerge.mkOption { type = j; }; }
              { config.s = def; }
            ]).config.s;
          mounted = mount j def;
        };
      expected = {
        gen = {
          a = {
            b = "x";
          };
          c = "y";
        };
        mounted = {
          a = {
            b = "x";
          };
          c = "y";
        };
      };
    };

    # ── THE FOREIGN SELF-MERGE IS CONTAINED ─────────────────────────────────────────────────────
    # `types.json` is self-referential, so nixpkgs' own `either.typeMerge` unfolds forever on it and
    # dies `stack overflow; max-call-depth exceeded` — an interpreter error rather than a `throw`,
    # which ESCAPES `builtins.tryEval` and kills the runner instead of failing a cell. At HEAD this
    # very cell took the batch asserter down; under the boundary's decidability pre-check the merge
    # answers `null` and the `tryEval` returns.
    #
    # ★ WHAT THIS CELL DISCRIMINATES, AND IT IS THE HALF THE REST OF THE SUITE IS BLIND TO. Seeding
    # the predicate to refuse EVERYTHING (over-refusal) already reds elsewhere in this suite; seeding
    # it to refuse NOTHING is exactly HEAD, and nothing in the suite noticed. This is that direction.
    test-foreign-selfmerge-is-contained = {
      expr =
        (builtins.tryEval (
          builtins.deepSeq (genMergeCore.mergeTypes nixpkgsLib.types.json nixpkgsLib.types.json) true
        )).success;
      expected = true;
    };
    # LIVE CONTROL, same run — and it carries the whole discrimination, because with the guard
    # working BOTH cells read `success = true` and `.success` alone cannot separate a contained
    # merge from a surface that refuses everything. The merged type's NAME is what does: an ordinary
    # foreign pair still reaches nixpkgs' `typeMerge` and comes back with a real type.
    test-foreign-selfmerge-containment-control = {
      expr =
        let
          merged = genMergeCore.mergeTypes nixpkgsLib.types.number nixpkgsLib.types.number;
        in
        {
          contained = (builtins.tryEval (builtins.deepSeq merged true)).success;
          name = merged.name;
        };
      expected = {
        contained = true;
        name = "either";
      };
    };

    # ── THE MODULE-SET TYPES MOUNT AT nixpkgs' PARITY ────────
    # The tree-as-a-type and `submodule` against nixpkgs' own `(evalModules …).type` and
    # `submoduleWith`, over nixpkgs' leaf types (so what is read is the module-set type's crossing,
    # not the vocabulary's descriptions), each in a real `lib.evalModules`. Every cell is relational:
    # the expected side is nixpkgs' own answer over the same construction.

    # nixpkgs merges raw sub-option declarations into an option whose type is named `submodule`
    # (`mergeModules'`), reading the type's `submoduleWith` payload. Typed declaration first.
    test-a-raw-sub-option-joins-a-module-set-type =
      let
        np = nixpkgsLib.types;
        run =
          T:
          (nixpkgsLib.evalModules {
            modules = [
              { options.s = nixpkgsLib.mkOption { type = T; }; }
              {
                options.s.b = nixpkgsLib.mkOption {
                  type = np.str;
                  default = "b";
                };
              }
              { s.a = 5; }
            ];
          }).config.s;
        mods = mk: [
          {
            options.a = mk {
              type = np.int;
              default = 0;
            };
          }
        ];
      in
      {
        expr = {
          tree = run (genMerge.evalModuleTree { } (mods genMerge.mkOption)).type;
          submodule = run (gmT.submodule (mods genMerge.mkOption));
        };
        expected = {
          tree = run (nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption; }).type;
          submodule = run (np.submodule (mods nixpkgsLib.mkOption));
        };
      };

    # The tree reads every definition as a module, `submodule` reads an attribute set as config, so
    # one option declared with both is refused, in either order, in gen's evaluation and abroad, as
    # nixpkgs refuses its own pair ("conflicting shorthandOnlyDefinesConfig values"). The control:
    # two trees declared for one option union their module sets (over an option stating no `default`:
    # two copies of one option both stating it are refused, as nixpkgs' `bothHave` refuses them).
    test-a-tree-and-a-submodule-declared-for-one-option-refuse =
      let
        np = nixpkgsLib.types;
        mods = mk: T: [
          {
            options.known = mk {
              type = T.str;
              default = "k";
            };
          }
        ];
        tree = (genMerge.evalModuleTree { } (mods genMerge.mkOption gmT)).type;
        bareTree =
          (genMerge.evalModuleTree { } [ { options.known = genMerge.mkOption { type = gmT.str; }; } ]).type;
        sub = gmT.submodule (mods genMerge.mkOption gmT);
        treeN = (nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption np; }).type;
        subN = np.submodule (mods nixpkgsLib.mkOption np);
        twice =
          ev: mk: a: b:
          let
            r = builtins.tryEval (
              let
                v =
                  (ev {
                    modules = [
                      { options.x = mk { type = a; }; }
                      { options.x = mk { type = b; }; }
                      { x.known = "v"; }
                    ];
                  }).config.x;
              in
              builtins.deepSeq v v
            );
          in
          if r.success then r.value else "REFUSED";
        gen = twice evalRequest genMerge.mkOption;
        foreign = twice nixpkgsLib.evalModules nixpkgsLib.mkOption;
      in
      {
        expr = {
          gen = [
            (gen tree sub)
            (gen sub tree)
          ];
          foreign = [
            (foreign tree sub)
            (foreign sub tree)
          ];
          nixpkgs = [
            (foreign treeN subN)
            (foreign subN treeN)
          ];
          treeTwiceControl = [
            (gen bareTree bareTree)
            (foreign bareTree bareTree)
          ];
        };
        expected = {
          gen = [
            "REFUSED"
            "REFUSED"
          ];
          foreign = [
            "REFUSED"
            "REFUSED"
          ];
          nixpkgs = [
            "REFUSED"
            "REFUSED"
          ];
          treeTwiceControl = [
            { known = "v"; }
            { known = "v"; }
          ];
        };
      };

    # nixpkgs' docs (`optionAttrSetToDocList`) over an option of each type, bare and under nixpkgs'
    # containers, plain, freeform and declared in a file, read in `make-options-doc`'s own view
    # (`visible && !internal`): byte-equal to nixpkgs' docs over its own type. The full list, the four
    # `_module.*` entries nixpkgs marks internal below the root included, is equal on each entry's
    # name, visibility and type (`docsAll`); their descriptions are gen's own. `cells` keeps the
    # universe from shrinking silently.
    test-the-rendered-docs-of-a-mounted-module-set-type-equal-nixpkgs =
      let
        np = nixpkgsLib.types;
        modsOf =
          mk: shape:
          [
            {
              options.a = mk {
                type = np.int;
                default = 0;
                description = "a";
              };
            }
          ]
          ++ (if shape == "free" then [ { freeformType = np.attrsOf np.int; } ] else [ ])
          ++ (if shape == "path" then [ ./_fixtures/declares-p.nix ] else [ ]);
        args.lib = nixpkgsLib;
        sides = {
          tree = {
            gen =
              shape: (genMerge.evalModuleTree { specialArgs = args; } (modsOf genMerge.mkOption shape)).type;
            ref =
              shape:
              (nixpkgsLib.evalModules {
                modules = modsOf nixpkgsLib.mkOption shape;
                specialArgs = args;
              }).type;
          };
          submodule = {
            gen = shape: (gmT.submodule (modsOf genMerge.mkOption shape)).withArgs args;
            ref =
              shape:
              np.submoduleWith {
                modules = modsOf nixpkgsLib.mkOption shape;
                specialArgs = args;
                shorthandOnlyDefinesConfig = true;
              };
          };
        };
        containers = {
          bare = T: T;
          attrsOf = np.attrsOf;
          listOf = np.listOf;
          nullOr = np.nullOr;
        };
        docsOf =
          T:
          nixpkgsLib.optionAttrSetToDocList
            (nixpkgsLib.evalModules {
              modules = [
                {
                  options.s = nixpkgsLib.mkOption {
                    type = T;
                    description = "s";
                  };
                }
              ];
            }).options;
        docsAll =
          T:
          map (o: {
            inherit (o)
              name
              internal
              visible
              type
              ;
          }) (docsOf T);
        docs =
          T:
          map (o: {
            inherit (o)
              loc
              name
              description
              declarations
              readOnly
              type
              ;
            default = o.default or null;
          }) (builtins.filter (o: o.visible && !o.internal) (docsOf T));
        cells = builtins.concatMap (
          side:
          builtins.concatMap (
            c:
            map
              (shape: {
                name = "${side}/${c}/${shape}";
                differs =
                  docs (containers.${c} (sides.${side}.gen shape))
                  != docs (containers.${c} (sides.${side}.ref shape));
                differsAll =
                  docsAll (containers.${c} (sides.${side}.gen shape))
                  != docsAll (containers.${c} (sides.${side}.ref shape));
              })
              [
                "plain"
                "free"
                "path"
              ]
          ) (builtins.attrNames containers)
        ) (builtins.attrNames sides);
      in
      {
        expr = {
          differ = map (c: c.name) (builtins.filter (c: c.differs) cells);
          differAll = map (c: c.name) (builtins.filter (c: c.differsAll) cells);
          cells = builtins.length cells;
        };
        expected = {
          differ = [ ];
          differAll = [ ];
          cells = 24;
        };
      };

    # A freeform module-set type crosses its freeform datum: nixpkgs' "open submodule of …"
    # description and `_freeformOptions` beside the declared sub-options. The `_module` sub-options
    # are set aside here: the docs cell above compares them.
    test-a-freeform-module-set-type-crosses-its-freeform-type =
      let
        np = nixpkgsLib.types;
        mods = mk: [
          {
            options.a = mk {
              type = np.int;
              default = 0;
            };
          }
          { freeformType = np.attrsOf np.int; }
        ];
        read = T: {
          inherit (T) description;
          subOptions = builtins.filter (k: k != "_module") (builtins.attrNames (T.getSubOptions [ "s" ]));
          nestedTypes = builtins.attrNames T.nestedTypes;
        };
      in
      {
        expr = {
          tree = read (genMerge.evalModuleTree { } (mods genMerge.mkOption)).type;
          submodule = read (gmT.submodule (mods genMerge.mkOption));
        };
        expected = {
          tree = read (nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption; }).type;
          submodule = read (np.submodule (mods nixpkgsLib.mkOption));
        };
      };

    # A gen type inside a nixpkgs reader of `merge.v2`, under nixpkgs'
    # `lib.evalModules`, gives the all-nixpkgs composition's value. Each reader (`either`, `oneOf`,
    # `addCheck` and `coercedTo` in an `either`, `nullOr` in an `either`, the option itself, a
    # `listOf`) holds the gen member and, on the expected side, its nixpkgs twin, over the definition
    # sets that member is read with. `int` over `"s"` is the planted pointwise violation: under v2
    # nixpkgs reads only the `headError`, so a headError without the pointwise check serves `"s"`.
    test-a-gen-type-in-a-nixpkgs-v2-reader-gives-nixpkgs-value =
      let
        np = nixpkgsLib.types;
        tag =
          T: n: p:
          T.mkOptionType {
            name = n;
            check = p;
            merge = _: _: n;
          };
        family = T: {
          eitherIS = T.either (tag T "mI" builtins.isInt) (tag T "mS" builtins.isString);
          nullInt = T.nullOr T.int;
          oneOfIS = T.oneOf [
            (tag T "mI" builtins.isInt)
            (tag T "mS" builtins.isString)
          ];
          attrsInt = T.attrsOf T.int;
          int = T.int;
        };
        all = tag np "mAll" (_: true);
        readers = {
          eitherFirst = m: np.either m all;
          oneOfFirst =
            m:
            np.oneOf [
              m
              np.bool
              all
            ];
          nullOrInEither = m: np.either (np.nullOr m) all;
          addCheckInEither = m: np.either (np.addCheck m (_: true)) all;
          coercedFinalInEither = m: np.either (np.coercedTo np.float toString m) all;
          topLevel = m: m;
          listElem = m: np.listOf m;
        };
        sets = {
          mixedIS = [
            1
            "s"
          ];
          mixedNull = [
            null
            5
          ];
          homInt = [
            1
            1
          ];
          bad = [ "s" ];
          attrsMixed = [
            { a = 1; }
            { a = "s"; }
          ];
        };
        pairs = {
          eitherIS = [
            "mixedIS"
            "homInt"
          ];
          oneOfIS = [ "mixedIS" ];
          nullInt = [
            "mixedNull"
            "homInt"
          ];
          attrsInt = [ "attrsMixed" ];
          int = [ "bad" ];
        };
        run =
          ty: d:
          let
            v =
              (nixpkgsLib.evalModules {
                modules = [ { options.x = nixpkgsLib.mkOption { type = ty; }; } ] ++ map (v: { x = v; }) d;
              }).config.x;
            r = builtins.tryEval (builtins.deepSeq v v);
          in
          if r.success then r.value else "REFUSED";
        census =
          F:
          builtins.mapAttrs (
            r: reader:
            builtins.mapAttrs (
              m: ss:
              nixpkgsLib.genAttrs ss (
                s: run (reader (F.${m})) (if r == "listElem" then [ sets.${s} ] else sets.${s})
              )
            ) pairs
          ) readers;
      in
      {
        expr = census (family gmT);
        expected = census (family np);
      };
    # Its live control: the census reads nixpkgs' later member, its refusal and the gen member's own
    # value, so the cell above is not all one answer.
    test-control-the-v2-reader-census-reads-distinct-answers = {
      expr =
        let
          np = nixpkgsLib.types;
          all = np.mkOptionType {
            name = "mAll";
            check = _: true;
            merge = _: _: "mAll";
          };
          read =
            ty: d:
            let
              r = builtins.tryEval (
                (nixpkgsLib.evalModules {
                  modules = [ { options.x = nixpkgsLib.mkOption { type = ty; }; } ] ++ map (v: { x = v; }) d;
                }).config.x
              );
            in
            if r.success then r.value else "REFUSED";
        in
        {
          later = read (np.either (gmT.either gmT.int gmT.str) all) [
            1
            "s"
          ];
          own = read (np.either (gmT.either gmT.int gmT.str) all) [
            1
            1
          ];
          refused = read gmT.int [ "s" ];
          nullBeside = read (np.either (gmT.nullOr gmT.int) all) [
            null
            5
          ];
        };
      expected = {
        later = "mAll";
        own = 1;
        refused = "REFUSED";
        nullBeside = "mAll";
      };
    };
    # A type publishing a head judgement answers nixpkgs' v2 protocol: a `merge.v2` beside the
    # callable fold, and a `check` stating it is the coherent one, without which nixpkgs'
    # `checkV2MergeCoherence` refuses every mount. A type stating none publishes the bare fold, as
    # nixpkgs' leaves and plain containers do.
    test-an-exported-type-answers-merge-v2-with-a-coherent-check = {
      expr =
        builtins.mapAttrs
          (_: t: {
            v2 = t.merge ? v2;
            coherent = t.check.isV2MergeCoherent or false;
          })
          {
            inherit (gmT) int str;
            either = gmT.either gmT.int gmT.str;
            nullOr = gmT.nullOr gmT.int;
            attrsOf = gmT.attrsOf gmT.int;
          };
      expected = {
        int = {
          v2 = false;
          coherent = true;
        };
        str = {
          v2 = false;
          coherent = true;
        };
        either = {
          v2 = true;
          coherent = true;
        };
        nullOr = {
          v2 = true;
          coherent = true;
        };
        attrsOf = {
          v2 = false;
          coherent = true;
        };
      };
    };
    # An ad-hoc `type // { check = …; }` on a gen type that states
    # no head judgement mounts under nixpkgs' `lib.evalModules` as nixpkgs' own leaf does, which a
    # v2 `merge` would turn into nixpkgs' coherence refusal. Each row reads gen's type beside the
    # nixpkgs twin, over a definition the refinement admits and one it rejects.
    test-an-ad-hoc-check-on-a-gen-leaf-mounts-in-nixpkgs-as-nixpkgs-leaf-does =
      let
        np = nixpkgsLib.types;
        pos = v: builtins.isInt v && v > 0;
        read =
          ty: d:
          let
            v =
              (nixpkgsLib.evalModules {
                modules = [
                  { options.x = nixpkgsLib.mkOption { type = ty; }; }
                  { x = d; }
                ];
              }).config.x;
            r = builtins.tryEval (builtins.deepSeq v v);
          in
          if r.success then r.value else "REFUSED";
        rows = T: {
          intOk = read (T.int // { check = pos; }) 5;
          intBad = read (T.int // { check = pos; }) (-1);
          strOk = read (T.str // { check = v: builtins.isString v && v != ""; }) "a";
          listOk = read (T.listOf (T.int // { check = pos; })) [ 5 ];
        };
      in
      {
        expr = rows gmT;
        expected = rows np;
      };
    # A published option record reads as its path in a string, as nixpkgs' does
    # (`"${options.path.to.it}"`, nixpkgs' `__toString = _: showOption loc`).
    test-a-published-option-record-coerces-to-its-path =
      let
        np = nixpkgsLib.types;
        mods = mk: [
          {
            options.a = mk {
              type = np.int;
              default = 0;
            };
          }
        ];
        read = T: "${(T.getSubOptions [ "s" ]).a}";
      in
      {
        expr = {
          tree = read (genMerge.evalModuleTree { } (mods genMerge.mkOption)).type;
          submodule = read (gmT.submodule (mods genMerge.mkOption));
          evaluation = "${(genMerge.evalModuleTree { } (mods genMerge.mkOption)).options.a}";
        };
        expected = {
          tree = read (nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption; }).type;
          submodule = read (np.submodule (mods nixpkgsLib.mkOption));
          evaluation = "${(nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption; }).options.a}";
        };
      };
  };
}
