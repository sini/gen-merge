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
  H = import ./_fixtures/nixpkgs-protocol-helpers.nix { inherit evalRequest genMerge nixpkgsLib; };
  inherit (H)
    gmT
    mount
    protocolFields
    resolves
    strMod
    ;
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
  # class below includes `_checkWitness` and
  # `_substSubModulesWitness`, which the boundary
  # MINTS (so does it `_protoLeafMerge`, a leaf's merge slot, saved where `t` has no `mergeDefs`, and `_mergeWitness` and
  # `_asBuilt`, a container's or a union's slot and its fold without the merges replaced below it) and is never handed — a reader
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
          "_asBuilt"
          "_mergeWitness"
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
        "_substSubModulesWitness"
        "mergeDefs"
        "typeMergeRel"
      ];
      custom = [
        "__phraseWithin"
        "_checkWitness"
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
          "_asBuilt"
          "_mergeWitness"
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
      expr = builtins.mapAttrs (
        _n:
        t@{ merge, ... }:
        if t ? _protoLeafMerge && t._protoLeafMerge == [ merge ] then
          "a leaf's"
        else if
          t ? _mergeWitness && t._mergeWitness == (if t ? mergeDefs.headJudge then merge else [ merge ])
        then
          "a container's"
        else
          "unsaved"
      ) completedByClass;
      expected = {
        str = "a leaf's";
        int = "a leaf's";
        bool = "a leaf's";
        raw = "a leaf's";
        anything = "unsaved";
        deferredModule = "unsaved";
        submodule = "unsaved";
        partialSubmodule = "unsaved";
        attrsOf = "a container's";
        lazyAttrsOf = "a container's";
        listOf = "a container's";
        nullOr = "a container's";
        either = "a container's";
        custom = "unsaved";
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
  };
}
