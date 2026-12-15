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
    resolves
    strMod
    ;
  prefixed = k: builtins.substring 0 1 k == "_";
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
  subA = gmT.submodule { options.a = genMerge.mkOption { type = gmT.str; }; };
  subB = gmT.submodule { options.b = genMerge.mkOption { type = gmT.str; }; };
in
{
  flake.tests.nixpkgs-protocol = {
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
  };
}
