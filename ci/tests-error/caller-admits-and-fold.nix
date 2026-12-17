{
  evalRequest,
  lib,
  genMerge,
  genMergeCore,
  nixpkgsLib,
  interface,
  genMergeVocab,
  genMergeWith,
  genMergeWithScope,
  genMergeWithLib,
  genTypes,
  genTypesFlake,
  genLinkset,
  genScope,
  prelude,
  ...
}:
let
  H = import ./_helpers.nix { inherit evalRequest genMerge; };
  inherit (H)
    cfg
    force
    gm
    t
    ;
in
{
  # A `//` copy of a gen container that takes another container's FOLD (`split`, `mergeDefs`,
  # nixpkgs' `merge`) keeps its own `check` and witness, and its fold keeps the witness of the record it was
  # completed with, so the two disagree and the copy's own `check` is owed (`modules.nix` `ownFold`,
  # `threadedAs`, `interface.importedFold`). Each cell served the definition at 67c98f5, where nixpkgs' twin
  # refuses it (its `mergeDefinitions` reads the copy's `check` per definition).
  # A RECORD'S `admits` IS REFUSED OUTSIDE WHEREVER THE FOLD THE ENGINE RUNS GUARDS NONE OF IT. A record
  # stating gen's `admits` and no `verify` is refused by name where its fold carries no guard of that `admits`: through
  # each door, as a `//` copy taking a fold of its own over a completed record and re-entered through a door, as a raw
  # record spelling `_type`, and as a copy of gen's `attrs` taking a fold. Each refusal sits beside its served twin.
  flake.testsError.caller-admits =
    let
      even = v: builtins.isInt v && nixpkgsLib.mod v 2 == 0;
      fold = loc: defs: nixpkgsLib.mergeEqualOption loc defs;
      rec0 = {
        name = "evenT";
        admits = even;
      };
      copy = t.defineType rec0 // {
        mergeDefs = fold;
      };
      read =
        ty: v:
        (cfg {
          modules = [
            { options.x = gm.mkOption { type = ty; }; }
            {
              _file = "a.nix";
              x = v;
            }
          ];
        }).x;
      refused = ty: v: name: {
        expr = builtins.deepSeq (read ty v) null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has definitions `${name}' cannot consume \\(a\\.nix\\)$";
        };
      };
      served = ty: v: {
        expr = read ty v;
        expected = v;
      };
      cases = {
        mkType = t.mkType rec0;
        defineType = t.defineType rec0;
        mkOptionType = gm.mkOptionType rec0;
        raw = rec0;
        rawFold = rec0 // {
          mergeDefs = fold;
        };
        copy = copy;
        redoorDefineType = t.defineType copy;
        redoorMkType = t.mkType copy;
        forgedType = rec0 // {
          _type = "option-type";
          mergeDefs = fold;
        };
      };
      attrsCopy = t.attrs // {
        mergeDefs = fold;
      };
      # A library constant's fold is a record stating its completion, so a copy rewriting only the
      # fold's function keeps `completed`; the engine compares the fold slot too. Raw, the copy keeps its witness. Through
      # `defineType` the witness is re-minted: Lix compares the two equal (functions by object), so the fold slot
      # decides; Nix and Determinate compare them unequal (functions by cell), so the witness alone leaves the copy uncertified.
      foldExtend = {
        attrs = t.attrs;
        optionType = t.optionType;
        deferredModule = t.deferredModule;
      };
      fnCopy =
        c:
        c
        // {
          mergeDefs = c.mergeDefs // {
            __functor =
              _: loc: defs:
              (nixpkgsLib.last defs).value;
          };
        };
      fnDoors = {
        raw = c: c;
        defineType = t.defineType;
      };
      fnCells = nixpkgsLib.concatMapAttrs (
        k: c:
        nixpkgsLib.concatMapAttrs (dn: door: {
          "test-${k}-fold-function-copy-${dn}-refuses-outside" = refused (door (fnCopy c)) "s" k;
        }) fnDoors
      ) foldExtend;
      # A raw `//` copy of a constant restating a narrower `admits` keeps the constant's witness and fold, so the guard
      # compares its `admits` slot with the completion's and reads the narrower one, served inside, refused outside.
      narrowed = {
        attrs = {
          ty = t.attrs // {
            admits = v: builtins.isAttrs v && v ? a;
          };
          inside.a = 1;
          outside.b = 1;
          show = v: v;
          shown.a = 1;
        };
        deferredModule = {
          ty = t.deferredModule // {
            admits = builtins.isAttrs;
          };
          inside = { };
          outside = { ... }: { };
          show = builtins.typeOf;
          shown = "set";
        };
        optionType = {
          ty = t.optionType // {
            admits = v: (v.name or null) == "int";
          };
          inside = t.int;
          outside = t.str;
          show = v: v.name;
          shown = "int";
        };
      };
      narrowedCells = nixpkgsLib.concatMapAttrs (k: c: {
        "test-${k}-copy-restating-a-narrower-admits-refuses-outside" = refused c.ty c.outside k;
        "test-${k}-copy-restating-a-narrower-admits-serves-inside" = {
          expr = c.show (read c.ty c.inside);
          expected = c.shown;
        };
      }) narrowed;
      # The compare's operands and forcing order. A copy whose `admits` is null aborts at the re-read, as the
      # comparison of two key sets of different sizes leaves it uncertified. With a shared `mergeDefs` slot the
      # record's `admits`, the left operand, is forced before the completion's, whichever name the evaluator
      # interned first (which slot a compare forces first otherwise follows that order, so no cell here reads it).
      nullAdmits = ty: {
        expr = builtins.deepSeq (read (ty // { admits = null; }) 1) null;
        expectedError = {
          type = "TypeError";
          msg = "^attempt to call something which is not a function but null: null";
        };
      };
      sharedFold =
        let
          md = {
            __functor = _: t.attrs.mergeDefs;
            completed = C;
          };
          C = t.attrs // {
            admits = abort "x";
            mergeDefs = md;
          };
        in
        t.attrs
        // {
          admits = throw "t";
          mergeDefs = md;
        };
      operandCells = {
        test-anything-copy-with-null-admits-aborts-at-the-re-read = nullAdmits t.anything;
        test-unspecified-copy-with-null-admits-aborts-at-the-re-read = nullAdmits t.unspecified;
        test-a-shared-fold-forces-the-records-admits-first = {
          expr = builtins.deepSeq (read sharedFold { a = 1; }) null;
          expectedError = {
            type = "ThrownError";
            msg = "^t$";
          };
        };
      };
      # A nesting fold is the record's own only while it is the fold the record was completed with
      # (the completion's tie). A `//` copy of a submodule rewriting `threaded`, or replacing the fold whole, is
      # refused outside by the record's own check, raw, through `defineType` and as a container's element; so is an
      # evaluation's own type rewriting `threaded`, as an element, while at the top it keeps its reporting fold's value.
      subOpts.a = gm.mkOption {
        type = t.int;
        default = 0;
      };
      nesting = {
        submodule = t.submodule { options = subOpts; };
        evaluation-type = (gm.evalModuleTree { } [ { options = subOpts; } ]).type;
      };
      lastVal = _loc: defs: (nixpkgsLib.last defs).value;
      nestCopies = {
        threaded =
          r:
          r
          // {
            mergeDefs = r.mergeDefs // {
              threaded = _: lastVal;
            };
          };
        fold =
          r:
          r
          // {
            mergeDefs = {
              __functor = _: lastVal;
              threaded = _: lastVal;
            };
          };
      };
      notSubmodule = ty: v: {
        expr = builtins.deepSeq (read ty v) null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `x' is not of type `submodule', in `a\\.nix'$";
        };
      };
      refusedElement = ty: v: {
        expr = (builtins.tryEval (builtins.deepSeq (read ty v) null)).success;
        expected = false;
      };
      nestCells =
        nixpkgsLib.concatMapAttrs (
          cn: copy:
          nixpkgsLib.concatMapAttrs (dn: door: {
            "test-submodule-${cn}-copy-${dn}-refuses-outside" =
              notSubmodule (door (copy nesting.submodule)) "s";
            "test-submodule-${cn}-copy-${dn}-serves-inside" = served (door (copy nesting.submodule)) { a = 1; };
          }) fnDoors
          // {
            "test-submodule-${cn}-copy-as-listOf-element-refuses-outside" = refusedElement (t.listOf (
              copy nesting.submodule
            )) [ "s" ];
            "test-submodule-${cn}-copy-as-attrsOf-element-refuses-outside" = refusedElement (t.attrsOf (
              copy nesting.submodule
            )) { k = "s"; };
          }
        ) nestCopies
        // nixpkgsLib.concatMapAttrs (dn: door: {
          "test-evaluation-type-threaded-copy-${dn}-as-listOf-element-refuses-outside" =
            refusedElement (t.listOf (door (nestCopies.threaded nesting.evaluation-type)))
              [ "s" ];
          "test-evaluation-type-threaded-copy-${dn}-as-attrsOf-element-refuses-outside" =
            refusedElement (t.attrsOf (door (nestCopies.threaded nesting.evaluation-type)))
              { k = "s"; };
          "test-evaluation-type-threaded-copy-${dn}-serves-its-empty-value-at-the-top" = {
            expr = read (door (nestCopies.threaded nesting.evaluation-type)) { };
            expected.a = 0;
          };
          "test-evaluation-type-threaded-copy-${dn}-serves-inside-at-the-top" = served (door (
            nestCopies.threaded nesting.evaluation-type
          )) { a = 1; };
        }) fnDoors;
      # An import's checked fold is the record's own only while the door that completes the import
      # names it. A `//` copy taking ANOTHER import's fold, as that import completed it or rebuilt without its
      # completion, is refused outside by its own check, raw and through each door, and as a container's element;
      # so is a whole-replaced nesting fold stating `unchecked`. Each serves its in-domain twin.
      evenImport = gm.mkOptionType {
        name = "evenT";
        check = even;
      };
      anyImport = gm.mkOptionType {
        name = "anyT";
        check = _: true;
      };
      npIntFold = (gm.mkOptionType nixpkgsLib.types.int).mergeDefs;
      importCopies = {
        swap-import = evenImport // {
          mergeDefs = anyImport.mergeDefs;
        };
        swap-import-np = cases.defineType // {
          mergeDefs = npIntFold;
        };
        rebuilt-swap-import = evenImport // {
          mergeDefs = builtins.removeAttrs anyImport.mergeDefs [ "completed" ];
        };
        rebuilt-swap-import-np = cases.defineType // {
          mergeDefs = builtins.removeAttrs npIntFold [ "completed" ];
        };
      };
      importDoors = fnDoors // {
        mkOptionType = gm.mkOptionType;
        types-mkOptionType = t.mkOptionType;
      };
      uncheckedFoldCopy = nesting.submodule // {
        mergeDefs = {
          __functor = _: lastVal;
          threaded = _: lastVal;
          unchecked = lastVal;
        };
      };
      notEvenT = ty: v: {
        expr = builtins.deepSeq (read ty v) null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `x' is not of type `evenT'[.] Definition values:\n- In `a\\.nix':[^`]*$";
        };
      };
      # where no fold the door builds judges the copy's check, the engine reads its `admits`, and refuses as raw
      byAdmits = [
        "rebuilt-swap-import-defineType"
        "rebuilt-swap-import-np-defineType"
        "rebuilt-swap-import-np-mkOptionType"
        "rebuilt-swap-import-np-types-mkOptionType"
      ];
      importCells =
        nixpkgsLib.concatMapAttrs (
          cn: copy:
          nixpkgsLib.concatMapAttrs (dn: door: {
            "test-${cn}-copy-${dn}-refuses-outside" =
              if dn == "raw" || builtins.elem "${cn}-${dn}" byAdmits then
                refused (door copy) 3 "evenT"
              else
                notEvenT (door copy) 3;
            "test-${cn}-copy-${dn}-serves-inside" = served (door copy) 4;
          }) importDoors
        ) importCopies
        // {
          test-swap-import-copy-as-listOf-element-refuses-outside =
            refusedElement (t.listOf importCopies.swap-import)
              [
                3
              ];
          test-swap-import-copy-as-attrsOf-element-refuses-outside =
            refusedElement (t.attrsOf importCopies.swap-import)
              {
                k = 3;
              };
          test-submodule-unchecked-fold-copy-defineType-refuses-outside = notSubmodule (t.defineType uncheckedFoldCopy) "s";
          test-submodule-unchecked-fold-copy-defineType-serves-inside =
            served (t.defineType uncheckedFoldCopy)
              {
                a = 1;
              };
        };
    in
    nixpkgsLib.mapAttrs' (
      k: ty: nixpkgsLib.nameValuePair "test-${k}-refuses-outside" (refused ty 3 "evenT")
    ) cases
    // nixpkgsLib.mapAttrs' (
      k: ty: nixpkgsLib.nameValuePair "test-${k}-serves-inside" (served ty 4)
    ) cases
    // {
      test-attrs-fold-copy-refuses-outside = refused attrsCopy 1 "attrs";
      test-attrs-fold-copy-serves-inside = served attrsCopy { a = 1; };
      test-attrs-fold-function-copy-serves-inside = served (fnCopy t.attrs) { a = 1; };
    }
    // fnCells
    // narrowedCells
    // operandCells
    // nestCells
    // importCells;
  flake.testsError.fold-rewrite-check =
    let
      sub = t.submodule {
        key = "fold-rewrite-check-sub";
        options.a = gm.mkOption {
          type = t.int;
          default = 0;
        };
      };
      foldOf =
        b: x:
        b
        // builtins.intersectAttrs {
          split = null;
          mergeDefs = null;
          merge = null;
        } x;
      gen =
        ty: v:
        force
          (gm.evalModuleTree { } [
            { options.x = gm.mkOption { type = ty; }; }
            { x = v; }
          ]).config.x;
      refusedAs = tail: expr: at: name: {
        inherit expr;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `${at}' is not of type `${name}'${tail}$";
        };
      };
      # a threaded fold's check names the file alone, a called one's prints the value the engine read
      refused = refusedAs ", in `<unknown-file>'";
      printed = refusedAs "[.] Definition values:\n- In `<unknown-file>':[^`]*";
      attrsAsList = foldOf (t.attrsOf sub) (t.listOf sub);
      strsOverListFold = {
        name = "strs";
        admits = v: builtins.isList v && builtins.all builtins.isString v;
      }
      // builtins.intersectAttrs {
        split = null;
        mergeDefs = null;
        carries = null;
        substructure = null;
        recarry = null;
        whenEmpty = null;
      } (t.listOf t.int);
    in
    {
      test-an-attrs-with-a-list-fold-is-refused-by-its-own-check = refused (gen attrsAsList [
        { a = 1; }
      ]) "x" "attribute set of \\(submodule\\)";
      test-an-attrs-with-a-list-fold-through-mk-option-type-is-refused-by-its-own-check = refused (gen
        (gm.mkOptionType attrsAsList)
        [ { a = 1; } ]
      ) "x" "attribute set of \\(submodule\\)";
      test-an-attrs-with-a-list-fold-through-derive-type-is-refused-by-its-own-check = refused (gen (
        gm.deriveType
          { }
          "fold-rewrite-check"
          attrsAsList
      ) [ { a = 1; } ]) "x" "attribute set of \\(submodule\\)";
      test-an-attrs-with-a-list-fold-under-gen-attrs-is-refused-by-its-own-check = refused (gen
        (t.attrsOf attrsAsList)
        { k = [ { a = 1; } ]; }
      ) "x[.]k" "attribute set of \\(submodule\\)";
      test-a-nullor-with-a-list-fold-is-refused-by-its-own-check = refused (gen (foldOf (t.nullOr sub) (
        t.listOf sub
      )) [ { a = 1; } ]) "x" "null or \\(submodule\\)";
      test-a-list-with-an-attrs-fold-is-refused-by-its-own-check = refused (gen (foldOf (t.listOf sub) (
        t.attrsOf sub
      )) { j.a = 1; }) "x" "list of \\(submodule\\)";
      # A container's fold stating no witness (a hand-written fold, gen `attrs`' bare fold) owes the check too.
      test-an-attrs-with-a-hand-written-fold-is-refused-by-its-own-check = printed (gen (
        t.attrsOf sub // { mergeDefs = _loc: defs: map (d: d.value) defs; }
      ) [ 1 ]) "x" "attribute set of \\(submodule\\)";
      test-an-attrs-with-a-hand-written-threaded-fold-through-define-type-is-refused-by-its-own-check =
        refused
          (gen (t.defineType (
            t.attrsOf sub
            // {
              mergeDefs = {
                __functor =
                  _: _loc: defs:
                  map (d: d.value) defs;
                threaded =
                  _ev: _loc: defs:
                  map (d: d.value) defs;
              };
            }
          )) [ 1 ])
          "x"
          "attribute set of \\(submodule\\)";
      test-a-list-with-the-attrs-fold-is-refused-by-its-own-check = printed (gen (
        t.listOf sub // { inherit (t.attrs) mergeDefs; }
      ) { a = 1; }) "x" "list of \\(submodule\\)";
      # ADR-0039 (b′)'s CHECK oracle over a copy served beyond nixpkgs: `null` is inside the `nullOr` fold's
      # domain and outside the copy's own `check`, so only that check can refuse it.
      test-an-attrs-with-a-nullor-fold-refuses-null-by-its-own-check =
        refused (gen (foldOf (t.attrsOf sub) (t.nullOr sub)) null) "x"
          "attribute set of \\(submodule\\)";
      # A record that never held a witness, assembled around a stock container's COMPLETED fold, did not
      # complete that fold: no door re-ties it, so the record's own `check` is owed (`admits`, a list of
      # strings, rejects the `[ 1 ]` the `listOf int` fold accepts).
      test-a-witness-less-record-around-a-completed-fold-through-define-type-is-refused-by-its-own-check =
        printed (gen (t.defineType strsOverListFold) [ 1 ]) "x"
          "strs";
      test-a-witness-less-record-around-a-completed-fold-through-mk-option-type-is-refused-by-its-own-check =
        printed (gen (gm.mkOptionType strsOverListFold) [ 1 ]) "x"
          "strs";
      # A record stating `verify` is refused by its verify's reason, never by its base's name: the verify is
      # its declared domain (`ci/tests/fold-witness-verify.nix` serves the split).
      test-a-verify-copy-of-attrs-is-refused-by-its-verify-reason = {
        expr = gen (gm.mkOptionType (
          builtins.removeAttrs (t.attrsOf t.int) [
            "functor"
            "typeMerge"
            "__mint"
            "__okAt"
            "__payload"
            "__sealed"
            "__typeSelf"
          ]
          // {
            verify = v: if v ? a && v ? b then null else "needs a and b";
          }
        )) { a = 1; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `x' is not of the expected type: needs a and b$";
        };
      };
    };
  # A `//` copy of a completed gen container that rewrites its `admits` states a domain its fold
  # never closed over, and the published doors hand it on as the check rewrite it states (`check && admits`, as
  # nixpkgs' `addCheck` conjoins). A value inside the container's own domain and outside the new `admits` is refused
  # by the container's name, in gen's engine and in nixpkgs' `evalModules`, declared once and twice. At a9b46ce
  # every gen cell and every `mkOptionType` cell served the value, and so did `defineType` declared twice in
  # nixpkgs' engine; only `defineType` declared once in nixpkgs' engine refused it (nixpkgs reads the door's
  # published `check`). The inside values these copies serve are `ci/tests/admits-rewrite-door.nix`'s.
  flake.testsError.admits-rewrite-door =
    let
      noB = v: builtins.isAttrs v && !(v ? b);
      containers = {
        listOf = {
          t = t.listOf t.int;
          n = v: builtins.isList v && builtins.length v <= 1;
          out = [
            1
            2
          ];
        };
        attrsOf = {
          t = t.attrsOf t.int;
          n = noB;
          out = {
            a = 1;
            b = 2;
          };
        };
        lazyAttrsOf = {
          t = t.lazyAttrsOf t.int;
          n = noB;
          out = {
            a = 1;
            b = 2;
          };
        };
        nullOr = {
          t = t.nullOr t.int;
          n = v: v == null || (builtins.isInt v && v < 5);
          out = 7;
        };
        either = {
          t = t.either t.int t.str;
          n = builtins.isInt;
          out = "s";
        };
        # The completed records whose fold carried no completion record until it was tied at their
        # constructor (the five constants and `deferredModule`) or at the door that completes them (`submodule`),
        # and `raw`, whose fold is the engine's leaf fold and closes over no domain
        submodule = {
          t = t.submodule {
            options.a = gm.mkOption {
              type = t.int;
              default = 0;
            };
            options.b = gm.mkOption {
              type = t.int;
              default = 0;
            };
          };
          n = noB;
          out = {
            a = 1;
            b = 2;
          };
          # declared twice through `mkOptionType` in nixpkgs' engine, the two copies' module sets are
          # concatenated, and the options both stating `default` are refused at their declarations
          # before any value (nixpkgs' `bothHave`), as nixpkgs refuses its own submodule's pair
          declaredTwice.mk-option-type.nixpkgs = "^gen-merge: The option `x\\.b' in `<unknown-file>' is already declared in `<unknown-file>': both declarations state `default'$";
        };
        # a `deferredModule` copy declared twice through `defineType` is refused at its declarations, before any
        # value, as nixpkgs' `addCheck` of it is through the same door
        deferredModule = {
          t = t.deferredModule;
          n = builtins.isAttrs;
          out = "/nonexistent.nix";
          declaredTwice.define-type = {
            gen = "^gen-merge: option `x' is declared with types that do not merge \\(`deferredModule' and a same-named partner that states no relation this type embeds in\\); declared in <unknown-file>, <unknown-file>$";
            nixpkgs = "^The option `x' in `<unknown-file>' is already declared in `<unknown-file>'\\.$";
          };
        };
        attrs = {
          t = t.attrs;
          n = noB;
          out = {
            a = 1;
            b = 2;
          };
        };
        anything = {
          t = t.anything;
          n = builtins.isInt;
          out = "s";
        };
        raw = {
          t = t.raw;
          n = builtins.isInt;
          out = "s";
        };
        unspecified = {
          t = t.unspecified;
          n = builtins.isInt;
          out = "s";
        };
        optionType = {
          t = t.optionType;
          n = v: (v.name or null) == t.int.name;
          out = t.str;
        };
      };
      doors = {
        define-type = t.defineType;
        mk-option-type = gm.mkOptionType;
      };
      engines = {
        gen = {
          read = mods: (gm.evalModuleTree { } mods).config.x;
          inherit (gm) mkOption;
          msg =
            T:
            "^gen-merge: a definition for option `x' is not of type `${nixpkgsLib.escapeRegex T.description}'"
            # a module set is folded threaded, whose check names the file alone
            + (
              if T.description == "submodule" then
                ", in `<unknown-file>'$"
              else
                "[.] Definition values:\n- In `<unknown-file>':[^`]*$"
            );
        };
        nixpkgs = {
          read = mods: (nixpkgsLib.evalModules { modules = mods; }).config.x;
          inherit (nixpkgsLib) mkOption;
          msg = T: "^A definition for option `x' is not of type `${nixpkgsLib.escapeRegex T.description}'\\.";
        };
      };
      times = {
        once = 1;
        twice = 2;
      };
      cell =
        cn: dn: en: tn:
        let
          C = containers.${cn};
          E = engines.${en};
          T = doors.${dn} (C.t // { admits = C.n; });
        in
        {
          name = "test-an-admits-rewrite-of-${cn}-through-${dn}-declared-${tn}-in-${en}-refuses-by-name";
          value = {
            expr = force (
              E.read (
                builtins.genList (_: { options.x = E.mkOption { type = T; }; }) times.${tn} ++ [ { x = C.out; } ]
              )
            );
            expectedError = {
              type = "ThrownError";
              msg = if tn == "twice" then C.declaredTwice.${dn}.${en} or (E.msg C.t) else E.msg C.t;
            };
          };
        };
      names = builtins.attrNames;
    in
    builtins.listToAttrs (
      builtins.concatMap (
        cn:
        builtins.concatMap (
          dn: builtins.concatMap (en: map (cell cn dn en) (names times)) (names engines)
        ) (names doors)
      ) (names containers)
    );
}
