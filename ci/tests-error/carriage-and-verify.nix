{
  evalRequest,
  lib,
  genMerge,
  genMergeCore,
  modulesShLib,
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
    realize
    t
    ;
in
{
  flake.testsError.stock-submodule-freeform-refinement =
    let
      leaf = t.int // {
        verify = n: if n == 7 then "seven" else null;
      };
      read =
        type: o:
        (gm.evalModuleTree { } [
          { options.o = gm.mkOption { inherit type; }; }
          { inherit o; }
        ]).config.o;
      stock = nixpkgsLib.types.submodule {
        freeformType = nixpkgsLib.types.attrsOf leaf;
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `o[.]q' is not of the expected type: seven$";
      };
    in
    {
      test-the-freeform-key-names-the-option-path-and-the-verify = {
        expr = (read stock { q = 7; }).q;
        inherit expectedError;
      };
      test-the-declared-option-speaks-in-the-same-words = {
        expr = (read (t.submodule { options.q = gm.mkOption { type = leaf; }; }) { q = 7; }).q;
        inherit expectedError;
      };
    };

  # A CHECK A FOREIGN WRAPPER STATES OVER A GEN RECORD (`../tests/check-carriage.nix`
  # holds the values). Carried, its refusal is the checked fold's, naming the option and the file.
  # Over a member holding the nested tree the rewritten check is evaluated too (the tree's `check`
  # is its module-value domain), so a failing one refuses as the checked fold and a passing one serves.
  flake.testsError.check-carriage =
    let
      np = nixpkgsLib.types;
      no = _: false;
      tree =
        (gm.evalModuleTree { } [
          {
            options.a = gm.mkOption {
              type = t.int;
              default = 0;
            };
          }
        ]).type;
      sub = t.submodule { options.a = gm.mkOption { type = t.int; }; };
      opt =
        T: V:
        realize {
          modules = [
            { options.s = gm.mkOption { type = T; }; }
            {
              _file = "def.nix";
              s = V;
            }
          ];
        };
      # The type is named by nixpkgs' phrase for the same construction over nixpkgs' own types.
      npSub = np.submodule { options.a = nixpkgsLib.mkOption { type = np.int; }; };
      phrase = ref: nixpkgsLib.escapeRegex ref.description;
      carriedAt = loc: ref: {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `${loc}' is not of type `${phrase ref}', in `def[.]nix'$";
      };
      carried = carriedAt "s";
      adHoc = T: T // { check = v: T.check v && v != { a = 7; } && v != 7; };
      hosted = T: V: opt (np.submodule { options.y = nixpkgsLib.mkOption { type = T; }; }) { y = V; };
      adHocAt = loc: ref: {
        type = "ThrownError";
        msg = "^gen-merge: the option `${loc}' has a type `${phrase ref}' that uses an ad-hoc `type // [{] check = [.][.][.]; [}]' override, which the v2 merge protocol refuses; state the check with `addCheck' instead$";
      };
      oneOfSub = np.oneOf [
        sub
        np.str
        np.int
      ];
      oneOfNpSub = np.oneOf [
        npSub
        np.str
        np.int
      ];
      refusal = loc: wrapper: {
        type = "ThrownError";
        msg =
          "^"
          + nixpkgsLib.escapeRegex (
            "gen-merge: `evalModuleTree' at option `${loc}': the option type `${wrapper}' wraps a copy of a type with a changed `verify', and gen cannot confirm that this fold enforces it. "
            + "State the condition with the stock `types.addCheck' on the original type instead of `verify'; "
            + "it is asked of each definition, before they are merged. "
            + "For a submodule, or a type that holds one outside `either' and `oneOf', put the condition on the submodule's own options."
          )
          + "$";
      };
      cases = import ../copy-recovery.nix { inherit genMerge modulesShLib nixpkgsLib; };
      refuses = run: expectedError: {
        expr = run "a";
        inherit expectedError;
      };
      rejected = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `o[.]k' is not of type `one of \"a\", \"b\"'[.] TypeError: rejected by the copy$";
      };
      invalid = {
        type = "ThrownError";
        msg = "^A definition for option `o[.]k' is not of type `one of \"a\", \"b\"'[.] Definition values:\n- In `<unknown-file>': \"a\"$";
      };
      owedCopy = np.attrsOf np.int // {
        verify = v: if v ? a && v.a == 7 then "rejected by the copy" else null;
      };
    in
    {
      test-a-rewritten-leaf-check-refuses-as-the-checked-fold = {
        expr = opt (np.addCheck t.int no) 5;
        expectedError = carried (np.addCheck np.int no);
      };
      # A `//` copy's `verify` under a foreign container whose functor rebuilds no element:
      # `coercedTo` over a `listOf` holding the copy is refused whole, naming the door, the option and the
      # way out, before any definition is read.
      test-a-verify-copy-no-rebuild-carries-is-refused-by-name = {
        expr =
          let
            E = t.enum "e" [
              "a"
              "b"
            ];
          in
          opt (np.coercedTo np.bool (_: [ "b" ]) (
            np.listOf (E // { verify = v: if v == "a" then "rejected by the copy" else E.verify v; })
          )) [ "b" ];
        expectedError = refusal "s" "coercedTo";
      };
      test-raw-copy-under-null-or = {
        expr = cases.raw "b";
        expectedError = refusal "o" "dagOf";
      };
      test-completed-copy-under-null-or = {
        expr = cases.completed "b";
        expectedError = refusal "o" "dagOf";
      };
      test-completed-attrs-rejects = refuses cases.genDirect rejected;
      test-completed-nested-attrs-rejects = refuses cases.genNested rejected;
      test-add-check-stock-rejects = refuses cases.stockReference invalid;
      test-add-check-bridge-rejects = refuses cases.stockBridge invalid;
      test-add-check-wrapped-rejects = refuses cases.stockWrapped invalid;
      # Re-homed, the refusal is the gen `listOf`'s, so its phrase is `listOf`'s, not the wrapper's.
      test-a-re-homed-non-empty-list-refuses-as-the-checked-fold = {
        expr = opt (np.nonEmptyListOf sub) [ ];
        expectedError = carried (np.listOf npSub);
      };
      test-a-rewritten-check-over-a-union-holding-the-tree-refuses-as-the-checked-fold = {
        expr = opt (np.addCheck (t.either tree t.str) no) { a = 5; };
        expectedError = carried (np.either npSub np.str);
      };
      test-a-passing-rewritten-check-over-a-union-holding-the-tree-is-served = {
        expr =
          (cfg {
            modules = [
              { options.s = gm.mkOption { type = np.addCheck (t.either tree t.str) (_: true); }; }
              {
                s = {
                  a = 5;
                };
              }
            ];
          }).s;
        expected = {
          a = 5;
        };
      };
      test-a-rewritten-check-over-a-nullable-tree-refuses-as-the-checked-fold = {
        expr = opt (np.addCheck (t.nullOr tree) no) { a = 5; };
        expectedError = carried (np.nullOr npSub);
      };
      # The element's segment is nixpkgs `listOf`'s, quoted as nixpkgs' `showOption` quotes it.
      test-a-rewritten-check-over-a-union-member-holding-the-tree-refuses-as-the-checked-fold = {
        expr = opt (t.listOf (np.addCheck (t.either tree t.str) no)) [ { a = 5; } ];
        expectedError = {
          type = "ThrownError";
          msg = ''^gen-merge: a definition for option `s[.]"\[definition 1-entry 1\]"' is not of type `${phrase (np.either npSub np.str)}', in `def[.]nix'$'';
        };
      };
      # An ad-hoc `// { check }` over a stock `either`/`oneOf` holding a gen nesting element states no
      # module set, so re-homed as gen's own union it is refused by name, as nixpkgs refuses it: at the
      # root, under a gen container and under a re-homed nixpkgs one.
      test-an-ad-hoc-check-over-a-re-homed-either-refuses-what-it-rejects = {
        expr = opt (adHoc (np.either sub np.str)) { a = 7; };
        expectedError = adHocAt "s" (np.either npSub np.str);
      };
      test-an-ad-hoc-check-over-a-re-homed-oneOf-refuses-what-it-rejects = {
        expr = opt (adHoc oneOfSub) { a = 7; };
        expectedError = adHocAt "s" oneOfNpSub;
      };
      test-an-ad-hoc-check-over-a-re-homed-either-under-a-gen-container-refuses-what-it-rejects = {
        expr = opt (t.attrsOf (adHoc (np.either sub np.str))) { k.a = 7; };
        expectedError = adHocAt "s[.]k" (np.either npSub np.str);
      };
      test-an-ad-hoc-check-over-a-re-homed-oneOf-under-a-gen-container-refuses-what-it-rejects = {
        expr = opt (t.attrsOf (adHoc oneOfSub)) { k.a = 7; };
        expectedError = adHocAt "s[.]k" oneOfNpSub;
      };
      test-an-ad-hoc-check-over-a-re-homed-either-under-a-nixpkgs-list-refuses-what-it-rejects = {
        expr = opt (np.listOf (adHoc (np.either sub np.str))) [ { a = 7; } ];
        expectedError = adHocAt ''s[.]"\[definition 1-entry 1\]"'' (np.either npSub np.str);
      };
      test-an-ad-hoc-check-over-a-re-homed-oneOf-under-a-nixpkgs-list-refuses-what-it-rejects = {
        expr = opt (np.listOf (adHoc oneOfSub)) [ { a = 7; } ];
        expectedError = adHocAt ''s[.]"\[definition 1-entry 1\]"'' oneOfNpSub;
      };
      # The override on a gen union declared once is refused by name on its own route (the threaded fold
      # of a nesting union), what it admits too; so is one over leaves, and over any gen v2 type.
      test-an-ad-hoc-check-over-a-gen-either-of-a-submodule-refuses-what-it-admits = {
        expr = opt (adHoc (t.either sub t.str)) { a = 1; };
        expectedError = adHocAt "s" (np.either npSub np.str);
      };
      test-an-ad-hoc-check-over-a-gen-either-of-leaves-refuses-what-it-admits = {
        expr = opt (adHoc (t.either t.int t.str)) 1;
        expectedError = adHocAt "s" (np.either np.int np.str);
      };
      test-an-ad-hoc-check-over-a-gen-nullOr-refuses-what-it-admits = {
        expr = opt (adHoc (t.nullOr t.int)) 1;
        expectedError = adHocAt "s" (np.nullOr np.int);
      };
      # A `//` copy's `verify` inside a nixpkgs submodule is refused with gen's own message for the
      # copy declared bare, at the nested option's path: the copy's own `verify` text.
      test-a-verify-copy-inside-a-nixpkgs-submodule-is-refused-as-the-copy-bare = {
        expr = opt (np.submodule {
          options.y = nixpkgsLib.mkOption {
            type = t.int // {
              verify = v: if v == 7 then "rejected by the copy" else null;
            };
          };
        }) { y = 7; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `s[.]y' is not of the expected type: rejected by the copy$";
        };
      };
      # The same over a gen container: the copy's own `verify` text, at the nested option's path.
      test-a-verify-copy-over-a-gen-container-inside-a-nixpkgs-submodule-is-refused-as-the-copy-bare = {
        expr = opt (np.submodule {
          options.y = nixpkgsLib.mkOption {
            type = t.listOf t.int // {
              verify = v: if v == [ 7 ] then "rejected by the copy" else null;
            };
          };
        }) { y = [ 7 ]; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `s[.]y' is not of the expected type: rejected by the copy$";
        };
      };
      # An ad-hoc `// { check }` on a stock submodule's own option is judged as gen's root judges the same
      # declared type: refused by name, the admitted value too. The frontier
      # refold reads no option-level `check`, so the override is read before it.
      test-an-ad-hoc-check-over-a-nixpkgs-either-in-a-stock-host-is-refused-by-name = {
        expr = hosted (adHoc (np.either npSub np.str)) { a = 7; };
        expectedError = adHocAt "s[.]y" (np.either npSub np.str);
      };
      test-an-ad-hoc-check-over-a-nixpkgs-either-in-a-stock-host-refuses-what-it-admits = {
        expr = hosted (adHoc (np.either npSub np.str)) { a = 1; };
        expectedError = adHocAt "s[.]y" (np.either npSub np.str);
      };
      # `canNest` alone would re-home neither of these: the root's own test is asked, so a `coercedTo` (never
      # re-homed) is refused by name over a gen submodule too, and an either of leaves is refused as well.
      test-an-ad-hoc-check-over-a-coercedTo-of-an-either-in-a-stock-host-is-refused-by-name = {
        expr = hosted (adHoc (np.coercedTo np.int (_: { a = 1; }) (np.either npSub np.str))) { a = 7; };
        expectedError = adHocAt "s[.]y" (np.coercedTo np.int (_: { a = 1; }) (np.either npSub np.str));
      };
      test-an-ad-hoc-check-over-a-coercedTo-of-a-gen-either-in-a-stock-host-refuses-what-it-admits = {
        expr = hosted (adHoc (np.coercedTo np.int (_: { a = 1; }) (np.either sub np.str))) { a = 1; };
        expectedError = adHocAt "s[.]y" (np.coercedTo np.int (_: { a = 1; }) (np.either npSub np.str));
      };
      test-an-ad-hoc-check-over-an-either-of-leaves-in-a-stock-host-is-refused-by-name = {
        expr = hosted (adHoc (np.either np.int np.str)) 7;
        expectedError = adHocAt "s[.]y" (np.either np.int np.str);
      };
      test-an-ad-hoc-check-over-a-gen-either-in-a-stock-host-refuses-what-it-rejects = {
        expr = hosted (adHoc (np.either sub np.str)) { a = 7; };
        expectedError = adHocAt "s[.]y" (np.either npSub np.str);
      };
      # The value it admits is refused as well, at the root and in the host alike, over a gen submodule member
      # and over a member owing a `verify` (a `//` copy).
      test-an-ad-hoc-check-over-a-gen-either-refuses-what-it-admits-at-the-root = {
        expr = opt (adHoc (np.either sub np.str)) { a = 1; };
        expectedError = adHocAt "s" (np.either npSub np.str);
      };
      test-an-ad-hoc-check-over-a-gen-either-in-a-stock-host-refuses-what-it-admits = {
        expr = hosted (adHoc (np.either sub np.str)) { a = 1; };
        expectedError = adHocAt "s[.]y" (np.either npSub np.str);
      };
      test-an-ad-hoc-check-over-an-owed-copy-either-refuses-what-it-admits-at-the-root = {
        expr = opt (adHoc (np.either owedCopy np.str)) { a = 1; };
        expectedError = adHocAt "s" (np.either (np.attrsOf np.int) np.str);
      };
      test-an-ad-hoc-check-over-an-owed-copy-either-in-a-stock-host-refuses-what-it-admits = {
        expr = hosted (adHoc (np.either owedCopy np.str)) { a = 1; };
        expectedError = adHocAt "s[.]y" (np.either (np.attrsOf np.int) np.str);
      };
      # A check over the bare tree is carried: its threaded fold judges a rewritten check on both members,
      # the reporting one the option's own fold reads and the strict one an element's reads.
      test-a-rewritten-check-over-the-bare-tree-refuses-as-the-checked-fold = {
        expr = opt (np.addCheck tree no) { a = 5; };
        expectedError = carried npSub;
      };
      test-a-passing-rewritten-check-over-the-bare-tree-is-served = {
        expr =
          (cfg {
            modules = [
              { options.s = gm.mkOption { type = np.addCheck tree (_: true); }; }
              {
                s = {
                  a = 5;
                };
              }
            ];
          }).s;
        expected = {
          a = 5;
        };
      };
    }
    # AN EVALUATION'S OWN TYPE NARROWED BY A CHECK: an `admits`
    # or `check` copy of the tree through `mkOptionType`, an `admits` copy through `defineType`, nixpkgs'
    # `addCheck` and a raw `//` check copy each refuse a definition the narrowing rejects, as the checked fold, at
    # the option and as a `listOf` and an `attrsOf` element. In gen's engine a dropped check is gen's (ADR-0039).
    # `../tests/check-carriage.nix` holds the values each keeps.
    // (
      let
        n = v: builtins.isAttrs v && (v.a or 0) != 5;
        narrowedCheck = tree // {
          check = v: tree.check v && n v;
        };
        narrowed = {
          an-admits-copy-through-mkOptionType = gm.mkOptionType (tree // { admits = n; });
          an-addCheck = np.addCheck tree n;
          a-check-copy-through-mkOptionType = gm.mkOptionType narrowedCheck;
          an-admits-copy-through-defineType = t.defineType (tree // { admits = n; });
          a-raw-check-copy = narrowedCheck;
        };
        positions = {
          option = {
            w = T: T;
            v = x: x;
            loc = "s";
          };
          a-listOf-element = {
            w = t.listOf;
            v = x: [ x ];
            loc = ''s[.]"\[definition 1-entry 1\]"'';
          };
          an-attrsOf-element = {
            w = t.attrsOf;
            v = x: { k = x; };
            loc = "s[.]k";
          };
        };
      in
      builtins.listToAttrs (
        builtins.concatMap (
          m:
          map (p: {
            name = "test-${m}-of-an-evaluations-type-refuses-what-it-rejects-as-${p}";
            value = {
              expr = opt (positions.${p}.w narrowed.${m}) (positions.${p}.v { a = 5; });
              expectedError = carriedAt positions.${p}.loc npSub;
            };
          }) (builtins.attrNames positions)
        ) (builtins.attrNames narrowed)
      )
    );
  # A FOREIGN `addCheck` OVER A MODULE SET (`../tests/module-set-carriage.nix` holds
  # the values). At the top the refusal is the checked fold's, naming the option and the file; at a
  # container's element it is nixpkgs' element fold reading the carried check's `headError`. An ad-hoc
  # `// { check }` override over the submodule is carried the same way (owner-ruled
  # 2026-10-09): what it rejects is refused, and `../tests/module-set-carriage.nix` holds the value it
  # admits.
  flake.testsError.module-set-carriage =
    let
      np = nixpkgsLib.types;
      not7 = v: (v.a or 0) != 7;
      W = np.addCheck (np.submodule {
        options.a = nixpkgsLib.mkOption {
          type = np.int;
          default = 0;
        };
      }) not7;
      sA = np.submodule {
        options.a = nixpkgsLib.mkOption {
          type = np.int;
          default = 0;
        };
      };
      Ah = sA // {
        check = v: sA.check v && not7 v;
      };
      G = t.submodule {
        options.c = gm.mkOption {
          type = t.int;
          default = 0;
        };
      };
      opt =
        ts: V:
        realize {
          modules = map (T: { options.s = gm.mkOption { type = T; }; }) ts ++ [
            {
              _file = "def.nix";
              s = V;
            }
          ];
        };
    in
    {
      test-a-foreign-wrapper-over-a-submodule-beside-a-gen-one-refuses-as-the-checked-fold = {
        expr = opt [
          W
          G
        ] { a = 7; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `s' is not of type `submodule', in `def[.]nix'$";
        };
      };
      test-a-foreign-wrapper-over-a-submodule-element-refuses-by-its-carried-check = {
        expr = opt [ (np.attrsOf W) ] { k.a = 7; };
        expectedError = {
          type = "ThrownError";
          msg = "^A definition for option `s[.]k' is not of type `submodule'[.] TypeError: a definition is rejected by the check of a declaration of this option$";
        };
      };
      test-an-ad-hoc-override-beside-a-gen-submodule-refuses-what-it-rejects = {
        expr = opt [
          Ah
          G
        ] { a = 7; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `s' is not of type `submodule', in `def[.]nix'$";
        };
      };
      test-an-ad-hoc-override-as-an-element-refuses-what-it-rejects = {
        expr = opt [ (np.attrsOf Ah) ] { k.a = 7; };
        expectedError = {
          type = "ThrownError";
          msg = "^A definition for option `s[.]k' is not of type `submodule'[.] TypeError: a definition is rejected by the check of a declaration of this option$";
        };
      };
      # through `mkOptionType`, redeclared beside the plain submodule: the same checked fold
      test-a-checked-submodule-through-mkOptionType-redeclared-refuses-what-it-rejects = {
        expr =
          let
            # no default: the module set is declared twice (see the value cell)
            S = np.submodule { options.a = nixpkgsLib.mkOption { type = np.int; }; };
          in
          opt [
            S
            (gm.mkOptionType (np.addCheck S not7))
          ] { a = 7; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `s' is not of type `submodule', in `def[.]nix'$";
        };
      };
      # as a member of gen's `either`, declared twice: the union refuses as it does declared once
      test-a-checked-submodule-as-a-union-member-redeclared-refuses-what-it-rejects = {
        expr =
          let
            S = np.submodule { options.a = nixpkgsLib.mkOption { type = np.int; }; };
            U = t.either (np.addCheck S not7) t.str;
          in
          opt [
            U
            U
          ] { a = 7; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `s' has definitions no single `either' member accepts [(]`submodule' rejects def[.]nix; `string' rejects def[.]nix[)]$";
        };
      };
    };
  # A type merge that would drop a wrapper's added check MEETS it (owner-ruled
  # 2026-10-06; `mergeTypes`, lib/modules.nix): the pair merges, and the definition the wrapper
  # rejects is refused by the met type, at the top and one level down (`elementRel`, lib/types.nix).
  # `ci/tests/check-family-merge.nix` pins each pair's merged record and verdict.
  flake.testsError.dropped-wrapper-check =
    let
      wi = nixpkgsLib.types.addCheck t.int (x: x > 0);
      wi2 = nixpkgsLib.types.addCheck t.int (x: x > 0);
      u = t.union [ t.int ];
      wu = nixpkgsLib.types.addCheck u (x: x > 0);
      declaredTwice =
        a: b: v:
        realize {
          modules = [
            { options.x = gm.mkOption { type = a; }; }
            { options.x = gm.mkOption { type = b; }; }
            { x = v; }
          ];
        };
      rejects = loc: ty: {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `${loc}' is not of type `${ty}', in `<unknown-file>'$";
      };
    in
    {
      test-a-later-wrappers-check-is-met = {
        expr = declaredTwice t.int wi (-1);
        expectedError = rejects "x" "signed integer";
      };
      test-an-earlier-wrappers-check-is-met = {
        expr = declaredTwice wi t.int (-1);
        expectedError = rejects "x" "signed integer";
      };
      test-two-wrappers-checks-are-met = {
        expr = declaredTwice wi wi2 (-1);
        expectedError = rejects "x" "signed integer";
      };
      test-a-parametric-wrappers-check-is-met = {
        expr = declaredTwice u wu (-1);
        expectedError = rejects "x" "union<int>";
      };
      test-a-wrappers-check-is-met-at-depth = {
        expr = declaredTwice (t.listOf t.int) (t.listOf wi) [ (-1) ];
        expectedError = rejects ''x\."\[definition 1-entry 1\]"'' "signed integer";
      };
    };
  # THE IMPORT PRE-FLIGHT FORCES A FOREIGN LEAF'S `nestedTypes` MEMBERS IN NAME ORDER.
  # `importedDecidable`'s leaf arm asks `{ } == nestedTypes` with `{ }` on the
  # left: the other order asks whether `nestedTypes` is a derivation first, which forces its
  # `type` member ahead of `a` and moves the refusal to the later key's text.
  flake.testsError.imported-pre-flight-order = {
    test-a-foreign-leafs-nested-members-are-forced-in-name-order = {
      expr =
        (cfg {
          modules = [
            {
              options.p = gm.mkOption {
                type = nixpkgsLib.types.str // {
                  nestedTypes = {
                    a = throw "AKEY";
                    type = throw "TKEY";
                  };
                };
              };
            }
            { options.p = gm.mkOption { type = nixpkgsLib.types.str; }; }
            { p = "v"; }
          ];
        }).p;
      expectedError = {
        type = "ThrownError";
        msg = "^AKEY$";
      };
    };
  };
  # The check passes keep every refusal. The value cells are
  # ./tests/check-pass-sharing.nix.
  flake.testsError.check-pass-sharing = {
    # The orphan refusal skips its grouping only where every key of every definition is declared,
    # so an undeclared key beside a declared one in the same definition still refuses. A test that
    # asked whether ANY key were declared would admit this set silently.
    test-an-undeclared-key-beside-a-declared-one-refuses = {
      expr =
        (gm.evalModuleTree { } [
          {
            _file = "/real/D.nix";
            options.g.h = gm.mkOption {
              type = t.int;
              default = 0;
            };
          }
          {
            _file = "/real/F.nix";
            config.g.h = 1;
            config.g.zz = 2;
          }
        ]).config.g.h;
      expectedError = {
        type = "ThrownError";
        msg = "^The option `g\\.zz' does not exist\\. Definition values:\n- In `/real/F\\.nix': 2\n\nDid you mean `g\\.h'\\?$";
      };
    };
    # Two throwing declarations: the declaration fold zips the raw trees and forces their keys in key
    # order, so the first key in key order across the modules refuses (`a`, declared second), not the
    # first module's.
    test-two-throwing-declarations-refuse-in-key-order = {
      expr =
        (gm.evalModuleTree { } [
          { options.b = throw "B"; }
          { options.a = throw "A"; }
        ]).config.a;
      expectedError = {
        type = "ThrownError";
        msg = "^A$";
      };
    };
  };
  # A gen nesting record copied with a `verify` is threaded (`../tests/nesting-verify-copy.nix`
  # holds the values): a value only the merged value shows, its field left to the submodule's default, is
  # refused with the copy's own `verify` text at the option, where it was refused by the called fold's "does
  # not evaluate the nested tree". Through `defineType` gen's readers read the `verify` on the merged value as
  # well; the projection a foreign reader asks is not on this path.
  flake.testsError.nesting-verify-copy =
    let
      S = t.submodule {
        options.a = gm.mkOption {
          type = t.int;
          default = 1;
        };
      };
      rejected = v: if (v.a or 2) != 1 then null else "rejected by p";
      opt =
        ty: v:
        (gm.evalModuleTree { } [
          { options.x = gm.mkOption { type = ty; }; }
          { x = v; }
        ]).config.x;
      msg = "^gen-merge: a definition for option `x' is not of the expected type: rejected by p$";
    in
    {
      test-a-verify-copy-of-a-gen-submodule-refuses-a-defaulted-field-by-name = {
        expr = opt (S // { verify = rejected; }) { };
        expectedError = {
          type = "ThrownError";
          inherit msg;
        };
      };
      test-a-verify-copy-of-a-gen-submodule-through-define-type-refuses-by-name = {
        expr = opt (t.defineType (S // { verify = rejected; })) { };
        expectedError = {
          type = "ThrownError";
          inherit msg;
        };
      };
    };
  # A held check below a container that crossed `mkOptionType` is refused by name (`../tests/attrtag-tag-carriage.nix` and `../tests/door-verify-copy.nix` hold the values): a leaf held at a tag
  # or an element, redeclared, is refused with the meet's text at the held option, and a verify copy held below
  # a stock container, declared alone, with the copy's own `verify` text
  flake.testsError.held-check-through-mk-option-type =
    let
      np = nixpkgsLib.types;
      opt =
        ts: v:
        builtins.deepSeq
          (gm.evalModuleTree { } (map (ty: { options.x = gm.mkOption { type = ty; }; }) ts ++ [ { x = v; } ]))
          .config.x
          null;
      tagOf = ty: np.attrTag { t = nixpkgsLib.mkOption { type = ty; }; };
      leaf = np.addCheck np.int (v: v != 1);
      LL = mk: v: opt [ (gm.mkOptionType (mk leaf)) (gm.mkOptionType (mk leaf)) ] v;
      meet = at: {
        type = "ThrownError";
        msg = "^A definition for option `${at}' is not of type `signed integer'[.] Definition values:";
      };
      copy = t.int // {
        verify = v: if v < 10 then null else "the copy rejects ${toString v}";
      };
      A = mk: v: opt [ (gm.mkOptionType (mk copy)) ] v;
      verified = at: {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `${at}' is not of the expected type: the copy rejects 20$";
      };
    in
    {
      test-a-leaf-tag-redeclared-refuses-by-name = {
        expr = LL tagOf { t = 1; };
        expectedError = meet "x[.]t";
      };
      test-a-leaf-tag-in-a-list-redeclared-refuses-by-name = {
        expr = LL (s: np.listOf (tagOf s)) [ { t = 1; } ];
        expectedError = meet "x[.]\"\\[definition 1-entry 1\\]\"[.]t";
      };
      test-a-leaf-tag-in-a-tag-redeclared-refuses-by-name = {
        expr = LL (s: np.attrTag { u = nixpkgsLib.mkOption { type = tagOf s; }; }) { u.t = 1; };
        expectedError = meet "x[.]u[.]t";
      };
      test-a-leaf-list-element-redeclared-refuses-by-name = {
        expr = LL np.listOf [ 1 ];
        expectedError = meet "x[.]\"\\[definition 1-entry 1\\]\"";
      };
      test-a-leaf-attrs-element-redeclared-refuses-by-name = {
        expr = LL np.attrsOf { k = 1; };
        expectedError = meet "x[.]k";
      };
      test-a-verify-copy-in-attrs-of-refuses-by-name = {
        expr = A np.attrsOf { k = 20; };
        expectedError = verified "x[.]k";
      };
      test-a-verify-copy-in-lazy-attrs-of-refuses-by-name = {
        expr = A np.lazyAttrsOf { k = 20; };
        expectedError = verified "x[.]k";
      };
      test-a-verify-copy-in-list-of-refuses-by-name = {
        expr = A np.listOf [ 20 ];
        expectedError = verified "x[.]\"\\[definition 1-entry 1\\]\"";
      };
      test-a-verify-copy-in-null-or-refuses-by-name = {
        expr = A np.nullOr 20;
        expectedError = verified "x";
      };
      test-a-verify-copy-in-either-refuses-by-name = {
        expr = A (s: np.either s np.str) 20;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has definitions no single `either' member accepts [(]`int' rejects ";
        };
      };
    };
  # A non-v2 copy crossing a door is lifted into the v2 protocol (`interface.rebuildClosed.verifiedMerge.lifted`):
  # its check is read on every definition as its `headError`, and the refusal names the
  # definitions it rejects, as nixpkgs' `checkDefsForError` does (`../tests/verify-carriage.nix` holds the values).
  flake.testsError.verify-carriage =
    let
      Xn = t.defineType (
        nixpkgsLib.types.attrs
        // {
          verify = v: if (v.a or 0) < 10 then null else "rejected";
        }
      );
      defs = [
        {
          _file = "def.nix";
          x = 5;
        }
      ];
      msg = "^A definition for option `x' is not of type `attribute set'\\. TypeError: Definition values:[^-]+- In `def\\.nix': 5$";
    in
    {
      test-a-lifted-copy-refusal-names-the-definitions-its-check-rejects-in-nixpkgs = {
        expr =
          (nixpkgsLib.evalModules {
            modules = [ { options.x = nixpkgsLib.mkOption { type = Xn; }; } ] ++ defs;
          }).config.x;
        expectedError = {
          type = "ThrownError";
          inherit msg;
        };
      };
      test-a-lifted-copy-refusal-names-the-definitions-its-check-rejects-in-gen = {
        expr = (gm.evalModuleTree { } ([ { options.x = gm.mkOption { type = Xn; }; } ] ++ defs)).config.x;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `x' is not of type `attribute set'\\. TypeError: Definition values:[^-]+- In `def\\.nix': 5$";
        };
      };
    };
  # A `verify` is read on the settled value through a threaded nixpkgs wrapper and at the meet (ADR-0039: a
  # verify refines the settled value), so a value it rejects is refused by its own text where nixpkgs, which reads no `verify`,
  # serves it. The shapes are `./tests/_fixtures/threaded-verify-carriage.nix`; the served cells are
  # `./tests/threaded-verify-carriage.nix`. A wrapper's own check over a threaded copy stays the wrapper's, refused
  # under the wrapper's name. RED before the landing: the 16 cells refusing by the verify's text, but in gen's engine
  # the door copies declared last (refused there already) and in nixpkgs' `uniqUniqDoorCopyFirst`; the wrapper-check
  # cells were green there, and hold that the wrapper's check is kept. Each one-edit revert of the construction reds
  # its own cells: the thread's functor rebuild handed back whole (the six wrapper-check cells over a copy), the met
  # record's `typeMerge` re-meeting the bare meet (the four door-copy and met-record cells in nixpkgs' engine), a met
  # record not closed below the thread (`attrsUniqDoorMember` and `uniqUniqDoorCopy*` in gen's engine), and the
  # recursive arm's walk asking for a copy only (`uniqUniqDoorCopy*` in gen's engine).
  flake.testsError.threaded-verify-carriage =
    let
      fx = import ../tests/_fixtures/threaded-verify-carriage.nix {
        gm = genMerge;
        nl = nixpkgsLib;
      };
      refused = engine: name: msg: {
        expr = fx.run engine name;
        expectedError = {
          type = "ThrownError";
          inherit msg;
        };
      };
      byVerify =
        at:
        "^gen-merge: a definition for option `${at}' is not of the expected type: the verify rejects a = 2$";
      byMember =
        at:
        "^gen-merge: a definition for option `${at}' is not of the expected type: the verify rejects b = 5$";
      byUnique =
        at: "^gen-merge: a definition for option `${at}' is not of type `unique', in `<unknown-file>'";
      byEither =
        prefix: at: tail:
        "^${prefix}definition for option `${at}' is not of type `\\(submodule\\) or string'\\. TypeError: ${tail}";
    in
    {
      test-a-threaded-copy-refuses-by-its-verify = refused "gen" "uniqCopy" (byVerify "x");
      test-a-copy-threaded-twice-refuses-by-its-verify = refused "gen" "uniqUniqCopy" (byVerify "x");
      # reading one member forces no other (the served `lazy` cell); forcing the whole value reaches the throw
      test-a-threaded-copy-forced-whole-reaches-the-unread-member =
        refused "gen" "uniqCopyLazy"
          "threaded-verify-carriage: b forced";
      test-a-met-door-copy-refuses-by-its-verify = refused "gen" "doorBoth" (byVerify "x\\.k");
      test-a-met-types-door-copy-refuses-by-its-verify = refused "gen" "typesDoorBoth" (byVerify "x\\.k");
      test-a-raw-copy-third-of-three-refuses-by-its-verify = refused "gen" "rawThird" (byVerify "x\\.k");
      test-a-raw-copy-third-of-three-refuses-by-its-verify-in-nixpkgs = refused "np" "rawThird" (
        byVerify "x\\.k"
      );
      test-a-both-copy-declared-last-refuses-by-its-check =
        refused "gen" "doorBothLast"
          "^gen-merge: a definition for option `x\\.k' is not of type `\\(submodule\\) or string', in `<unknown-file>'";
      test-a-both-copy-declared-last-refuses-by-its-check-in-nixpkgs = refused "np" "doorBothLast" (
        byEither "A " "x\\.k" "a definition is rejected by the check of a declaration"
      );
      test-a-member-reading-verify-refuses-a-rejected-member = refused "gen" "rawThirdMemberBad" (
        byMember "x\\.k"
      );
      test-a-member-reading-verify-refuses-a-rejected-member-in-nixpkgs =
        refused "np" "rawThirdMemberBad"
          (byMember "x\\.k");
      test-a-wrapper-check-over-a-threaded-copy-refuses-by-the-wrapper =
        refused "gen" "checkOverUniqCopy"
          (byUnique "x");
      test-a-wrapper-overlay-over-a-threaded-copy-refuses-by-the-wrapper =
        refused "gen" "overlayOverUniqCopy"
          (byUnique "x");
      test-a-wrapper-check-over-a-threaded-copy-in-attrs-refuses-by-the-wrapper =
        refused "gen" "checkOverUniqCopyInAttrs"
          (byUnique "x\\.k");
      test-a-wrapper-check-over-a-threaded-door-copy-refuses-by-the-wrapper =
        refused "gen" "checkOverUniqDoorCopy"
          (byUnique "x");
      test-a-wrapper-check-over-a-plain-element-refuses-by-the-wrapper =
        refused "gen" "checkOverUniqPlain"
          (byUnique "x");
      test-a-wrapper-overlay-over-a-plain-element-refuses-by-the-wrapper =
        refused "gen" "overlayOverUniqPlain"
          (byUnique "x");
      test-a-wrapper-check-over-a-plain-element-in-attrs-refuses-by-the-wrapper =
        refused "gen" "checkOverUniqPlainInAttrs"
          (byUnique "x\\.k");
      test-a-wrapper-check-closed-in-place-refuses-by-the-wrapper =
        refused "gen" "uniqCheckOverUniqCopy"
          (byUnique "x");
      test-a-wrapper-check-closed-in-place-over-a-door-copy-refuses-by-the-wrapper =
        refused "gen" "uniqCheckOverUniqDoorCopy"
          (byUnique "x");
      test-a-wrapper-check-closed-in-place-refuses-by-the-verify =
        refused "gen" "uniqCheckOverUniqCopyVerify"
          (byVerify "x");
      test-door-copies-declared-last-refuse-by-the-verify = refused "gen" "twoDoorCopiesLast" (
        byVerify "x"
      );
      test-door-copies-declared-last-refuse-by-the-verify-in-nixpkgs = refused "np" "twoDoorCopiesLast" (
        byEither "A " "x" "the verify rejects a = 2"
      );
      test-a-door-copy-declared-last-refuses-by-the-verify = refused "gen" "oneDoorCopyLast" (
        byVerify "x"
      );
      test-a-door-copy-declared-last-refuses-by-the-verify-in-nixpkgs = refused "np" "oneDoorCopyLast" (
        byEither "A " "x" "the verify rejects a = 2"
      );
      test-a-met-record-below-a-threaded-wrapper-refuses-by-the-member-verify =
        refused "gen" "attrsUniqDoorMember"
          (byMember "x\\.k");
      test-a-met-record-below-a-threaded-wrapper-refuses-by-the-member-verify-in-nixpkgs =
        refused "np" "attrsUniqDoorMember"
          (byMember "x\\.k");
      test-a-met-record-below-two-threaded-wrappers-refuses-by-the-verify =
        refused "gen" "uniqUniqDoorCopyThird"
          (byVerify "x");
      test-a-met-record-below-two-threaded-wrappers-refuses-by-the-verify-in-nixpkgs =
        refused "np" "uniqUniqDoorCopyThird"
          (byVerify "x");
      test-a-met-record-first-below-two-threaded-wrappers-refuses-by-the-verify =
        refused "gen" "uniqUniqDoorCopyFirst"
          (byVerify "x");
      test-a-met-record-first-below-two-threaded-wrappers-refuses-by-the-verify-in-nixpkgs =
        refused "np" "uniqUniqDoorCopyFirst"
          (byVerify "x");
    };
  # A `carries` stated by hand that a read has no answer of the record's own for is refused by name,
  # catchably, at the read (ADR-0025 item 1): each cell below was an uncatchable
  # `attribute … missing`, `expected a set` or `elemAt` abort before. The refusal text is one file,
  # `lib/carries-text.nix`, imported at each read with that read's name and role, so a cell pins the
  # text and the arguments of the read it reaches.
  # The served shapes are in `./tests/hand-made-carriage.nix`.
  flake.testsError.hand-made-carriage =
    let
      subModule = {
        key = "hand-made-carriage-sub";
        options.a = gm.mkOption {
          type = t.int;
          default = 0;
        };
      };
      sub = t.submodule subModule;
      # A submodule refusing a base module argument, built by `mkSubmodule`'s other record.
      rsub = gm.refusingSubmodule null [ "config" ] subModule;
      v1.a = 1;
      notSet = ty: ty // { carries = 5; };
      noElem = ty: ty // { carries.alternatives = [ sub ]; };
      # `x` declared once (`ty` at a gen `attrsOf`, or at the root) or twice, in gen's engine or
      # nixpkgs'.
      gen =
        decls: v:
        builtins.deepSeq (gm.evalModuleTree { } (decls gm.mkOption ++ [ { x = v; } ])).config.x null;
      np =
        decls: v:
        builtins.deepSeq
          (nixpkgsLib.evalModules { modules = decls nixpkgsLib.mkOption ++ [ { x = v; } ]; }).config.x
          null;
      once = ty: mkOption: [ { options.x = mkOption { type = ty; }; } ];
      twice = ty: mkOption: once ty mkOption ++ once ty mkOption;
      msg =
        name: role:
        "^gen-merge: the option type `${name}' states a `carries' gen cannot read at `${role}': `carries' "
        + "states by role what a type carries \\(`element', `alternatives' or `moduleSet'\\), as an attribute "
        + "set its constructor writes beside its `recarry' and its fold, so a `carries' stated by hand \\(a "
        + "`//' over a constructed type, or a descriptor's own\\) must state the role its readers ask for\\. "
        + "Build the type with its constructor over what it should carry, or state `carries' and `recarry' "
        + "together in `types\\.mkType'$";
      refused = expr: name: role: {
        inherit expr;
        expectedError = {
          type = "ThrownError";
          msg = msg name role;
        };
      };
    in
    {
      # `interface.importedWrapped`: the roles it lists are not a set.
      test-a-carries-that-is-no-set-under-gen-attrs-is-refused-by-name = refused (gen (once (
        t.attrsOf (notSet (t.attrsOf sub))
      )) { k.j = v1; }) "attrsOf" "carries";
      # `interface.importedDecidable`: its one-element arm tests the element, and the general arm refuses.
      test-a-carries-that-is-no-set-declared-twice-is-refused-by-name = refused (gen (twice (
        t.defineType (notSet (t.attrsOf sub))
      )) { j = v1; }) "attrsOf" "carries";
      # `interface.roleOf`, through `exportTypeWith`: the export reads the role it carries.
      test-a-carries-that-is-no-set-declared-twice-in-nixpkgs-is-refused-by-name = refused (np (twice (
        t.defineType (notSet (t.attrsOf sub))
      )) { j = v1; }) "attrsOf" "carries";
      # `interface.joinRenames`: a role with no spelling is refused at that role.
      test-a-carries-of-an-unknown-role-declared-twice-is-refused-by-name = refused (gen (twice (
        gm.mkOptionType (sub // { carries.foo = sub; })
      )) v1) "submodule" "foo";
      # `interface.joinRenames`: the roles it spells are not a set.
      test-a-carries-that-is-no-set-joined-twice-is-refused-by-name =
        refused (gen (twice (gm.mkOptionType (notSet sub))) v1) "submodule"
          "carries";
      # Each constructor's `recarry`, its own role absent from what a nixpkgs redeclaration hands it.
      test-a-tree-type-carrying-no-module-set-declared-twice-in-nixpkgs-is-refused-by-name = refused (np (
        twice
          (
            t.defineType (
              noElem (gm.evalModuleTree { } [ { options.a = gm.mkOption { type = t.int; }; } ]).type
            )
          )
      ) v1) "submodule" "moduleSet";
      test-a-submodule-carrying-no-module-set-declared-twice-in-nixpkgs-is-refused-by-name =
        refused (np (twice (t.defineType (noElem sub))) v1) "submodule"
          "moduleSet";
      test-a-list-carrying-no-element-declared-twice-in-nixpkgs-is-refused-by-name = refused (np (twice (
        t.defineType (noElem (t.listOf sub))
      )) [ v1 ]) "listOf" "element";
      test-an-attrs-carrying-no-element-declared-twice-in-nixpkgs-is-refused-by-name = refused (np
        (twice (t.defineType (noElem (t.attrsOf sub))))
        { j = v1; }
      ) "attrsOf" "element";
      test-a-nullor-carrying-no-element-declared-twice-in-nixpkgs-is-refused-by-name =
        refused (np (twice (t.defineType (noElem (t.nullOr sub)))) v1) "nullOr"
          "element";
      test-an-either-carrying-one-alternative-declared-twice-in-nixpkgs-is-refused-by-name =
        refused (np (twice (t.defineType (noElem (t.either sub t.str)))) v1) "either"
          "alternatives";
      test-a-refusing-submodule-carrying-no-module-set-declared-twice-in-nixpkgs-is-refused-by-name =
        refused (np (twice (t.defineType (noElem rsub))) v1) "submodule"
          "moduleSet";
      test-a-post-fold-carrying-no-element-declared-twice-in-nixpkgs-is-refused-by-name = refused (np (
        twice
          (t.defineType (noElem (t.postFold (v: v) sub)))
      ) v1) "postFold" "element";
      # The published path: a fresh descriptor through `types.mkType` whose `carries` is no set.
      test-a-fresh-descriptor-whose-carries-is-no-set-is-refused-by-name =
        let
          crate = {
            name = "crate";
            carries = 5;
            recarry = _: crate;
            substructure = {
              declares = _: { };
              modules = null;
              rebuild = _: null;
            };
            admits = builtins.isInt;
            mergeDefs = _: defs: (builtins.head defs).value;
          };
        in
        refused (gen (once (t.defineType (t.mkType crate))) 1) "crate" "carries";
    };
  # ── THE WHOLE-VALUE JUDGEMENT'S PROPAGATED THROWS ─────────────────────────────
  # `verifyValue` answers `null` or a refusal string, except where the fold itself throws something no position
  # publishes: a payload the type's depth forces (G6′, the value's own error), a gen type's own fold refusing the
  # definition or the value it made of it, and a foreign nixpkgs record whose refusal nixpkgs throws below its head
  # (its `headError` is shallow, and its v1 `check` is per definition), which propagates as nixpkgs' own text rather
  # than reading as `null` (OQ1 as ruled). `ci/tests/verify-value.nix` and `verify-value-fold.nix` read these as "not
  # served"; here, which throw each is.
  # Red at gen-merge main f251ddb: `verifyValue` is absent, so each cell aborts on the missing attribute.
  flake.testsError.verify-value =
    let
      nl = nixpkgsLib;
      nt = nl.types;
      nS = nt.submodule { options.port = nl.mkOption { type = nt.int; }; };
      only = defs: (builtins.head defs).value;
      picky = t.mkOptionType {
        name = "picky";
        verify = v: if builtins.isInt v then null else "not an int";
        merge = _: defs: if only defs == 22 then throw "no 22" else only defs;
      };
      tenfold = t.mkOptionType {
        name = "tenfold";
        verify = v: if builtins.isInt v && v < 100 then null else "must be under 100";
        merge = _: defs: only defs * 10;
      };
      positional = t.mkOptionType {
        name = "positional";
        check = builtins.isInt;
        merge = loc: _: throw "option ${builtins.head loc} is not allowed";
      };
      judged = T: v: force (gm.verifyValue T v);
    in
    {
      test-a-payload-the-key-set-forces-propagates-its-own-throw = {
        expr = judged (t.attrsOf t.raw) { a = throw "a payload of its own"; };
        expectedError = {
          type = "ThrownError";
          msg = "^a payload of its own$";
        };
      };
      test-a-foreign-container-refusal-below-its-head-propagates = {
        expr = judged (nt.attrsOf nt.int) { a = "x"; };
        expectedError = {
          type = "ThrownError";
          msg = "^A definition for option `a' is not of type `signed integer'\\. Definition values:";
        };
      };
      test-a-foreign-container-inside-a-gen-one-propagates-at-its-path = {
        expr = judged (t.attrsOf (nt.attrsOf nt.int)) { a.b = "x"; };
        expectedError = {
          type = "ThrownError";
          msg = "^A definition for option `a\\.b' is not of type `signed integer'\\. Definition values:";
        };
      };
      test-a-foreign-submodule-inside-a-gen-container-propagates-at-its-path = {
        expr = judged (t.attrsOf nS) { a.port = "x"; };
        expectedError = {
          type = "ThrownError";
          msg = "^A definition for option `a\\.port' is not of type `signed integer'\\. Definition values:";
        };
      };
      # Red at gen-merge main 82428d47: one definition never reached a gen type's own fold, so these read `null`.
      test-a-leaf-merge-refusing-one-definition-propagates-its-own-throw = {
        expr = judged picky 22;
        expectedError = {
          type = "ThrownError";
          msg = "^no 22$";
        };
      };
      test-a-leaf-merge-refusing-inside-a-submodule-propagates-its-own-throw = {
        expr = judged (t.attrsOf (t.submodule { options.p = gm.mkOption { type = picky; }; })) {
          a.p = 22;
        };
        expectedError = {
          type = "ThrownError";
          msg = "^no 22$";
        };
      };
      test-a-merged-value-outside-the-type-propagates-the-option-refusal-at-its-path = {
        expr = judged (t.attrsOf tenfold) { a = 22; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `a' is not of the expected type: must be under 100";
        };
      };
      # the judged value itself is at the position `<value>`, so a text built from the position has one to read
      test-a-merge-whose-text-reads-its-position-throws-at-the-value = {
        expr = judged positional 22;
        expectedError = {
          type = "ThrownError";
          msg = "^option <value> is not allowed$";
        };
      };
    };
}
