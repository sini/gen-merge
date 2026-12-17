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
    realize
    t
    ;
in
{
  # Which message fires at gen-merge's doors — the options steps of
  # `evalModuleTree`, `declaredOptions` and `deriveType` —
  # each through `prelude.door`'s shared checks (R6: names the door first, the construct last).
  # `ci/tests/door-checks.nix` pins that each refusal is catchable and that the record still admits
  # an extra field; this suite pins the exact wording. Every cell forces only the application,
  # since each door refuses there. `lint`, `mkCoreValue`, `bandedLeaves` and `mergeTypes` are
  # positional and carry no field check.
  flake.testsError.door-checks =
    let
      # gen-prelude's refusal text, composed with this library's own literal door, field and
      # accepted set: every assertion kept, none of gen-prelude's wording copied.
      inherit (prelude) refusals;
      pin = text: {
        type = "ThrownError";
        msg = "^" + prelude.escapeRegex text + "$";
      };
      evalOptions = [
        "specialArgs"
        "check"
        "prefix"
        "coreShortCircuit"
        "warmFrom"
        "editedModules"
        "class"
      ];
      # A field the cell does not name: rendered at a sentinel, which then stands for `[^']+`.
      anyField = "zz7jltkfield";
    in
    {
      test-eval-module-tree-unknown-option-named = {
        expr = builtins.seq (gm.evalModuleTree { notAnOption = 1; }) null;
        expectedError = pin (refusals.unknownOption "gen-merge.evalModuleTree" evalOptions "notAnOption");
      };
      # The unmigrated one-record call: `modules` is refused by name, as an option this door lacks.
      test-eval-module-tree-old-one-record-shape-named = {
        expr = builtins.seq (gm.evalModuleTree { modules = [ ]; }) null;
        expectedError = pin (refusals.unknownOption "gen-merge.evalModuleTree" evalOptions "modules");
      };
      test-eval-module-tree-non-set-options-named = {
        expr = builtins.seq (gm.evalModuleTree "modules") null;
        expectedError = pin (refusals.optionsNotASet "gen-merge.evalModuleTree" evalOptions "modules");
      };
      test-declared-options-old-one-record-shape-named = {
        expr = builtins.seq (gm.declaredOptions { modules = [ ]; }) null;
        expectedError = pin (
          refusals.unknownOption "gen-merge.declaredOptions" [ "specialArgs" "prefix" ] "modules"
        );
      };
      # The unmigrated `deriveType base spec` call: the base, a type record, is read as the options.
      test-derive-type-old-base-first-shape-named =
        let
          p = pin (
            refusals.unknownOption "gen-merge.deriveType" [
              "key"
              "fields"
              "mint"
              "name"
              "description"
            ] anyField
          );
        in
        {
          expr = builtins.seq (gm.deriveType t.str) null;
          expectedError = p // {
            msg = builtins.replaceStrings [ anyField ] [ "[^']+" ] p.msg;
          };
        };
    };
  # `deriveType`'s refusals, each by name: a base that is not a completed option
  # type, a delta reaching past metadata, no `id`, a `key` Nix `==` cannot decide, and a demand for
  # the identity of a sealed derivation. The two declaration cells read a relation's own reason
  # through the declaration plane; `ci/tests/derive-type.nix` holds the refusals as values.
  flake.testsError.derive-type =
    let
      # The fixtures state a spec with its `id`; the door takes the `id` positionally.
      tagged.id = "tagged";
      derive = b: spec: gm.deriveType (builtins.removeAttrs spec [ "id" ]) spec.id b;
      declared =
        a: b:
        realize {
          modules = [
            { options.o = gm.mkOption { type = a; }; }
            { options.o = gm.mkOption { type = b; }; }
            { o = "a"; }
          ];
        };
      refusal = msg: {
        type = "ThrownError";
        inherit msg;
      };
    in
    {
      test-a-constructor-is-not-a-base = {
        expr = force (derive t.listOf tagged);
        expectedError = refusal "^gen-merge: `deriveType' over `<not a type>': the base is a function, not a type \\(a type constructor must be applied\\)$";
      };
      test-an-uncompleted-record-is-not-a-base = {
        expr = force (derive (genMergeVocab.mkType { name = "m"; }) tagged);
        expectedError = refusal "^gen-merge: `deriveType' over `m': the base has not been completed \\(it states no foreign protocol; build it through `defineType' first\\)$";
      };
      test-an-option-descriptor-is-not-a-base = {
        expr = force (derive (gm.mkOption { type = t.str; }) tagged);
        expectedError = refusal "^gen-merge: `deriveType' over `<unnamed>': the base is a tagged `option' value, not a type$";
      };
      test-a-delta-past-metadata-is-refused = {
        expr = force (
          derive t.str (
            tagged
            // {
              fields = _: {
                mergeDefs = null;
                check = null;
              };
            }
          )
        );
        expectedError = refusal "^gen-merge: `deriveType' over `string' as `tagged': `fields' sets `check', `mergeDefs', which are not metadata; a type whose behaviour or relation differs is a new type \\(`mkOptionType'\\), not a derivation$";
      };
      # The check a derivation keeps is its base's, so a delta still cannot restate it: a check-rewritten
      # base crosses the cut with its pair, and `fields` setting `check` is refused as over any base.
      test-a-delta-setting-check-over-a-check-rewritten-base-is-refused = {
        expr = force (
          derive (t.submodule { } // { check = _: true; }) (
            tagged
            // {
              fields = _: {
                check = null;
              };
            }
          )
        );
        expectedError = refusal "^gen-merge: `deriveType' over `submodule' as `tagged': `fields' sets `check', which is not metadata; a type whose behaviour or relation differs is a new type \\(`mkOptionType'\\), not a derivation$";
      };
      test-a-derivation-without-an-id-is-refused = {
        expr = force (gm.deriveType { } null t.str);
        expectedError = refusal "^gen-merge: `deriveType' over `string' states no string `id'; a derivation's merge identity is the string it names$";
      };
      test-a-key-holding-a-type-is-refused = {
        expr = force (derive t.str (tagged // { key.inner = [ t.int ]; }));
        expectedError = refusal "^gen-merge: `deriveType' over `string' as `tagged': its `key' holds an option type, which Nix `==' cannot compare totally; key a derivation by plain data$";
      };
      # A caller-passed sealed `mint` keeps its meaning.
      test-a-sealed-derivation-answers-no-identity = {
        expr = force (
          genTypes.idOf (
            derive t.str (
              tagged
              // {
                mint.unmintable = {
                  ctor = "tagged";
                  reason = "sealed by its caller";
                };
              }
            )
          )
        );
        expectedError = refusal "^gen-types: idOf: type 'tagged' has no identity to demand: sealed by its caller";
      };
      # With no `mint` a derivation is minted per component, so a base carrying a sealed component
      # hands it up, and demanding the identity is gen-types' named refusal.
      test-a-derivation-over-a-sealed-base-answers-no-identity = {
        expr = force (genTypes.idOf (derive (t.typedef { } "even" (v: builtins.isInt v)) tagged));
        expectedError = refusal "^gen-types: idOf: type 'tagged' has sealed component\\(s\\) 'members\\.0'";
      };
      # A composite over a FOREIGN element (a nixpkgs type, which carries no mint) holds that element
      # sealed, so demanding its identity is gen-types' named refusal (ADR-0034), while a deep force
      # of the record itself is total.
      test-a-composite-over-a-foreign-element-demanded-names-its-sealed-element = {
        expr = genTypes.idOf (t.listOf nixpkgsLib.types.str);
        expectedError = refusal "^gen-types: idOf: type 'listOf' has sealed component\\(s\\) 'members\\.0'";
      };
      test-a-derivation-declared-beside-its-base-names-the-pair = {
        expr = declared (derive t.str tagged) t.str;
        expectedError = refusal "^gen-merge: option `o' is declared with types that do not merge \\(the derivation `tagged' of `string' and `string'\\); declared in <unknown-file>, <unknown-file>$";
      };
      test-two-derivations-whose-keys-differ-name-the-keys = {
        expr = declared (derive t.str (tagged // { key = 1; })) (derive t.str (tagged // { key = 2; }));
        expectedError = refusal "^gen-merge: option `o' is declared with types that do not merge \\(the derivation `tagged' of `string' and the derivation `tagged' of `string', whose keys differ\\); declared in <unknown-file>, <unknown-file>$";
      };
      # A base carrying a parameter under its author's own relation (a foreign container or module
      # set) states no `recarry` and has no join that keeps every check, so `deriveType` refuses it by name,
      # naming the door that serves it: a container and a module set.
      test-a-foreign-container-base-is-refused-naming-define-type = {
        expr = force (derive (nixpkgsLib.types.listOf t.str) tagged).name;
        expectedError = refusal "^gen-merge: `deriveType' over `listOf' as `tagged': the base carries a parameter under its author's own relation \\(a foreign container or module set\\) and states no `recarry'; a derivation answers its base's join and rebuild derived again, and this library has no join of two such bases that keeps every check a declaration states\\. `defineType' serves the base as itself$";
      };
      test-a-foreign-module-set-base-is-refused-naming-define-type = {
        expr = force (derive (nixpkgsLib.types.submodule { }) tagged).name;
        expectedError = refusal "^gen-merge: `deriveType' over `submodule' as `tagged': the base carries a parameter under its author's own relation \\(a foreign container or module set\\) and states no `recarry'; a derivation answers its base's join and rebuild derived again, and this library has no join of two such bases that keeps every check a declaration states\\. `defineType' serves the base as itself$";
      };
      # LIVE CONTROL, same run: the door the refusal names serves the same foreign base.
      test-control-define-type-serves-the-refused-foreign-base = {
        expr =
          (gm.evalModuleTree { } [
            { options.o = gm.mkOption { type = t.defineType (nixpkgsLib.types.listOf t.str); }; }
            { o = [ "a" ]; }
          ]).config.o;
        expected = [ "a" ];
      };
      # LIVE CONTROL, same run: the same declaration of one derivation twice evaluates.
      test-control-one-derivation-declared-twice-evaluates = {
        expr =
          let
            d = derive t.str tagged;
          in
          (gm.evalModuleTree { } [
            { options.o = gm.mkOption { type = d; }; }
            { options.o = gm.mkOption { type = d; }; }
            { o = "a"; }
          ]).config.o;
        expected = "a";
      };
    };
  # The stratum-1 door reads the value path's declarations, so it refuses what that
  # path refuses: a gen-typed declaration whose presence reads `config` (ADR-0033's kept refusal), and a
  # throwing sibling the guard's spine walk forces, as nixpkgs' `.options` does. The served cells are
  # ./tests/declared-options-door.nix.
  flake.testsError.declared-options-door = {
    test-a-gen-declaration-whose-presence-reads-config-refuses = {
      expr =
        builtins.attrNames
          (gm.declaredOptions { } [
            {
              options.b = gm.mkOption {
                type = t.bool;
                default = true;
              };
            }
            (
              { config, ... }:
              {
                options.c =
                  if config.b then
                    {
                      d = gm.mkOption {
                        type = t.int;
                        default = 1;
                      };
                    }
                  else
                    { };
              }
            )
          ]).c;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a module read `config' while its own declarations were being folded, and the declaration stratum does not consume the value stratum's output";
      };
    };
    test-a-throwing-sibling-declaration-refuses-the-door = {
      expr =
        (gm.declaredOptions { } [
          {
            options.a = gm.mkOption {
              type = t.int;
              default = 0;
            };
            options.b = throw "LAZY";
          }
        ]).a.loc;
      expectedError = {
        type = "ThrownError";
        msg = "^LAZY$";
      };
    };
  };
  # THE IMPORT DOOR CARRIES ONLY A gen-merge COMPLETION (`interface.carriedCopy`). Each copy below states
  # `verify` and is declared beside its twin, so the door's choice reaches the merge: carried, a record that is
  # not a gen-merge completion publishes gen-types' two-argument `check` and the declaration aborts uncatchably
  # (`expected a Boolean`), or a relation-less record is served as the twin's equal; imported, it is unminted
  # and the merge refuses it by name. Live control: `carried-copy-door`'s gen-merge verify copy serves.
  flake.testsError.carried-copy-door =
    let
      rejA = v: if v == "a" then "no" else null;
      twin = t.enum "e" [
        "a"
        "b"
      ];
      raw = genTypes.enum "e" [
        "a"
        "b"
      ];
      beside =
        ty:
        let
          p =
            (gm.evalModuleTree { } [
              { options.p = gm.mkOption { type = gm.mkOptionType (ty // { verify = rejA; }); }; }
              { options.p = gm.mkOption { type = twin; }; }
              { p = "b"; }
            ]).config.p;
        in
        builtins.deepSeq p p;
      refusal =
        why:
        "^gen-merge: option `p' is declared with types that do not merge \\(`e' and `e', ${why}\\); declared in <unknown-file>, <unknown-file>$";
      uncomparable = refusal "two separately constructed `mkOptionType' types of one name whose checks are caller-supplied functions and cannot be compared";
      unreconciled = refusal "which mint to different constructions and carry no readable component values to reconcile";
    in
    {
      # a raw gen-types record: RED (the abort) where carried
      test-a-raw-gen-types-verify-copy-is-refused-by-name = {
        expr = beside raw;
        expectedError = {
          type = "ThrownError";
          msg = uncomparable;
        };
      };
      # a raw record that ties its own stamp and borrows gen-merge's relation: RED (the abort) where the
      # admission takes `typeMergeRel` for a gen-merge completion without asking its check witness
      test-a-forged-stamp-borrowing-a-relation-is-refused-by-name = {
        expr = beside (
          let
            s = raw // {
              inherit (twin) typeMergeRel;
              __typeSelf = _: s;
            };
          in
          s
        );
        expectedError = {
          type = "ThrownError";
          msg = unreconciled;
        };
      };
      # a gen-merge record stating no relation, its stamp tied to itself: RED (served) where the admission
      # does not ask `typeMergeRel`
      test-a-relation-less-copy-is-refused-by-name = {
        expr = beside (
          let
            s = builtins.removeAttrs twin [ "typeMergeRel" ] // {
              __typeSelf = _: s;
            };
          in
          s
        );
        expectedError = {
          type = "ThrownError";
          msg = unreconciled;
        };
      };
      # a verify copy of a record that does not evaluate its own roles, forging `nestedTypes` too: its
      # own-evaluation fields are compared there, so it is imported and its join with its completion is
      # refused as the same forgery without `verify` is; RED (served) where the admission tolerates them on
      # every record
      test-a-verify-copy-forging-nested-types-is-refused-by-name =
        let
          base = t.attrsOf t.int;
          p =
            (gm.evalModuleTree { } [
              {
                options.p = gm.mkOption {
                  type = gm.mkOptionType (
                    base
                    // {
                      verify = _: null;
                      nestedTypes.elemType = t.str;
                    }
                  );
                };
              }
              { options.p = gm.mkOption { type = base; }; }
              { p.a = 1; }
            ]).config.p;
        in
        {
          expr = builtins.deepSeq p p;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `p' is declared with types that do not merge \\(`attrsOf' over `int' and a partner over `int' whose own relation does not join this one's parameters\\); declared in <unknown-file>, <unknown-file>$";
          };
        };
    };
  # A gen-merge completion crossing `mkOptionType` as itself (ci/tests/gen-container-door.nix). A copy whose
  # `check` rejects `a = 1` keeps it through the door, so the planted value is refused by name, where nixpkgs drops
  # the check and serves it. An element that only offers a gen nesting type through its functor payload is refused
  # with the walk's own text where the option is bound, `null` included. RED (each): the door's construction
  # refusal, not these texts.
  flake.testsError.gen-container-door =
    let
      sub = t.submodule { options.a = gm.mkOption { type = t.int; }; };
      p = v: v == null || (v.a or 0) != 1;
      read =
        ty: defs:
        let
          x =
            (gm.evalModuleTree { } (
              [
                {
                  options.x = gm.mkOption {
                    type = gm.mkOptionType ty;
                    default = null;
                  };
                }
              ]
              ++ defs
            )).config.x;
        in
        builtins.deepSeq x x;
      notOfType = "gen-merge: a definition for option `x' is not of type `null or \\(submodule\\)'.*";
      offersOnly = {
        name = "fwd";
        check = builtins.isAttrs;
        merge = loc: defs: sub.merge loc defs;
        functor = {
          name = "fwd";
          payload.elemType = sub;
          binOp = _: _: null;
          type = _: null;
          wrapped = null;
        };
        inherit (sub) getSubOptions getSubModules;
        substSubModules = _: sub;
      };
    in
    {
      test-a-check-copy-keeps-its-check-through-the-door = {
        expr = read (
          let
            b = t.nullOr sub;
          in
          b // { check = v: b.check v && p v; }
        ) [ { x.a = 1; } ];
        expectedError = {
          type = "ThrownError";
          msg = notOfType;
        };
      };
      test-an-add-check-keeps-its-check-through-the-door = {
        expr = read (nixpkgsLib.types.addCheck (t.nullOr sub) p) [ { x.a = 1; } ];
        expectedError = {
          type = "ThrownError";
          msg = notOfType;
        };
      };
      test-an-element-offering-a-nesting-type-is-refused-where-the-option-is-bound = {
        expr = read (t.nullOr offersOnly) [ ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `x': the option type `fwd' offers a type declaring a gen nesting type to merge on \\(its functor payload's `elemType'\\) but states no element it carries.*$";
        };
      };
    };
  # A nixpkgs leaf through either `mkOptionType` door beside gen's own leaf (ci/tests/leaf-door.nix) keeps the door
  # partner's own check: a value it rejects is refused by name, where nixpkgs drops the check and serves it. RED
  # (each): the leaf relation's refusal of the pair, "`string' and `str'" and its kin, not these texts.
  flake.testsError.leaf-door =
    let
      np = nixpkgsLib.types;
      read =
        ts: v:
        let
          x =
            (gm.evalModuleTree { } (map (ty: { options.x = gm.mkOption { type = ty; }; }) ts ++ [ { x = v; } ]))
            .config.x;
        in
        builtins.deepSeq x x;
      notOfType = ty: "^gen-merge: a definition for option `x' is not of type `${ty}'";
      checkedStr = np.addCheck np.str (s: s != "bad");
      checkedEnum = np.addCheck (np.enum [
        "a"
        "b"
      ]) (v: v != "b");
      checkedNumber = np.addCheck np.number (x: x > 0);
    in
    {
      test-a-checked-str-through-the-door-keeps-its-check = {
        expr = read [ (gm.mkOptionType checkedStr) t.str ] "bad";
        expectedError = {
          type = "ThrownError";
          msg = notOfType "string";
        };
      };
      test-a-checked-str-through-the-door-declared-second-keeps-its-check = {
        expr = read [ t.str (gm.mkOptionType checkedStr) ] "bad";
        expectedError = {
          type = "ThrownError";
          msg = notOfType "string";
        };
      };
      test-a-checked-str-through-the-types-door-keeps-its-check-in-either-order = {
        expr = read [ (gm.types.mkOptionType checkedStr) t.str ] "bad";
        expectedError = {
          type = "ThrownError";
          msg = notOfType "string";
        };
      };
      test-a-checked-enum-through-the-door-keeps-its-check = {
        expr = read [
          (gm.mkOptionType checkedEnum)
          (t.enum "e" [
            "a"
            "b"
          ])
        ] "b";
        expectedError = {
          type = "ThrownError";
          msg = notOfType "one of \"a\", \"b\"";
        };
      };
      test-a-checked-number-through-the-door-keeps-its-check = {
        expr = read [ (gm.mkOptionType checkedNumber) t.number ] (-1);
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `x' is not of type `signed integer or floating point number'\\. TypeError: a definition is rejected by the check of another declaration of this option.*$";
        };
      };
    };
  # Three and four declarations through the door (ci/tests/leaf-door.nix): a checked partner's check is kept at every
  # step of the fold, a held step included, so the value it rejects is refused by name, where nixpkgs drops the check
  # and serves it. RED (each): the held step's join answered past the meet and served the value; `int' `[C, G, N]'
  # and the four-declaration cells were served on main before the leaf guards. An answer stating `holds` where
  # neither operand does (an author's `typeMerge` forging it, or answering a held record gen met) is met too:
  # RED where the step took such an answer as already met.
  flake.testsError.leaf-door-held-step =
    let
      np = nixpkgsLib.types;
      read =
        ts: v:
        let
          x =
            (gm.evalModuleTree { } (map (ty: { options.x = gm.mkOption { type = ty; }; }) ts ++ [ { x = v; } ]))
            .config.x;
        in
        builtins.deepSeq x x;
      notOfType = ty: "^gen-merge: a definition for option `x' is not of type `${ty}'";
      door = gm.mkOptionType;
      str = {
        C = door (np.addCheck np.str (s: s != "bad"));
        D = door (np.addCheck np.str (s: s != "worse"));
        N = door np.str;
        G = t.str;
      };
      abc = [
        "a"
        "b"
        "c"
      ];
      enum = {
        C = door (np.addCheck (np.enum abc) (v: v != "b"));
        N = door (np.enum abc);
        G = t.enum "e" abc;
      };
      int = {
        C = door (np.addCheck np.int (x: x > 0));
        N = door np.int;
        G = t.int;
      };
      declared =
        ts:
        (gm.evalModuleTree { } (map (ty: { options.x = gm.mkOption { type = ty; }; }) ts)).options.x.type;
      checkedStr = np.addCheck np.str (s: s != "bad");
      forged = np.str // {
        typeMerge = _: np.str // { holds = true; };
      };
      laundered = np.str // {
        typeMerge =
          _:
          declared [
            str.D
            str.N
          ];
      };
    in
    {
      test-a-checked-str-kept-past-a-held-step-before-gen-str = {
        expr = read [ str.C str.N str.G ] "bad";
        expectedError = {
          type = "ThrownError";
          msg = notOfType "string";
        };
      };
      test-a-checked-str-kept-past-a-held-step-after-gen-str = {
        expr = read [ str.C str.G str.N ] "bad";
        expectedError = {
          type = "ThrownError";
          msg = notOfType "string";
        };
      };
      test-a-checked-str-kept-among-door-returns-alone = {
        expr = read [ str.C str.D str.N ] "bad";
        expectedError = {
          type = "ThrownError";
          msg = notOfType "string";
        };
      };
      test-a-checked-str-kept-in-four-declarations-gen-first = {
        expr = read [ str.G str.C str.D str.N ] "bad";
        expectedError = {
          type = "ThrownError";
          msg = notOfType "string";
        };
      };
      test-a-second-checked-str-kept-in-four-declarations = {
        expr = read [ str.D str.G str.C str.N ] "worse";
        expectedError = {
          type = "ThrownError";
          msg = notOfType "string";
        };
      };
      test-a-checked-enum-kept-past-a-held-step = {
        expr = read [ enum.C enum.N enum.G ] "b";
        expectedError = {
          type = "ThrownError";
          msg = notOfType "one of \"a\", \"b\", \"c\"";
        };
      };
      test-a-checked-int-kept-past-a-held-step-after-gen-int = {
        expr = read [ int.C int.G int.N ] (-1);
        expectedError = {
          type = "ThrownError";
          msg = notOfType "signed integer";
        };
      };
      test-a-checked-int-kept-past-a-held-step-before-gen-int = {
        expr = read [ int.C int.N int.G ] (-1);
        expectedError = {
          type = "ThrownError";
          msg = notOfType "signed integer";
        };
      };
      test-a-checked-str-kept-past-a-forged-held-answer = {
        expr = read [ checkedStr forged ] "bad";
        expectedError = {
          type = "ThrownError";
          msg = notOfType "string";
        };
      };
      test-a-checked-str-kept-past-a-laundered-held-answer = {
        expr = read [ checkedStr laundered ] "bad";
        expectedError = {
          type = "ThrownError";
          msg = notOfType "string";
        };
      };
    };
  # A DOOR RETURN BESIDE ITS BARE TYPE (ci/tests/door-partner.nix): the door's record states its relation beside
  # gen's role and is joined in that relation, so THE MEET holds the element's check. A value the door element's
  # check rejects is refused by the meet, by name, where nixpkgs' engine drops the check and serves; an element
  # clash names the element pair; a laziness clash keeps its own reason; a door return whose own join is an ad-hoc
  # override, at its top or nested, names the override. RED (each `msg`): "a partner that states no element type of
  # its own", where the pair guards read `? carries` alone; the override pins also with "whose own relation does not
  # join this one's parameters", where the refusal does not name the door return's own answer.
  flake.testsError.door-partner =
    let
      np = nixpkgsLib.types;
      door = gm.mkOptionType;
      sub = np.submodule { options.a = nixpkgsLib.mkOption { type = np.int; }; };
      p = v: !(builtins.isAttrs v) || (v.a or 0) != 1;
      # an ad-hoc override whose functor rebuilds it: at the top (`attrsWith` with a parameter no embedding row has),
      # and one element down
      rawExtra = np.mkOptionType {
        name = "attrsOf";
        check = builtins.isAttrs;
        merge = (np.attrsOf np.int).merge;
        functor = {
          name = "attrsWith";
          wrapped = null;
          payload = {
            elemType = np.int;
            lazy = false;
            placeholder = "name";
            extra = 1;
          };
          type = _: rawExtra;
          binOp =
            a: b:
            let
              m = a.elemType.typeMerge b.elemType.functor;
            in
            if m == null then null else a // { elemType = m; };
        };
        nestedTypes.elemType = np.int;
      };
      shortList = np.mkOptionType {
        name = "listOf";
        check = v: builtins.isList v && builtins.length v < 2;
        inherit (np.listOf np.int) merge;
        functor = {
          name = "listOf";
          wrapped = null;
          payload.elemType = np.int;
          type = _: shortList;
          binOp =
            a: b:
            let
              m = a.elemType.typeMerge b.elemType.functor;
            in
            if m == null then null else { elemType = m; };
        };
        nestedTypes.elemType = np.int;
      };
      # a partner stating no override of its own whose functor answers every join with `attrsOf X`: the override sits
      # in the join only, in an `attrTag` tag, or past the walk's fuel (`importedTypeWalkFuel`, 32)
      joinsAs =
        X:
        np.mkOptionType {
          inherit (np.attrsOf np.int) name merge check;
          functor = (np.attrsOf np.int).functor // {
            type = _: np.attrsOf X;
          };
          nestedTypes.elemType = np.int;
        };
      nestList = n: e: if n == 0 then e else np.listOf (nestList (n - 1) e);
      overrides =
        of:
        "${of} whose own relation joins this pair with an ad-hoc `type // \\{ check = \\.\\.\\.; }' override, which the v2 merge protocol refuses";
      x =
        ts: v:
        let
          r =
            (gm.evalModuleTree { } (map (ty: { options.x = gm.mkOption { type = ty; }; }) ts ++ [ { x = v; } ]))
            .config.x;
        in
        builtins.deepSeq r r;
      notOf = at: {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `${at}' is not of type `submodule'[.] Definition values:\n- In `<unknown-file>':[^`]*$";
      };
      undeclared = why: {
        type = "ThrownError";
        msg = "^gen-merge: option `x' is declared with types that do not merge \\(${why}\\); declared in <unknown-file>, <unknown-file>$";
      };
    in
    {
      test-r5-bad-bare-first = {
        expr = x [ (t.attrsOf sub) (door (t.attrsOf (np.addCheck sub p))) ] { k.a = 1; };
        expectedError = notOf "x.k";
      };
      test-r5-bad-door-first = {
        expr = x [ (door (t.attrsOf (np.addCheck sub p))) (t.attrsOf sub) ] { k.a = 1; };
        expectedError = notOf "x.k";
      };
      test-lazy-attrs-of-bad-through-the-vocabulary-door = {
        expr = x [ (t.lazyAttrsOf sub) (t.mkOptionType (t.lazyAttrsOf (np.addCheck sub p))) ] { k.a = 1; };
        expectedError = notOf "x.k";
      };
      test-a-nested-door-return-bad = {
        expr = x [ (t.attrsOf (t.attrsOf sub)) (t.attrsOf (door (t.attrsOf (np.addCheck sub p)))) ] {
          j.k.a = 1;
        };
        expectedError = notOf "x.j.k";
      };
      test-an-element-clash-names-the-element-pair = {
        expr = x [ (t.attrsOf np.int) (door (t.attrsOf np.str)) ] { k = 2; };
        expectedError = undeclared "`attrsOf' over `int' and `attrsOf' over `str', whose element types do not merge";
      };
      test-a-laziness-clash-keeps-its-reason = {
        expr = x [ (door (t.attrsOf np.int)) (t.lazyAttrsOf np.int) ] { k = 2; };
        expectedError = undeclared "`attrsOf' and `lazyAttrsOf', which the first type's own `functor' does not reconcile";
      };
      test-a-door-return-whose-own-join-is-an-override-names-it = {
        expr = x [ (door rawExtra) (t.attrsOf np.int) ] { k = 2; };
        expectedError = undeclared (overrides "`attrsOf' over `int' and a partner over `int'");
      };
      test-a-door-return-whose-own-join-states-an-override-in-an-attrtag-tag-names-it = {
        expr = x [
          (t.attrsOf np.int)
          (door (joinsAs (np.attrTag { a = nixpkgsLib.mkOption { type = shortList; }; })))
        ] { };
        expectedError = undeclared (overrides "`attrsOf' over `int' and a partner over `int'");
      };
      test-a-door-return-whose-own-join-wraps-past-the-walk-fuel-is-refused-as-stating-an-override = {
        expr = x [ (t.attrsOf np.int) (door (joinsAs (nestList 32 shortList))) ] { };
        expectedError = undeclared (overrides "`attrsOf' over `int' and a partner over `int'");
      };
      test-a-door-return-whose-own-join-nests-an-override-names-it = {
        expr = x [ (t.mkOptionType (np.attrsOf shortList)) (t.attrsOf (t.listOf np.int)) ] { k = [ 2 ]; };
        expectedError = undeclared (overrides "`attrsOf' over `listOf' and a partner over `listOf'");
      };
    };
  # A door's return for an unmarked `// { check; verify }` copy of a v2 nixpkgs container states the coherence
  # that copy declared (`rebuildClosed.root`), so its refusal is the raw copy's, by name: in
  # nixpkgs' `lib.evalModules` nixpkgs' own coherence guard, at the root and inside a union; in gen's engine at
  # the root, `adHocFold`'s. Both doors, the admitted definition. Red, every cell, with the door's check stating
  # `isV2MergeCoherent = true` whatever its copy declared: each is then served. `defineType` over the same copies
  # returns the stock record closed under its rebuilds, its own check stating the coherence a module-set copy declared
  # (`rebuildClosed.top`). Red, its union cell, with that door routed to `rebuildClosed` alone: it is then
  # served.
  flake.testsError.door-container-verify-copy =
    let
      gs = t.submodule {
        key = "door-container-verify-copy-error-gs";
        options.a = gm.mkOption {
          type = t.int;
          default = 0;
        };
      };
      ns = nixpkgsLib.types.submodule {
        key = "door-container-verify-copy-error-ns";
        options.a = nixpkgsLib.mkOption {
          type = nixpkgsLib.types.int;
          default = 0;
        };
      };
      checkVerify =
        ty:
        ty
        // {
          check = v: ty.check v && !(builtins.isAttrs v && (v.a or null) == 2);
          verify = _: null;
        };
      inUnion = ty: nixpkgsLib.types.either ty nixpkgsLib.types.int;
      npRead =
        ty: v:
        force
          (nixpkgsLib.evalModules {
            modules = [
              { options.x = nixpkgsLib.mkOption { type = ty; }; }
              { x = v; }
            ];
          }).config.x;
      genRead =
        ty: v:
        force
          (gm.evalModuleTree { } [
            { options.x = gm.mkOption { type = ty; }; }
            { x = v; }
          ]).config.x;
      guard =
        d:
        "^The option `x' has a type `${d}' that uses\nan ad-hoc `type // \\{ check = \\.\\.\\.; \\}' override, which is incompatible with\nthe v2 merge mechanism\\.\n";
      cells = door: {
        "test-${door.name}-attrsOf-of-a-nixpkgs-submodule-in-a-union-meets-nixpkgs-guard" = {
          expr = npRead (inUnion (door.f (checkVerify (nixpkgsLib.types.attrsOf ns)))) { k.a = 1; };
          expectedError = {
            type = "ThrownError";
            msg = guard "attribute set of \\(submodule\\)";
          };
        };
        "test-${door.name}-either-of-a-gen-submodule-at-the-root-meets-nixpkgs-guard" = {
          expr = npRead (door.f (checkVerify (nixpkgsLib.types.either gs nixpkgsLib.types.str))) { a = 1; };
          expectedError = {
            type = "ThrownError";
            msg = guard "\\(submodule\\) or string";
          };
        };
        "test-${door.name}-either-of-a-gen-submodule-at-the-root-is-refused-by-name-in-gen" = {
          expr = genRead (door.f (checkVerify (nixpkgsLib.types.either gs nixpkgsLib.types.str))) { a = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `x' has a type `\\(submodule\\) or string' that uses an ad-hoc `type // \\{ check = \\.\\.\\.; \\}' override, which the v2 merge protocol refuses; state the check with `addCheck' instead$";
          };
        };
      };
    in
    cells {
      name = "mkOptionType";
      f = gm.mkOptionType;
    }
    // cells {
      name = "types-mkOptionType";
      f = t.mkOptionType;
    }
    // cells {
      name = "defineType";
      f = t.defineType;
    };
  # A stock container of a gen submodule, copied `// { check; verify }`, is stock-owned: `deriveType` over it states the
  # incoherence the copy declared, and a door over a stock union holding that derivation is homed as the union raw.
  # In nixpkgs' `lib.evalModules` each route meets nixpkgs' own coherence guard, by the phrase it meets raw, with the
  # admitted definition (`tests/stock-owned-door-coherence.nix` reads the same rows by value). Red, every cell but the
  # two raw copies (controls), with the stock-owned door stating gen's constant coherence: each is then served.
  flake.testsError.stock-owned-door-coherence =
    let
      np = nixpkgsLib.types;
      gs = t.submodule {
        key = "stock-owned-door-coherence-error-gs";
        options.a = gm.mkOption {
          type = t.int;
          default = 0;
        };
      };
      copy =
        ty:
        ty
        // {
          check = v: ty.check v && !(builtins.isAttrs v && (v.a or null) == 3);
          verify = _: null;
        };
      derive = ty: gm.deriveType { } "stock-owned-door-coherence-error" ty;
      npRead =
        ty: v:
        force
          (nixpkgsLib.evalModules {
            modules = [
              { options.x = nixpkgsLib.mkOption { type = ty; }; }
              { x = v; }
            ];
          }).config.x;
      guard =
        d:
        "^The option `x' has a type `${d}' that uses\nan ad-hoc `type // \\{ check = \\.\\.\\.; \\}' override, which is incompatible with\nthe v2 merge mechanism\\.\n";
      refused = d: {
        type = "ThrownError";
        msg = guard d;
      };
      routes = {
        raw = ty: ty;
        mkOptionType = gm.mkOptionType;
        defineType = t.defineType;
      };
      ten = np.attrsOf gs;
    in
    {
      test-derive-of-a-stock-union-at-the-root-meets-nixpkgs-guard = {
        expr = npRead (derive (copy (np.either gs np.str))) { a = 1; };
        expectedError = refused "\\(submodule\\) or string";
      };
      test-a-stock-union-at-the-root-meets-nixpkgs-guard-raw = {
        expr = npRead (copy (np.either gs np.str)) { a = 1; };
        expectedError = refused "\\(submodule\\) or string";
      };
      test-derive-of-a-stock-attrsOf-in-a-union-meets-nixpkgs-guard = {
        expr = npRead (np.either (derive (copy ten)) np.str) { n.a = 1; };
        expectedError = refused "attribute set of \\(submodule\\)";
      };
      test-a-stock-attrsOf-in-a-union-meets-nixpkgs-guard-raw = {
        expr = npRead (np.either (copy ten) np.str) { n.a = 1; };
        expectedError = refused "attribute set of \\(submodule\\)";
      };
    }
    // nixpkgsLib.mapAttrs' (
      n: f:
      nixpkgsLib.nameValuePair "test-${n}-of-a-stock-union-of-a-stock-derivation-meets-nixpkgs-guard" {
        expr = npRead (f (np.either (derive (copy ten)) np.int)) { n.a = 1; };
        expectedError = refused "attribute set of \\(submodule\\)";
      }
    ) routes;
}
