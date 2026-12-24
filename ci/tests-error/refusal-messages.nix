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
    moduleArgsDupMsg
    moduleArgsReader
    readerC0
    readerDecl
    realize
    skeleton
    surplusKeyMsg
    t
    viaLint
    withControl
    ;
  stray = {
    rack.stray = 1;
  };
  # Declaring `thing` as a `str` leaf in one module and as an option-group in another: a `str`
  # admits no nested option (only a leaf typed `submodule` does, nixpkgs' `optionTreeToOption`), so
  # the decl merge refuses rather than `//` the two together.
  collision = {
    modules = [
      {
        options.thing = gm.mkOption {
          type = t.str;
          default = "x";
        };
      }
      {
        options.thing.sub = gm.mkOption {
          type = t.str;
          default = "y";
        };
      }
    ];
  };
  untyped = {
    options.p = gm.mkOption { default = [ ]; };
  };
  typedList = {
    options.p = gm.mkOption { type = t.listOf t.int; };
  };
  blockedNested = leaves: {
    expr = realize { modules = leaves ++ [ { options.p.w = gm.mkOption { type = t.int; }; } ]; };
    expectedError = {
      type = "ThrownError";
      msg = "^gen-merge: option `p' is declared both as an option and as an option-group, and its type `listOf' admits no nested option$";
    };
  };
  # ── the SECOND call site's fixture: a DECLARED-ONLY misuse on the warm path ─────────────────
  # `footOf`'s `declPaths` reads a module's own raw `options`, not `allOptions`, so the fold's guard
  # never reaches it. `moduleDefFootprint` is DEFINITION-driven, so a key that is declared and never
  # defined is not visited by it either — which is why this fixture defines nothing for `misuse`.
  # Read through `.warmDecision.remerged` ONLY: never `.config`, never `.reused`, never `.options`,
  # each of which is already reached by the fold's guard and would make the cell pass for the wrong
  # reason.
  # A lax nested tree (`check = false`) and a definition of it that carries a key it does not declare.
  laxNest =
    (gm.evalModuleTree { check = false; } [ { options.a = gm.mkOption { type = t.str; }; } ]).type;
  laxNestDef = {
    _file = "C";
    config.nest = {
      a = "declared";
      z = "dropped";
    };
  };
  argAt = file: v: {
    _file = file;
    config._module.args.pkgs = v;
  };
  # `_module.<x>`: one declared option beside the module under test.
  moduleKey = file: m: [
    { options.x = gm.mkOption { default = "dflt"; }; }
    ({ _file = file; } // m)
  ];
  orphanMsg =
    p: file: rest:
    "^The option `${p}' does not exist\\. Definition values:\n- In `${file}'${nixpkgsLib.escapeRegex rest}$";
  specialArgsMsg =
    file:
    "^gen-merge: `_module\\.specialArgs' is set by the caller, never by a module: pass it as `evalModuleTree \\{ specialArgs = …; }'; defined in ${file}$";
  alreadyDeclaredMsg =
    k: files:
    "^gen-merge: the option `_module\\.${k}' in ${files} is already declared by the engine's own `_module' options$";
  nonAttrModuleMsg =
    file: "^gen-merge: `_module' must be an attribute set, and this one is int; defined in ${file}$";
in
{
  flake.testsError.refusal-messages = {
    # OF TWO THROWING EXPORT FIELDS, THE EARLIER ONE IN `exportFields` ORDER SURFACES: `closuresFirst`'s prefix forces
    # each present field in that order (`lib/interface.nix` `closuresOf`), never in attribute-name order, where
    # `functor` precedes `merge`. Which throw surfaces decides whether a comparison is a caught refusal or an
    # uncatchable abort (ADR-0025 item 1), so the prefix moves neither.
    test-the-prefix-forces-export-fields-in-protocol-order = {
      expr =
        let
          r = {
            check = _: true;
            merge = throw "MERGE-first";
            functor = throw "FUNCTOR-first";
          };
        in
        force (gm.closuresFirst [ r ] r);
      expectedError = {
        type = "ThrownError";
        msg = "^MERGE-first$";
      };
    };
    # and a second pair, `name` before `check`, so a chain reordered only in part reds one of the two
    test-the-prefix-forces-name-before-check = {
      expr =
        let
          r = {
            name = throw "NAME-first";
            check = throw "CHECK-first";
          };
        in
        force (gm.closuresFirst [ r ] r);
      expectedError = {
        type = "ThrownError";
        msg = "^NAME-first$";
      };
    };
    # The message NAMES THE FULL PATH of the key it could not place — `rack.stray`, not `rack`
    # and not a count. A refusal that only said "undeclared key" would leave the caller to
    # re-derive which one, over a tree the engine has already walked.
    test-undeclared-key-refusal-names-the-full-path = {
      expr = realize {
        modules = [
          skeleton
          stray
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^The option `rack\\.stray' does not exist\\. Definition values:\n- In `<unknown-file>': 1\n\nDid you mean `rack.slot'\\?$";
      };
    };
    # The refusal names the option and the type that admits no nested option: the option is
    # the piece of the module set the author has to go edit, and the type is why.
    test-leaf-group-collision-refusal-names-the-option = {
      expr = realize collision;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `thing' is declared both as an option and as an option-group, and its type `string' admits no nested option$";
      };
    };
    test-untyped-default-before-list-names-the-list = blockedNested [
      untyped
      typedList
    ];
    test-untyped-default-after-list-names-the-list = blockedNested [
      typedList
      untyped
    ];
    # LIVE CONTROL, same run: the same skeleton and the same stray key, plus a `freeformType`
    # to absorb it, evaluates — and the declared sibling survives alongside the absorbed key.
    # Without it the two cells above are consistent with a surface that refuses everything. It
    # is an `expected` cell in an `expectedError` output on purpose: a control has to run in
    # the same invocation as the thing it controls, or it controls nothing.
    test-freeform-absorbs-the-same-key-control = {
      expr = cfg {
        modules = [
          skeleton
          stray
          { freeformType = t.lazyAttrsOf t.raw; }
        ];
      };
      expected = {
        rack = {
          slot = "s";
          stray = 1;
        };
      };
    };
    # A LEAF `freeformType` REFUSES CONFLICTING UNDECLARED DEFS BY NAME, CATCHABLY. The leaf folds
    # the plane as one value by the engine's leaf fold, so two files defining different keys are a
    # conflict, named with both files, as nixpkgs names it; the fold was once `null`, and applying it
    # aborted uncatchably with no name at all. The accepting arm is `../tests/undeclared.nix` cell 20.
    test-leaf-freeformtype-conflict-names-both-files = {
      expr = realize {
        modules = [
          { freeformType = t.raw; }
          {
            _file = "/demo/a.nix";
            q = "a";
          }
          {
            _file = "/demo/b.nix";
            r = "b";
          }
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `' has conflicting definitions:\n- In `/demo/b\\.nix': <a set>\n- In `/demo/a\\.nix': <a set>$";
      };
    };
    # TWO MODULES DEFINING ONE `_module.args` ENTRY REFUSE BY NAME, in either order, naming the
    # argument and both files, as nixpkgs' `lazyAttrsOf raw` does, last module first, the order the
    # `_module.args` record lists them in. The fold here was a last-wins
    # `recursiveUpdate`, so the pair read "b" and, reversed, "a", at rc 0. Identical values refuse
    # too (`raw` merges with `mergeOneOption`). The accepting arms are `./tests/merge.nix`
    # `moduleArgs` (one definition, two distinct names, `mkForce` deciding a pair).
    test-module-args-same-name-pair-names-the-arg-and-both-files = {
      expr = realize {
        modules = moduleArgsReader ++ [
          (argAt "/demo/a.nix" "a")
          (argAt "/demo/b.nix" "b")
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = moduleArgsDupMsg "/demo/b\\.nix, /demo/a\\.nix";
      };
    };
    test-module-args-same-name-pair-reversed-names-the-arg-and-both-files = {
      expr = realize {
        modules = moduleArgsReader ++ [
          (argAt "/demo/b.nix" "b")
          (argAt "/demo/a.nix" "a")
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = moduleArgsDupMsg "/demo/a\\.nix, /demo/b\\.nix";
      };
    };
    test-module-args-identical-pair-refuses-by-name = {
      expr = realize {
        modules = moduleArgsReader ++ [
          (argAt "/demo/a.nix" "a")
          (argAt "/demo/b.nix" "a")
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = moduleArgsDupMsg "/demo/b\\.nix, /demo/a\\.nix";
      };
    };
    # An `mkMerge` inside ONE module carrying both definitions names that file once, with the
    # count, rather than twice as if two modules defined it.
    test-module-args-same-name-pair-in-one-module-names-the-file-once = {
      expr = realize {
        modules = moduleArgsReader ++ [
          {
            _file = "/demo/m.nix";
            config = gm.mkMerge [
              { _module.args.pkgs = "a"; }
              { _module.args.pkgs = "b"; }
            ];
          }
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = moduleArgsDupMsg "/demo/m\\.nix \\(2 definitions\\)";
      };
    };
    # A PLAIN `moduleType` BESIDE THE ENGINE'S OWN REFUSES BY NAME, as a thrown error a caller can
    # catch: the engine's definition is the second one, filed as `<module system>`. nixpkgs refuses
    # the same pair in `mergeUniqueOption` and overflows the stack rendering its own `moduleType`
    # into the message. The accepting arms are `./tests/request-surface.nix` `mtForce`/`mtDefault`.
    test-module-args-plain-moduleType-refuses-by-name = {
      expr = realize {
        modules = [
          (
            { moduleType, ... }:
            {
              options.x = gm.mkOption { default = moduleType; };
            }
          )
          {
            _file = "/demo/mt.nix";
            config._module.args.moduleType = 5;
          }
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: module argument `moduleType' \\(`_module\\.args\\.moduleType'\\) is defined multiple times, and a module argument must be unique; defined in <module system>, /demo/mt\\.nix$";
      };
    };
    # A TOP-LEVEL `_module` BESIDE `config`/`options` IS REFUSED BY NAME, naming the module file,
    # as nixpkgs' `unifyModuleSyntax` refuses it: `_module` is not one of its `attrsToRemove`.
    # Two sites in one module are two definitions with no order between them; the trigger is the
    # top-level key, whatever either site holds. Control: the same definition at one site resolves
    # (`./tests/merge.nix` `moduleArgs`).
    test-module-args-both-sites-of-one-module-refuse-by-name = {
      expr = realize {
        modules = moduleArgsReader ++ [
          {
            _file = "/demo/both.nix";
            _module.args.pkgs = "a";
            config._module.args.pkgs = "b";
          }
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = surplusKeyMsg "/demo/both\\.nix" "_module";
      };
    };
    # A property at either site changes nothing: the config-site argument was dropped silently
    # when the top-level site was an `mkIf`.
    test-module-args-mkif-top-beside-config-refuses-by-name = {
      expr = realize {
        modules = [
          (
            { qq, ... }:
            {
              options.x = gm.mkOption { type = t.str; };
              config.x = qq;
            }
          )
          {
            _file = "/demo/both.nix";
            _module = gm.mkIf true { args.pkgs = "a"; };
            config._module.args.qq = "q";
          }
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = surplusKeyMsg "/demo/both\\.nix" "_module";
      };
    };
    test-module-args-top-beside-options-only-refuses-by-name = {
      expr = realize {
        modules = moduleArgsReader ++ [
          {
            _file = "/demo/top.nix";
            _module.args.pkgs = "a";
            options.y = gm.mkOption { default = 1; };
          }
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = surplusKeyMsg "/demo/top\\.nix" "_module";
      };
    };
    test-module-freeformtype-both-sites-of-one-module-refuse-by-name = {
      expr = realize {
        modules = [
          {
            _file = "/demo/both.nix";
            options.x = gm.mkOption { default = 1; };
            _module.freeformType = t.attrsOf t.int;
            config._module.freeformType = t.lazyAttrsOf t.raw;
            config.y = "s";
          }
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = surplusKeyMsg "/demo/both\\.nix" "_module";
      };
    };
    # A `_module.<x>` THE ENGINE DOES NOT OWN IS AN ORDINARY CONFIG PATH. nixpkgs
    # refuses it as an option that does not exist; it was dropped here with nothing said. Every
    # spelling meets the same orphan refusal: `config.`, the shorthand, a misspelt `args`, an
    # `mkIf false` (captured undischarged, as `.undeclared` states), one beside a read `args`, and
    # one inside a submodule value, refused at the tree that owns it.
    test-module-unknown-key-refused-by-name = {
      expr = realize { modules = moduleKey "/g/B.nix" { config._module.bogus = 1; }; };
      expectedError = {
        type = "ThrownError";
        msg =
          orphanMsg "_module\\.bogus" "/g/B.nix"
            ": 1\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
      };
    };
    test-module-unknown-key-shorthand-refused-by-name = {
      expr = realize { modules = moduleKey "/g/B.nix" { _module.bogus = 1; }; };
      expectedError = {
        type = "ThrownError";
        msg =
          orphanMsg "_module\\.bogus" "/g/B.nix"
            ": 1\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
      };
    };
    test-module-misspelt-args-refused-by-name = {
      expr = realize { modules = moduleKey "/g/A.nix" { config._module.arg.pkgs = 1; }; };
      expectedError = {
        type = "ThrownError";
        msg =
          orphanMsg "_module\\.arg" "/g/A.nix"
            ": <a set>\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
      };
    };
    test-module-unknown-key-under-mkif-false-refused-by-name = {
      expr = realize {
        modules = moduleKey "/g/B.nix" { config._module = gm.mkIf false { bogus = 1; }; };
      };
      expectedError = {
        type = "ThrownError";
        msg =
          orphanMsg "_module\\.bogus" "/g/B.nix"
            ": <a set>\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
      };
    };
    test-module-unknown-key-beside-args-refused-by-name = {
      expr = realize {
        modules = moduleKey "/g/A.nix" {
          config._module = {
            args.pkgs = "P";
            bogus = 1;
          };
        };
      };
      expectedError = {
        type = "ThrownError";
        msg =
          orphanMsg "_module\\.bogus" "/g/A.nix"
            ": 1\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
      };
    };
    test-module-unknown-key-in-a-submodule-refused-by-name = {
      expr = realize {
        modules = moduleKey "/g/N.nix" {
          options.n = gm.mkOption { type = t.submodule { options.a = gm.mkOption { default = 1; }; }; };
          config.n._module.bogus = 1;
        };
      };
      expectedError = {
        type = "ThrownError";
        msg =
          orphanMsg "n\\._module\\.bogus" "/g/N.nix"
            ": 1\n\nDid you mean `n._module.args', `n._module.check' or `n._module.specialArgs'?";
      };
    };
    # Under a `_module.freeformType` the key is absorbed (`./tests/module-key.nix`), so a pair
    # defining it twice refuses through the freeform type's own merge, naming both files. The text
    # is gen-merge's `lazyAttrsOf raw`; nixpkgs' says `is defined multiple times`.
    test-module-unknown-key-pair-under-a-freeformtype-names-both-files = {
      expr = realize {
        modules = [
          { options.x = gm.mkOption { default = "dflt"; }; }
          { config._module.freeformType = t.lazyAttrsOf t.raw; }
          {
            _file = "/g/B1.nix";
            config._module.bogus = 1;
          }
          {
            _file = "/g/B2.nix";
            config._module.bogus = 2;
          }
          (
            { config, ... }:
            {
              options.r = gm.mkOption { };
              config.r = config._module.bogus or "ABSENT";
            }
          )
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `_module' has conflicting definitions:\n- In `/g/B2\\.nix': <a set>\n- In `/g/B1\\.nix': <a set>$";
      };
    };
    # THE ENGINE'S OWN `_module` INPUT A MODULE MAY NOT SET, refused by presence naming the file.
    # `specialArgs` comes through `evalModuleTree`'s door, and nixpkgs is silent on a module's.
    test-module-special-args-refused-by-name = {
      expr = realize { modules = moduleKey "/g/S.nix" { config._module.specialArgs.z = 1; }; };
      expectedError = {
        type = "ThrownError";
        msg = specialArgsMsg "/g/S\\.nix";
      };
    };
    test-module-non-attrset-refused-by-name = {
      expr = realize { modules = moduleKey "/g/N.nix" { config._module = 5; }; };
      expectedError = {
        type = "ThrownError";
        msg = nonAttrModuleMsg "/g/N\\.nix";
      };
    };
    # A MODULE'S `_module.check` IS THE OPTION IT IS IN nixpkgs, honoured at this level only (H′;
    # the values are `./tests/module-key.nix`). Its refusals are nixpkgs': a conflicting pair is
    # refused by `bool`'s merge, the door's `check` is a `mkDefault` a module's `mkDefault` conflicts
    # with, and a module's `true` under a caller's `false` refuses an undeclared sibling. A check
    # computed from a lax nested tree's value leaves that tree's strictness on the door's, so its
    # finding is refused by its owner, never an infinite recursion.
    test-module-check-conflicting-pair-refused-by-the-bool-merge = {
      expr = realize {
        modules = moduleKey "/g/C.nix" { config._module.check = true; } ++ [
          {
            _file = "/g/E.nix";
            config._module.check = false;
          }
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `_module\\.check' has conflicting definitions:\n- In `/g/E\\.nix': false\n- In `/g/C\\.nix': true$";
      };
    };
    test-module-check-true-under-a-caller-false-refuses-an-undeclared-sibling = {
      expr = realize {
        check = false;
        modules = moduleKey "/g/C.nix" { config._module.check = true; } ++ [
          {
            _file = "/g/U.nix";
            y = 1;
          }
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = orphanMsg "y" "/g/U.nix" ": 1\n\nDid you mean `x'?";
      };
    };
    test-module-check-mkdefault-conflicts-with-the-callers-check = {
      expr = realize {
        check = false;
        modules = moduleKey "/g/C.nix" { config._module.check = gm.mkDefault true; };
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `_module\\.check' has conflicting definitions:\n- In `/g/C\\.nix': true\n- In `<gen-merge: evalModuleTree \\{ check }>': false$";
      };
    };
    test-module-check-from-a-lax-nested-value-refused-by-its-owner = {
      expr = realize {
        modules = [
          {
            options.x = gm.mkOption { default = "dflt"; };
            options.nest = gm.mkOption { type = laxNest; };
          }
          laxNestDef
          (
            { config, ... }:
            {
              _file = "/g/C.nix";
              config._module.check = config.nest.a == "declared";
            }
          )
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `nest\\.z' is not declared by the nested tree that owns it$";
      };
    };
    # `_module` DECLARED AS ONE OPTION would swallow every `_module.<x>` and see the engine's own
    # keys taken out of it. nixpkgs refuses the declaration (it would be a parent of its own
    # `_module` options); so does this engine, naming the declaring file.
    test-module-declared-as-a-single-option-refused-by-name = {
      expr = realize {
        modules = moduleKey "/g/L.nix" {
          options._module = gm.mkOption {
            type = t.attrsOf t.anything;
            default = { };
          };
          config._module.bogus = 1;
        };
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `_module' is declared as a single option, but the engine owns its sub-keys `args', `freeformType', `check' and `specialArgs': declare `options\\._module\\.<name>' instead; declared in /g/L\\.nix$";
      };
    };
    # A `submodule`-typed `_module` is not refused: nixpkgs merges its own `_module` options into the
    # submodule, and this engine gives the same reads (`./tests/module-key.nix`).
    #
    # AN ENGINE-OWNED `_module.<k>` RE-DECLARED, refused where nixpkgs' `mergeOptionDecls` refuses it
    # with the engine's own declaration taking part: a type that does not merge with the engine's
    # own, or a field the engine's own declaration states (`description`; `default` at `check` and
    # `freeformType`). Two modules' fields right-bias, as every redeclaration here does.
    test-module-owned-key-redeclared-with-another-type-refused-by-name = {
      expr = realize {
        modules = moduleKey "/g/O.nix" {
          options._module.args = gm.mkOption { type = t.attrsOf t.int; };
          config._module.args.pkgs = "P";
        };
      };
      expectedError = {
        type = "ThrownError";
        msg = alreadyDeclaredMsg "args" "`/g/O\\.nix'";
      };
    };
    test-module-owned-key-redeclared-with-a-description-refused-by-name = {
      expr = realize {
        modules = moduleKey "/g/O.nix" { options._module.check = gm.mkOption { description = "d"; }; };
      };
      expectedError = {
        type = "ThrownError";
        msg = alreadyDeclaredMsg "check" "`/g/O\\.nix'";
      };
    };
    # The same keys declared inside a `submodule`-typed `_module` leaf are judged alike, named by the
    # file that declared the leaf.
    test-module-owned-key-inside-a-submodule-leaf-refused-by-name = {
      expr = realize {
        modules = moduleKey "/g/O.nix" {
          options._module = gm.mkOption {
            type = t.submodule {
              options.foo = gm.mkOption { default = 1; };
              options.args = gm.mkOption { type = t.attrsOf t.int; };
            };
            default = { };
          };
          config._module.foo = 2;
        };
      };
      expectedError = {
        type = "ThrownError";
        msg = alreadyDeclaredMsg "args" "`/g/O\\.nix'";
      };
    };
    # An EXPLICIT `type = unspecified` is a stated type, and it does not merge with the engine's own.
    # gen's `types.submodule` states it on the record; a nixpkgs record states it for an untyped
    # declaration too, so a nixpkgs leaf is judged by nixpkgs, in its words, with the engine's own
    # declarations taking part.
    test-module-owned-key-typed-unspecified-inside-a-submodule-leaf-refused-by-name = {
      expr = realize {
        modules = moduleKey "/g/O.nix" {
          options._module = gm.mkOption {
            type = t.submodule {
              options.foo = gm.mkOption { default = 1; };
              options.args = gm.mkOption { type = nixpkgsLib.types.unspecified; };
            };
            default = { };
          };
          config._module.foo = 2;
        };
      };
      expectedError = {
        type = "ThrownError";
        msg = alreadyDeclaredMsg "args" "`/g/O\\.nix'";
      };
    };
    test-module-owned-key-typed-unspecified-inside-a-nixpkgs-submodule-leaf-refused-by-name = {
      expr = realize {
        modules = moduleKey "/g/O.nix" {
          options._module = gm.mkOption {
            type = nixpkgsLib.types.submodule {
              options.foo = nixpkgsLib.mkOption { default = 1; };
              options.args = nixpkgsLib.mkOption { type = nixpkgsLib.types.unspecified; };
            };
            default = { };
          };
          config._module.foo = 2;
        };
      };
      expectedError = {
        type = "ThrownError";
        # The leaf module's file is not asserted: this engine's mount of a nixpkgs submodule states no
        # module location, so nixpkgs names it `<unknown-file>', as it does for any option there.
        msg = "^The option `_module\\.args' in `[^']*' is already declared in `<the engine's own _module options>'\\.$";
      };
    };
    # An owned key declared as a group would be the parent of options its own type cannot carry.
    test-module-owned-key-declared-as-a-group-refused-by-name = {
      expr = realize {
        modules = moduleKey "/g/O.nix" { options._module.args.foo = gm.mkOption { type = t.int; }; };
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `_module\\.args' is the engine's own, and its type does not support nested options, so it cannot be the parent of `_module\\.args\\.foo'; declared in /g/O\\.nix$";
      };
    };
    # An accepted re-declaration's `readOnly` refuses a second definition, as nixpkgs' does: its own
    # module defines `args`, and the re-declaration's own `default` counts as one.
    test-module-owned-key-read-only-refuses-a-definition = {
      expr = realize {
        modules = moduleKey "/g/O.nix" {
          options._module.args = gm.mkOption { readOnly = true; };
          config._module.args.pkgs = "P";
        };
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `_module\\.args' is read-only, but it is defined more than once \\(the engine defines it too\\); defined in /g/O\\.nix$";
      };
    };
    test-module-owned-key-read-only-refuses-its-own-default = {
      expr = realize {
        modules = moduleKey "/g/O.nix" {
          options._module.args = gm.mkOption {
            readOnly = true;
            default = { };
          };
        };
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `_module\\.args' is read-only, but it is defined more than once \\(the engine defines it too\\); defined in /g/O\\.nix$";
      };
    };
    # A readOnly option's declared default counts as a setting, as nixpkgs' `defs'` counts it, so one
    # definition beside it is refused by name.
    test-read-only-default-beside-one-definition-refused-by-name = {
      expr = realize {
        modules = [
          {
            options.o = gm.mkOption {
              type = t.int;
              readOnly = true;
              default = 1;
            };
          }
          { config.o = 2; }
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `o' is read-only, but it is defined 2 times \\(its declared default counts as one\\)$";
      };
    };
    # `check` is not read from a module, so a re-declaration that would act on it is refused by
    # name.
    test-module-check-redeclared-with-an-apply-refused-by-name = {
      expr = realize {
        modules = moduleKey "/g/O.nix" { options._module.check = gm.mkOption { apply = _: false; }; };
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: `_module\\.check' is read only from `evalModuleTree \\{ check = …; }', so a module's `apply' on it would not run; declared in /g/O\\.nix$";
      };
    };
    # A re-declared `specialArgs` type is honoured where a module reads `config._module.specialArgs`:
    # a type the caller's set does not satisfy refuses on that read, as nixpkgs'.
    test-module-special-args-redeclared-with-a-type-refuses-a-read-it-does-not-admit = {
      expr = realize {
        specialArgs.s = "S";
        modules =
          moduleKey "/g/O.nix" { options._module.specialArgs = gm.mkOption { type = t.attrsOf t.int; }; }
          ++ [
            (
              { config, ... }:
              {
                options.r = gm.mkOption { };
                config.r = config._module.specialArgs.s;
              }
            )
          ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `_module\\.specialArgs\\.s' is not of the expected type: expected type 'int' but value \"S\" is of type 'string'$";
      };
    };
    # The lint refuses what the engine refuses before merging. An unknown `_module.<x>` is no lint
    # finding (`./tests/module-key.nix`): both engines refuse or absorb it alike.
    test-module-special-args-refused-by-lint = {
      expr = withControl (viaLint readerC0) [ ] (viaLint {
        config._module.specialArgs.z = 1;
      });
      expectedError = {
        type = "ThrownError";
        msg = specialArgsMsg "/real/L\\.nix";
      };
    };
    test-module-non-attrset-refused-by-lint = {
      expr = withControl (viaLint readerC0) [ ] (viaLint {
        config._module = 5;
      });
      expectedError = {
        type = "ThrownError";
        msg = nonAttrModuleMsg "/real/L\\.nix";
      };
    };
    # A NESTED TREE'S FINDING IS REFUSED BY NAME UNDER A `freeformType` TOO. `nest.z` has an
    # associated option (`nest`, whose declared type is a lax moduleTree that drops `z`), so it is
    # outside the freeform type's domain: it can be neither absorbed nor dropped silently, and at
    # `check = true` it is refused, naming the finding's own absolute path.
    test-nested-finding-refused-under-a-freeformtype-names-its-path = {
      expr = realize {
        check = true;
        modules = [
          {
            config._module.freeformType = t.lazyAttrsOf t.anything;
            options.nest = gm.mkOption { type = laxNest; };
          }
          laxNestDef
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `nest\\.z' is not declared by the nested tree that owns it$";
      };
    };
    # THE FRAME OF THAT PATH. A finding is ABSOLUTE (the nested eval ran at `prefix = abs`), so the
    # refusal names it as is: at `prefix = [ "sub" ]` the message reads `sub.nest.z`, never
    # `sub.sub.nest.z`. At `prefix = [ ]` the two frames coincide, which is why the cell above
    # cannot see a message that prepends `prefix` a second time and this one can.
    test-nested-finding-refusal-is-not-prefixed-twice = {
      expr = realize {
        check = true;
        prefix = [ "sub" ];
        modules = [
          { options.nest = gm.mkOption { type = laxNest; }; }
          laxNestDef
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `sub\\.nest\\.z' is not declared by the nested tree that owns it$";
      };
    };
  };
  # ── the conflict refusal NAMES EVERY DEFINITION'S FILE (ADR-0025 item 1) ─────
  # Two sites throw it — the engine's own `mergeLeaf` and the boundary's `leafFold`, the fold a
  # gen type with none of its own publishes into a FOREIGN module system — and one cell per site
  # meets each through its own entry. The file is the name a reader acts on; before this refusal
  # listed the definitions, both sites named the option and neither file, so every conjunct but
  # the file lines was already satisfied by the state these cells exclude. A scalar value is
  # printed beside its file, which is the rest of what nixpkgs' `mergeEqualOption` lists.
  flake.testsError.conflict-names-files = {
    test-engine-leaf-fold-conflict-names-both-files = {
      expr = realize {
        modules = [
          { options.o = gm.mkOption { type = t.raw; }; }
          {
            _file = "a.nix";
            o = "x";
          }
          {
            _file = "b.nix";
            o = "y";
          }
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `b\\.nix': \"y\"\n- In `a\\.nix': \"x\"$";
      };
    };
    # The BOUNDARY site, reached the only way it is reached: a gen type bringing no fold, mounted
    # in a REAL `lib.evalModules`, which calls the exported `merge` with its own `{ file; value; }`
    # definitions.
    test-boundary-leaf-fold-conflict-names-both-files = {
      expr =
        builtins.deepSeq
          (nixpkgsLib.evalModules {
            modules = [
              {
                options.o = nixpkgsLib.mkOption {
                  type = genMergeVocab.defineType {
                    name = "gauge";
                    verify = v: if builtins.isInt v then null else "expected an int";
                  };
                };
              }
              {
                _file = "a.nix";
                o = 1;
              }
              {
                _file = "b.nix";
                o = 2;
              }
            ];
          }).config
          null;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `b\\.nix': 2\n- In `a\\.nix': 1$";
      };
    };
  };
  # ── the declared default's definition NAMES ITS DECLARING FILE at the folds' refusals
  # (nixpkgs' `evalOptionValue`, `head opt.declarations`) ─────────────────────────────
  # A default beside an `mkOptionDefault` of another value is a conflict, and its text names the file
  # that declared the default, never the engine's `<default>` sentinel: the untyped fold, the leaf fold
  # of a gen type that states `verify`, and the engine's own `_module.check`, which names
  # `lib/modules.nix` as nixpkgs names its `internalModule`, redeclared or not. The type's own fold is
  # ci/tests/declared-file.nix's. RED (each site's rename removed): `In `<default>''.
  flake.testsError.declared-default-file =
    let
      conflict =
        type:
        realize {
          modules = [
            {
              _file = "decl.nix";
              options.o = gm.mkOption ({ default = 1; } // type);
            }
            {
              _file = "def.nix";
              o = gm.mkOptionDefault 2;
            }
          ];
        };
      check =
        ms:
        builtins.deepSeq
          (evalRequest {
            modules = ms ++ [
              {
                _file = "mc.nix";
                config._module.check = gm.mkOptionDefault false;
              }
            ];
          }).config._module.check
          null;
    in
    {
      test-untyped-default-conflict-names-the-declaring-file = {
        expr = conflict { };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `decl\\.nix': 1\n- In `def\\.nix': 2$";
        };
      };
      test-verify-leaf-default-conflict-names-the-declaring-file = {
        expr = conflict {
          type = genMergeVocab.defineType {
            name = "gauge";
            verify = v: if builtins.isInt v then null else "expected an int";
          };
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `decl\\.nix': 1\n- In `def\\.nix': 2$";
        };
      };
      test-module-check-default-conflict-names-lib-modules = {
        expr = check [ ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `_module\\.check' has conflicting definitions:\n- In `lib/modules\\.nix': true\n- In `mc\\.nix': false$";
        };
      };
      # A module's own `_module.<k>` is declared by that module, not the engine: its default names the module's
      # file, as nixpkgs names it. RED (the exclusion widened to every `_module.*` loc): `In `lib/modules.nix''.
      test-user-module-option-default-conflict-names-the-declaring-file = {
        expr =
          builtins.deepSeq
            (evalRequest {
              modules = [
                {
                  _file = "decl.nix";
                  options._module.foo = nixpkgsLib.mkOption {
                    type = nixpkgsLib.types.int;
                    default = 1;
                  };
                }
                {
                  _file = "def.nix";
                  config._module.foo = gm.mkOptionDefault 2;
                }
              ];
            }).options._module.foo.value
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^The option `_module\\.foo' has conflicting definition values:\n- In `decl\\.nix': 1\n- In `def\\.nix': 2\nUse `lib\\.mkForce value` or `lib\\.mkDefault value` to change the priority on any of these definitions\\.\n?$";
        };
      };
      test-redeclared-module-check-default-conflict-names-lib-modules = {
        expr = check [
          {
            _file = "E";
            options._module.check = nixpkgsLib.mkOption { type = nixpkgsLib.types.bool; };
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `_module\\.check' has conflicting definitions:\n- In `lib/modules\\.nix': true\n- In `mc\\.nix': false$";
        };
      };
    };
  flake.testsError.empty-definitions =
    let
      t = genMerge.types;
      sub = t.submodule {
        options.a = genMerge.mkOption { type = t.int; };
      };
    in
    {
      test-submodule-empty-value-refuses-an-undefined-sub-option = {
        expr =
          (genMerge.evalModuleTree { } [
            { options.o = genMerge.mkOption { type = sub; }; }
            { config.o = genMerge.mkIf false { a = 1; }; }
          ]).config.o.a;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `a' is used but not defined$";
        };
      };
    };
}
