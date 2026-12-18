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
  # An unknown root argument is refused by name before `forced` resolves anything, so the throwing
  # `src` is never reached.
  flake.testsError.root-entry.test-an-unknown-root-argument-is-refused-by-name-before-any-dependency = {
    expr = builtins.deepSeq (import ../../default.nix {
      inherit prelude;
      src = _: throw "tests-error rootPlanted: a dependency was resolved before the check";
      bogus = 1;
    }) true;
    expectedError.msg =
      "^"
      + prelude.escapeRegex (
        prelude.refusals.unknownOption "gen-merge" (builtins.attrNames (
          builtins.functionArgs (import ../../default.nix)
        )) "bogus"
      )
      + "$";
  };
  # ── THE EVALUATOR DOOR AND THE DECLARATION FOLD, by their MESSAGES ────────────────────────
  # `tryEval` discards message text, so the containment readings in `ci/tests/one-evaluator.nix`
  # say THAT these refuse and never WHICH refusal was raised — and "it threw" passes on any
  # combinator carrying one refusal anywhere in it. These cells read the text.
  flake.testsError.one-evaluator = {
    # ★ THE DOOR NAMES THE TERMS IT DID NOT FIND, at the CONSTRUCTION call, instead of letting a
    # non-evaluator through to die as `attribute 'mkRoots' missing` somewhere inside the knot —
    # an interpreter error naming a gen-merge line, uncatchable by the caller and silent about
    # which of its dependencies was wrong. The refusal is a value the door RETURNS and the
    # construction raises, which is what makes the text assertable at all.
    test-a-scope-missing-its-evaluator-terms-refuses-naming-them = {
      expr = builtins.deepSeq (genMergeWithScope { eval = x: x; }).evalModuleTree null;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: declares a `scope' with no mkRoots, graph.node, mkKinds, mkKind, mintNtaId, decodeNta, graph.empty — the evaluator terms this engine drives the module-tree knot through$";
      };
    };
    # A NESTED term is a path, named as gen-scope publishes it: the real evaluator with one graph
    # constructor taken out of its namespace is refused for that path alone, not for `graph`.
    test-a-scope-missing-a-nested-term-refuses-naming-its-path = {
      expr =
        builtins.deepSeq
          (genMergeWithScope (genScope // { graph = removeAttrs genScope.graph [ "node" ]; })).evalModuleTree
          null;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: declares a `scope' with no graph.node — the evaluator terms this engine drives the module-tree knot through$";
      };
    };
    # A path through a value that is not a record is absent, every term under it named.
    test-a-scope-whose-graph-is-no-record-refuses-naming-the-terms-under-it = {
      expr = builtins.deepSeq (genMergeWithScope (genScope // { graph = 5; })).evalModuleTree null;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: declares a `scope' with no graph.node, graph.empty — the evaluator terms this engine drives the module-tree knot through$";
      };
    };
    # The minting knot's terms are the door's too: without them the root evaluation aborted inside
    # the knot (`attribute 'mkKinds' missing`), uncatchably.
    test-a-scope-missing-a-minting-term-refuses-naming-it = {
      expr =
        builtins.deepSeq (genMergeWithScope (removeAttrs genScope [ "mkKinds" ])).evalModuleTree
          null;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: declares a `scope' with no mkKinds — the evaluator terms this engine drives the module-tree knot through$";
      };
    };
    # The `null` arm is separate because it is the one a caller reaches by wiring a dependency
    # that did not resolve, and the reason it deserves is about the consolidation rather than
    # about a field list: there is no second driver left to fall back to.
    test-a-null-scope-refuses-saying-there-is-no-second-driver = {
      expr = builtins.deepSeq (genMergeWithScope null).evalModuleTree null;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: declares no `scope' — the module tree is evaluated on the one universal graph evaluator, and there is no second driver to fall back to$";
      };
    };
    # ★ THE FOLD NAMES WHAT WAS DEMANDED AND WHERE THE REPAIR IS. A refusal saying only "this
    # module is inadmissible" would leave the author to re-derive which of the two planes they
    # crossed, over a module set the engine has already walked. At `3aa6dac` this shape read
    # `infinite recursion encountered`, which names neither the module, the plane, nor a repair.
    test-a-config-dependent-option-key-set-refuses-at-the-fold = {
      expr = realize {
        modules = [
          (
            { config, ... }:
            {
              options = {
                flag = gm.mkOption {
                  type = t.bool;
                  default = true;
                };
              }
              // (if config.flag then { extra = gm.mkOption { type = t.int; }; } else { });
            }
          )
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a module read `config' while its own declarations were being folded, .*Declare the option unconditionally and gate its `config' instead, or compose the modules before evaluation rather than through `imports = \\[ config\\.… \\]'$";
      };
    };
    # ★ THE GUARD'S DEPTH. The same read, two groups down: the key set at `g.h.k` is reached only
    # by the guard's own recursion into groups, which is a descent of its own rather than
    # `declLeafEntries`'s, so nothing else in the suites pins how far it goes. A walk that stops
    # at the top level is cheaper and green on every other cell, and this module then reads
    # `infinite recursion encountered` — uncatchable and unnamed — instead of the refusal.
    test-a-config-dependent-key-set-three-groups-down-refuses-at-the-fold = {
      expr = realize {
        modules = [
          (
            { config, ... }:
            {
              options.flag = gm.mkOption {
                type = t.bool;
                default = true;
              };
              options.g.h.k =
                if config.flag then
                  {
                    leaf = gm.mkOption {
                      type = t.str;
                      default = "d";
                    };
                  }
                else
                  { };
            }
          )
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a module read `config' while its own declarations were being folded, .*Declare the option unconditionally and gate its `config' instead, or compose the modules before evaluation rather than through `imports = \\[ config\\.… \\]'$";
      };
    };
    # LIVE CONTROL, same run: the same reader over a module set that crosses no plane evaluates.
    # Without it the four cells above are consistent with a door and a fold that refuse
    # everything, which is a broken library passing its own oracle.
    test-the-door-and-the-fold-admit-an-ordinary-module-control = {
      expr = cfg {
        modules = [
          {
            options.ordinary = gm.mkOption {
              type = t.str;
              default = "d";
            };
          }
        ];
      };
      expected = {
        ordinary = "d";
      };
    };
  };
  # ── the engine's reserved keys ──────────────────────────────────────────────────────────────
  # `evalModuleTree`/`declaredOptions { specialArgs }` put the caller's set on the RIGHT of the
  # engine's `config`/`options`/`prefix`, as nixpkgs' `evalModules` does, so a caller key among those
  # three is what a module reading it receives (ADR-0039). The module takes no
  # formals and reads its key only in an option default, so the declaration guard never forces
  # `declArgs` and the `evalModuleTree` answers come from `baseArgs`; the `declaredOptions` answers
  # come from `declArgs`.
  flake.testsError.engine-reserved-args =
    let
      reads = k: args: {
        options.sel = gm.mkOption {
          type = t.raw;
          default = args.${k};
        };
      };
      engine = sa: k: (gm.evalModuleTree { specialArgs = sa; } [ (reads k) ]).options.sel.default;
      declared = sa: k: (gm.declaredOptions { specialArgs = sa; } [ (reads k) ]).sel.default;
      # One answer per key, per door: REFUSED, the caller's value, or LOST (the engine's won).
      answer =
        e:
        let
          r = builtins.tryEval e;
        in
        if !r.success then
          "REFUSED"
        else if r.value == "CALLER" then
          "CALLER"
        else
          "LOST";
      viaWithArgs = k: answer ((t.submodule [ { } ]).withArgs { ${k} = "CALLER"; }).specialArgs.${k};
      one = k: { ${k} = "CALLER"; };
    in
    {
      # `withArgs` and the engine's two strata are separate inlets, so this cell holds them to one
      # answer per key. `name`, `lib` and
      # `anArg` are the controls: every door admits them. Each answer comes through `tryEval`, so this
      # cell is also the catchability oracle.
      test-withArgs-and-both-engine-strata-agree-per-key = {
        expr = builtins.listToAttrs (
          map
            (k: {
              name = k;
              value = {
                withArgs = viaWithArgs k;
                engine = answer (engine (one k) k);
                declared = answer (declared (one k) k);
              };
            })
            [
              "config"
              "options"
              "prefix"
              "name"
              "lib"
              "anArg"
            ]
        );
        expected =
          let
            all3 = v: {
              withArgs = v;
              engine = v;
              declared = v;
            };
          in
          {
            config = all3 "CALLER";
            options = all3 "CALLER";
            prefix = all3 "CALLER";
            name = all3 "CALLER";
            lib = all3 "CALLER";
            anArg = all3 "CALLER";
          };
      };
    };
  # ── AN ENGINE INSTANTIATED WITH `lib = null` NAMES THE NULL INSTANCE WHERE A MODULE READS IT ──
  # The value plane (`tests/lib-instantiation.nix`) asserts that the read is refused; this pins which
  # refusal fired, so a null instance never reads as an engine built with no `lib`.
  flake.testsError.lib-instantiation = {
    test-a-given-null-lib-is-refused-by-name-where-read = {
      expr =
        let
          E = genMergeWithLib null;
        in
        builtins.seq
          (E.evalModuleTree { } [
            { options.weft = E.mkOption { type = E.types.str; }; }
            ({ lib, ... }: { config.weft = builtins.seq lib "read"; })
          ]).config.weft
          null;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a module read the module argument `lib', and this engine was instantiated with `lib = null', a null instance the module system it replaces refuses: instantiate it with a library set, or omit `lib' for an engine that hands its modules none$";
      };
    };
  };
  # ── A DECLARING MODULE READING AN UNSERVED ARGUMENT IS POINTED AT `specialArgs` ──────────────
  # `genMerge` is instantiated with no `lib`, so a `{ lib, ... }:` module reading `lib` while declaring
  # options reads an argument nothing serves (den #766). The refusal keeps the declaration-guard class
  # prefix and names the remedy, `specialArgs`, and the missing instantiating `lib`.
  flake.testsError.unserved-declaration-argument = {
    test-lib-on-a-no-lib-engine-points-at-specialArgs = {
      expr =
        force
          (gm.evalModuleTree { } [
            (
              { lib, ... }:
              {
                options = builtins.seq lib { weft = gm.mkOption { type = t.str; }; };
              }
            )
          ]).options;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a module read the module argument `lib' while its own declarations were being folded.*instantiated without a `lib'.*`specialArgs'.*";
      };
    };
  };
  # ── A STAGED DECLARATION'S ARGUMENT MISS IS A DECLARATION-TIME MISS ─────────────────────────
  # A declaration that reads `options` resolves in a later pass or level; one that also reads an argument nothing
  # serves is refused by the level evaluation's own lookup, which runs at declaration time and says so, with the
  # remedy for that argument. Each cell is beside its value-time twin: the same declaration, resolved without the
  # argument, whose default reads it and keeps the value-time text. `gm` is an engine with no `lib`, and no caller
  # `specialArgs.config` is passed.
  flake.testsError.staged-declaration-argument-miss =
    let
      base = {
        options.base = gm.mkOption { default = 1; };
      };
      ev = mods: (gm.evalModuleTree { } mods).config;
      declared =
        m:
        builtins.attrNames (ev [
          base
          m
        ]);
      valued =
        m:
        (ev [
          base
          m
        ]).staged;
      declMiss = name: tail: {
        type = "ThrownError";
        msg = "^gen-merge: a module read the module argument `${name}' while its own declarations were being folded, and `${name}' is not available in this declaration context\\. ${tail}$";
      };
      plain =
        name:
        declMiss name "Neither its `specialArgs' nor any module's `_module.args' defines it: define it, or pass `${name}' through `specialArgs'";
      valueMiss = name: {
        type = "ThrownError";
        msg = "^gen-merge: module argument `${name}' is not defined$";
      };
      # the miss reached through a config VALUE: a module defining `config.x` from an argument nothing serves, and a
      # staged declaration reading `config.x`. The first throw on the declaration's path is that lookup's, as on nixpkgs
      viaValue = L: [
        { options.x = L.mkOption { default = 0; }; }
        ({ foo, ... }: { config.x = foo; })
        ({ config, ... }: {
          options.staged =
            L.mkOption { default = 1; } // (if config.x == 1 then { description = "s"; } else { });
        })
      ];
      np = nixpkgsLib;
      npDeclared =
        m:
        builtins.attrNames
          (np.evalModules {
            modules = [
              { options.base = np.mkOption { default = 1; }; }
              m
            ];
          }).config;
    in
    {
      test-an-argument-nothing-defines-read-by-a-staged-declaration = {
        expr = declared (
          { options, arg, ... }:
          {
            options.staged =
              if options ? base && arg == "X" then gm.mkOption { default = 1; } else gm.mkOption { default = 2; };
          }
        );
        expectedError = plain "arg";
      };
      test-an-argument-nothing-defines-read-by-a-staged-declaration-on-nixpkgs = {
        expr = npDeclared (
          { options, arg, ... }:
          {
            options.staged =
              if options ? base && arg == "X" then np.mkOption { default = 1; } else np.mkOption { default = 2; };
          }
        );
        expectedError = {
          type = "EvalError";
          msg = "attribute 'arg' missing";
        };
      };
      test-an-argument-nothing-defines-read-at-value-time = {
        expr = valued (
          { options, arg, ... }:
          {
            options.staged =
              if options ? base then gm.mkOption { default = arg; } else gm.mkOption { default = 2; };
          }
        );
        expectedError = valueMiss "arg";
      };
      test-an-argument-nothing-defines-read-through-a-config-value-by-a-staged-declaration = {
        expr = builtins.attrNames (ev (viaValue gm));
        expectedError = plain "foo";
      };
      test-an-argument-nothing-defines-read-through-a-config-value-by-a-staged-declaration-on-nixpkgs = {
        expr = builtins.attrNames (np.evalModules { modules = viaValue np; }).config;
        expectedError = {
          type = "EvalError";
          msg = "attribute 'foo' missing";
        };
      };
      test-name-read-by-a-staged-declaration = {
        expr = declared (
          { options, name, ... }:
          {
            options.staged =
              if options ? base && name == "X" then
                gm.mkOption { default = 1; }
              else
                gm.mkOption { default = 2; };
          }
        );
        expectedError = plain "name";
      };
      test-name-read-at-value-time = {
        expr = valued (
          { options, name, ... }:
          {
            options.staged =
              if options ? base then gm.mkOption { default = name; } else gm.mkOption { default = 2; };
          }
        );
        expectedError = valueMiss "name";
      };
      test-lib-on-a-no-lib-engine-read-by-a-staged-declaration-points-at-specialArgs = {
        expr = declared (
          { options, lib, ... }:
          {
            options.staged =
              if options ? base && lib != null then
                gm.mkOption { default = 1; }
              else
                gm.mkOption { default = 2; };
          }
        );
        expectedError = declMiss "lib" "This engine was instantiated without a `lib', so it serves none: pass `lib' through `specialArgs'";
      };
      test-lib-on-a-no-lib-engine-read-at-value-time = {
        expr = valued (
          { options, lib, ... }:
          {
            options.staged =
              if options ? base then
                gm.mkOption { default = builtins.seq lib 1; }
              else
                gm.mkOption { default = 2; };
          }
        );
        expectedError = valueMiss "lib";
      };
    };
  # A NIXPKGS SUBMODULE'S `nestedTypes` IS NEVER FORCED WHERE NIXPKGS WOULD NOT FORCE IT
  # (`../tests/submodule-laziness.nix` holds the values). The recogniser is for
  # laziness only, so what it does not admit keeps its carrying spelling read: the same poison on
  # a `listOf`/`attrsOf` fires, and a hand-built container whose payload states `modules` beside a
  # static gen nesting element, stating no `getSubModules`, keeps both ruled refusals (the
  # import refusal's nesting-element refusal). Its renaming join is met rather than refused (G11): the
  # type's fold never applies its element, so every declared check accepts `[ 70000 ]` and nixpkgs
  # serves it too. Each has its `staticModules` twin. The undeclared control refuses naming the full path
  # as nixpkgs does, from the joined evaluation rather than one operand's.
  flake.testsError.submodule-laziness =
    let
      lib = nixpkgsLib;
      np = lib.types;
      int = lib.mkOption { type = np.int; };
      poisonMsg = "submodule-laziness: nestedTypes forced e975a05c0a";
      poison = ty: ty // { nestedTypes = throw poisonMsg; };
      fired = {
        type = "ThrownError";
        msg = "^${poisonMsg}$";
      };
      at = modules: builtins.deepSeq (cfg { inherit modules; }).s null;
      fakeList =
        elem: payload:
        lib.mkOptionType {
          name = "fakeList";
          check = builtins.isList;
          merge = _loc: defs: lib.concatMap (d: d.value) defs;
          nestedTypes.elemType = elem;
          functor = np.defaultFunctor "fakeList" // {
            inherit payload;
            binOp = a: _b: a;
            type = _p: fakeList elem payload;
          };
        };
      nesting = payload: [
        {
          options.s = lib.mkOption {
            type = fakeList (t.submodule { options.y = int; }) payload;
            default = [ ];
          };
        }
        { s = [ { y = 2; } ]; }
      ];
      redeclared = payload: [
        {
          options.s = lib.mkOption {
            type = fakeList np.port payload;
            default = [ ];
          };
        }
        { options.s = lib.mkOption { type = fakeList np.int payload; }; }
        { s = [ 70000 ]; }
      ];
      nestingRefusal = {
        type = "ThrownError";
        msg = "^gen-merge: `evalModuleTree' at option `s': the option type `fakeList' declares a gen nesting type as an element \\(its `nestedTypes\\.elemType'\\), and it cannot thread the evaluation to that nested tree here\\..*$";
      };
    in
    {
      test-a-poisoned-listOf-is-read = {
        expr = at [
          {
            options.s = lib.mkOption {
              type = poison (np.listOf np.int);
              default = [ ];
            };
          }
          { s = [ 1 ]; }
        ];
        expectedError = fired;
      };
      test-a-poisoned-listOf-redeclared-is-read = {
        expr = at [
          {
            options.s = lib.mkOption {
              type = poison (np.listOf np.int);
              default = [ ];
            };
          }
          { options.s = lib.mkOption { type = poison (np.listOf np.int); }; }
          { s = [ 1 ]; }
        ];
        expectedError = fired;
      };
      test-a-poisoned-attrsOf-is-read = {
        expr = at [
          {
            options.s = lib.mkOption {
              type = poison (np.attrsOf np.int);
              default = { };
            };
          }
          { s.k = 1; }
        ];
        expectedError = fired;
      };
      # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves [ { y = 2; } ]; this pins the refusal, not a verdict that it is right.
      test-a-payload-stating-modules-keeps-the-nesting-element-refusal = {
        expr = at (nesting {
          modules = [ ];
        });
        expectedError = nestingRefusal;
      };
      # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves [ { y = 2; } ]; this pins the refusal, not a verdict that it is right.
      test-a-payload-stating-static-modules-keeps-the-nesting-element-refusal = {
        expr = at (nesting {
          staticModules = [ ];
        });
        expectedError = nestingRefusal;
      };
      test-a-payload-stating-modules-meets-the-renaming-join = {
        expr = at (redeclared {
          modules = [ ];
        });
        expected = null;
      };
      test-a-payload-stating-static-modules-meets-the-renaming-join = {
        expr = at (redeclared {
          staticModules = [ ];
        });
        expected = null;
      };
      test-an-undeclared-key-names-the-joined-path = {
        expr = at [
          {
            options.s = lib.mkOption {
              type = np.submodule { config.y = 2; };
              default = { };
            };
          }
          { options.s = lib.mkOption { type = np.submodule { options.x = int; }; }; }
        ];
        expectedError = {
          type = "ThrownError";
          msg = "^The option `s\\.y' does not exist\\. Definition values:\n- In `<unknown-file>': 2\n\nDid you mean `s\\.x'\\?$";
        };
      };
      # Cross-defined over three declarations (the values are in
      # `../tests/submodule-laziness.nix`): a sub-option nobody declares is refused naming the full path, as
      # nixpkgs does, not by the fold's intermediate join at its own root.
      test-a-cross-defined-undeclared-key-names-the-joined-path = {
        expr =
          let
            sub = n: {
              options.${n} = lib.mkOption {
                type = np.int;
                default = 0;
              };
            };
          in
          builtins.deepSeq
            (cfg {
              modules = [
                {
                  options.accts = lib.mkOption {
                    type = np.attrsOf (np.submodule (sub "base"));
                    default = { };
                  };
                }
                { options.accts = lib.mkOption { type = np.attrsOf (np.submodule { config.nope = 5; }); }; }
                { options.accts = lib.mkOption { type = np.attrsOf (np.submodule (sub "b")); }; }
                { accts.x = { }; }
              ];
            }).accts
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^The option `accts\\.x\\.nope' does not exist\\. Definition values:\n- In `<unknown-file>': 5\n\nDid you mean `accts\\.x\\.base' or `accts\\.x\\.b'\\?$";
        };
      };
    };
  # A mixed `submodule`/`partialSubmodule` redeclaration refuses by name, naming both
  # constructors, in both orders. The catchable form and the identity cells are ./tests/partial-submodule.nix.
  flake.testsError.partial-submodule =
    let
      lopt = {
        options.l = gm.mkOption {
          type = t.listOf t.str;
          default = [ ];
        };
      };
      bopt = {
        options.b = gm.mkOption {
          type = t.bool;
          default = false;
        };
      };
      mixed =
        first: second:
        builtins.deepSeq
          (gm.evalModuleTree { } [
            { options.x = gm.mkOption { type = first lopt; }; }
            { options.x = gm.mkOption { type = second bopt; }; }
            { x.l = gm.mkForce [ "a" ]; }
          ]).config.x
          null;
      refusal = pair: {
        type = "ThrownError";
        msg = "^gen-merge: option `x' is declared with types that do not merge \\(${pair}\\); declared in <unknown-file>, <unknown-file>$";
      };
    in
    {
      test-mixed-submodule-first-refuses-naming-both = {
        expr = mixed t.submodule gm.partialSubmodule;
        expectedError = refusal "`submodule' and `partialSubmodule'";
      };
      test-mixed-partial-first-refuses-naming-both = {
        expr = mixed gm.partialSubmodule t.submodule;
        expectedError = refusal "`partialSubmodule' and `submodule'";
      };
    };
  # ★ A STATED EVALUATOR DIVERGENCE (README "Known byte-mode boundaries", the `submodule` bullet).
  # `mkSubmodule`'s sealed `modules` component is the caller's module list, so one function reached
  # through two slots of an option type inside it splits `==`: refused on Nix and Determinate, `true`
  # on Lix. The split cell holds the verdict to the RUNNING evaluator's own `==` on a literal two-slot
  # shape, so it reds on any evaluator whose `typeEq` stops answering as its `==` does; the partner,
  # one bound function in two constructions, is the verdict a closure here would move, `true` ×3.
  flake.testsError.submodule-evaluator-divergence =
    let
      verdict =
        v:
        let
          o = builtins.tryEval (builtins.deepSeq v v);
        in
        if o.success then o.value else "REFUSED";
      teq = a: b: verdict (genTypes.typeEq a b);
      ownEq =
        x: y:
        let
          o = builtins.tryEval (x == y);
        in
        o.success && o.value;
      sl = {
        f = x: x;
      };
      f = sl.f;
      twoSlots = if ownEq { c = sl.f; } { c = sl.f; } then true else "REFUSED";
      sub = m: t.submodule { options.a = gm.mkOption { type = m; }; };
    in
    {
      test-a-function-option-type-by-selection-answers-as-the-evaluator-s-own-identity = {
        expr = teq (sub sl.f) (sub sl.f) == twoSlots;
        expected = true;
      };
      test-a-bound-function-option-type-is-one-submodule = {
        expr = {
          bound = teq (sub f) (sub f);
          self =
            let
              x = sub f;
            in
            teq x x;
        };
        expected = {
          bound = true;
          self = true;
        };
      };
    };
  # A caller's `specialArgs.config` that lacks the argument (`tests/specialargs-config-lookup.nix` holds what it
  # serves): nixpkgs looks nowhere else and aborts, and gen refuses by name, also where this evaluation's own
  # modules define the argument or its position supplies `name`.
  flake.testsError.specialargs-config-lookup =
    let
      np = nixpkgsLib;
      empty.config._module.args = { };
      own.config._module.args.arg = "OWN";
      reader = L: { arg, ... }: { options.x = L.mkOption { default = arg; }; };
      named = L: { name, ... }: { options.x = L.mkOption { default = name; }; };
      keyed = L: { arg, ... }: { options.${arg} = L.mkOption { }; };
      staged = L: [
        own
        { options.base = L.mkOption { default = 1; }; }
        (
          { options, arg, ... }:
          {
            options.staged =
              if options ? base && arg == "OWN" then L.mkOption { default = 1; } else L.mkOption { default = 2; };
          }
        )
      ];
      stagedValue = L: [
        own
        { options.base = L.mkOption { default = 1; }; }
        (
          { options, arg, ... }:
          {
            options.staged =
              if options ? base then L.mkOption { default = arg; } else L.mkOption { default = 2; };
          }
        )
      ];
      top =
        L: specialArgs: modules:
        ((if L ? evalModules then L.evalModules else evalRequest) { inherit specialArgs modules; }).config;
      position =
        L: type:
        (top L { } [
          {
            options.o = L.mkOption { inherit type; };
            config.o = { };
          }
        ]).o.x;
      aborts = name: {
        type = "EvalError";
        msg = "attribute '${name}' missing";
      };
      refuses = name: {
        type = "ThrownError";
        msg = "^gen-merge: module argument `${name}' is not defined$";
      };
    in
    {
      test-np-a-caller-config-lacking-the-argument = {
        expr = (top np empty [ (reader np) ]).x;
        expectedError = aborts "arg";
      };
      test-gen-a-caller-config-lacking-the-argument = {
        expr = (top gm empty [ (reader gm) ]).x;
        expectedError = refuses "arg";
      };
      test-np-a-caller-config-lacking-the-argument-a-module-defines = {
        expr =
          (top np empty [
            own
            (reader np)
          ]).x;
        expectedError = aborts "arg";
      };
      test-gen-a-caller-config-lacking-the-argument-a-module-defines = {
        expr =
          (top gm empty [
            own
            (reader gm)
          ]).x;
        expectedError = refuses "arg";
      };
      test-np-a-caller-config-without-module = {
        expr = (top np { config = { }; } [ (reader np) ]).x;
        expectedError = aborts "_module";
      };
      # nixpkgs' failure is an evaluation error `tryEval` does not catch; gen's is a named, catchable refusal
      # (`tests/specialargs-config-lookup.nix` reads `tryEval` on gen's side)
      test-np-a-caller-config-without-module-escapes-tryEval = {
        expr = builtins.tryEval (top np { config = { }; } [ (reader np) ]).x;
        expectedError = aborts "_module";
      };
      test-np-a-caller-config-lacking-the-argument-escapes-tryEval = {
        expr = builtins.tryEval (top np empty [ (reader np) ]).x;
        expectedError = aborts "arg";
      };
      test-gen-a-caller-config-without-module = {
        expr = (top gm { config = { }; } [ (reader gm) ]).x;
        expectedError = refuses "arg";
      };
      test-np-a-caller-config-lacking-name = {
        expr = position np (
          np.types.submoduleWith {
            modules = [ (named np) ];
            specialArgs = empty;
          }
        );
        expectedError = aborts "name";
      };
      test-gen-a-caller-config-lacking-name = {
        expr = position gm ((t.submodule [ (named gm) ]).withArgs empty);
        expectedError = refuses "name";
      };
      # an option declared over `options` is tried again by a staged pass, which reads the modules' own arguments
      test-np-a-caller-config-lacking-an-argument-a-staged-declaration-reads = {
        expr = builtins.attrNames (top np empty (staged np));
        expectedError = aborts "arg";
      };
      test-gen-a-caller-config-lacking-an-argument-a-staged-declaration-reads = {
        expr = builtins.attrNames (top gm empty (staged gm));
        expectedError = {
          type = "ThrownError";
          msg = "a module read the module argument `arg' while its own declarations were being folded.*Under the caller's `specialArgs.config' it is looked up in that set's `_module.args', which does not define it";
        };
      };
      # its value-time twin: the same staged declaration, resolved without reading `arg`, whose default reads it;
      # the value read keeps the value-time text
      test-gen-a-caller-config-lacking-an-argument-a-staged-declaration-reads-at-value-time = {
        expr = (top gm empty (stagedValue gm)).staged;
        expectedError = refuses "arg";
      };
      test-np-a-caller-config-lacking-an-argument-an-option-key-reads = {
        expr = builtins.attrNames (top np empty [ (keyed np) ]);
        expectedError = aborts "arg";
      };
      test-gen-a-caller-config-lacking-an-argument-an-option-key-reads = {
        expr = builtins.attrNames (top gm empty [ (keyed gm) ]);
        expectedError = {
          type = "ThrownError";
          msg = "a module read the module argument `arg' while its own declarations were being folded.*Under the caller's `specialArgs.config' it is looked up in that set's `_module.args', which does not define it";
        };
      };
    };
}
