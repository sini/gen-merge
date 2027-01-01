# Declaration-plane spine walks (`validateDeclSubtree`, `declarationGuard`'s `spine`,
# `stagedDeclarations`, `declLeafEntries`, `spineFold`, `mergeOptionDeclTrees`) stop structurally
# at derivations and unknown `_type` values instead of descending into self-referential fields like
# `drv.out` and overflowing uncatchably. Known declaration-plane misuse tags
# (`mkMerge`, bare `types.*`, evaluated configurations) still refuse by name, and an option group
# carrying an unread `type` key is not forced by the derivation check.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  g = genMerge;
  M = nixpkgsLib;
  s = M.types;

  drv = derivation {
    name = "xo6q3-dummy";
    builder = "/bin/sh";
    system = "x86_64-linux";
  };
  customTypedCycle =
    let
      x = {
        _type = "custom-typed-value";
        self = x;
      };
    in
    x;

  sibMod = {
    options.sib = M.mkOption {
      type = s.int;
      default = 42;
    };
  };
  evalSib = ms: (g.evalModuleTree { } ms).config.sib;
in
{
  flake.tests.decl-spine-typed-values = {
    test-derivation-in-options-serves-sibling-across-closed-open-nested-and-multi = {
      expr = {
        closed = evalSib [
          sibMod
          { options.bad = drv; }
        ];
        closedViaImport = evalSib [
          {
            imports = [
              sibMod
              { options.bad = drv; }
            ];
          }
        ];
        open = evalSib [
          (
            { ... }:
            {
              options.sib = M.mkOption {
                type = s.int;
                default = 42;
              };
              options.bad = drv;
            }
          )
        ];
        nested = evalSib [
          sibMod
          { options.grp.bad = drv; }
        ];
        twoModules = evalSib [
          sibMod
          { options.bad = drv; }
          { options.bad = drv; }
        ];
        stockControl =
          (M.evalModules {
            modules = [
              sibMod
              { options.bad = drv; }
            ];
          }).config.sib;
      };
      expected = {
        closed = 42;
        closedViaImport = 42;
        open = 42;
        nested = 42;
        twoModules = 42;
        stockControl = 42;
      };
    };

    test-unknown-typed-cyclic-value-in-options-serves-sibling = {
      expr = {
        closed = evalSib [
          sibMod
          { options.bad = customTypedCycle; }
        ];
        open = evalSib [
          (
            { ... }:
            {
              options.sib = M.mkOption {
                type = s.int;
                default = 42;
              };
              options.bad = customTypedCycle;
            }
          )
        ];
        twoModules = evalSib [
          sibMod
          { options.bad = customTypedCycle; }
          { options.bad = customTypedCycle; }
        ];
      };
      expected = {
        closed = 42;
        open = 42;
        twoModules = 42;
      };
    };

    test-control-known-misuse-tags-still-refuse-catchably = {
      expr = {
        bareType =
          (builtins.tryEval (evalSib [
            sibMod
            { options.bad = s.int; }
          ])).success;
        combinator =
          (builtins.tryEval (evalSib [
            sibMod
            { options.bad = M.mkMerge [ ]; }
          ])).success;
        configuration =
          (builtins.tryEval (evalSib [
            sibMod
            { options.bad = g.evalModuleTree { } [ sibMod ]; }
          ])).success;
      };
      expected = {
        bareType = false;
        combinator = false;
        configuration = false;
      };
    };

    test-control-option-group-with-unread-type-key-stays-lazy-in-open-module = {
      expr =
        (g.evalModuleTree { } [
          (
            { ... }:
            {
              options.grp = {
                a = M.mkOption {
                  type = s.int;
                  default = 7;
                };
                type = throw "unread option named type";
              };
            }
          )
        ]).config.grp.a;
      expected = 7;
    };

    test-control-warm-re-eval-does-not-overflow-on-derivation-in-options = {
      expr =
        let
          baseMods = [
            sibMod
            { options.bad = drv; }
          ];
          edited = [ { config.sib = 99; } ];
          base = g.evalModuleTree { } baseMods;
          warm = g.evalModuleTree {
            warmFrom = base;
            editedModules = edited;
          } (baseMods ++ edited);
        in
        warm.config.sib;
      expected = 99;
    };

    test-mixed-non-option-and-group-or-leaf-refuses-in-both-orders = {
      expr =
        let
          grp = {
            options.bad.child = M.mkOption {
              type = s.int;
              default = 1;
            };
          };
          leaf = {
            options.bad = M.mkOption {
              type = s.int;
              default = 1;
            };
          };
          subLeaf = {
            options.bad = M.mkOption {
              type = s.submodule {
                options.child = M.mkOption {
                  type = s.int;
                  default = 1;
                };
              };
              default = { };
            };
          };
          fails = ms: !(builtins.tryEval ((g.evalModuleTree { } ms).config.bad.child or null)).success;
          failsLeaf = ms: !(builtins.tryEval ((g.evalModuleTree { } ms).config.bad or null)).success;
        in
        {
          drvThenGroup = fails [
            { options.bad = drv; }
            grp
          ];
          groupThenDrv = fails [
            grp
            { options.bad = drv; }
          ];
          typedThenGroup = fails [
            { options.bad = customTypedCycle; }
            grp
          ];
          groupThenTyped = fails [
            grp
            { options.bad = customTypedCycle; }
          ];
          drvThenLeaf = failsLeaf [
            { options.bad = drv; }
            leaf
          ];
          leafThenDrv = failsLeaf [
            leaf
            { options.bad = drv; }
          ];
          typedThenLeaf = failsLeaf [
            { options.bad = customTypedCycle; }
            leaf
          ];
          leafThenTyped = failsLeaf [
            leaf
            { options.bad = customTypedCycle; }
          ];
          subLeafThenDrv = fails [
            subLeaf
            { options.bad = drv; }
          ];
          drvThenSubLeaf = fails [
            { options.bad = drv; }
            subLeaf
          ];
        };
      expected = {
        drvThenGroup = true;
        groupThenDrv = true;
        typedThenGroup = true;
        groupThenTyped = true;
        drvThenLeaf = true;
        leafThenDrv = true;
        typedThenLeaf = true;
        leafThenTyped = true;
        subLeafThenDrv = true;
        drvThenSubLeaf = true;
      };
    };

    test-a-raw-declaration-cannot-shadow-a-freeform-definition = {
      expr =
        let
          read =
            raw: value: check:
            (g.evalModuleTree { } [
              sibMod
              { freeformType = s.attrsOf s.anything; }
              {
                options.bad = raw;
                config._module.check = check;
              }
              { config.bad = value; }
            ]).config;
          typed = {
            _type = "widget";
            x = 1;
          };
          fails = c: !(builtins.tryEval c.bad).success;
        in
        {
          scalar = fails (read typed 42 true);
          nested = fails (read typed { x = 42; } false);
          package = fails (read drv 42 true);
          sibling = (read typed 42 true).sib;
          free =
            (g.evalModuleTree { } [
              { freeformType = s.attrsOf s.anything; }
              { config.bad = 42; }
            ]).config.bad;
        };
      expected = {
        scalar = true;
        nested = true;
        package = true;
        sibling = 42;
        free = 42;
      };
    };

    test-authored-config-at-non-option-key-is-not-dropped = {
      expr = {
        drvDirect =
          !(builtins.tryEval (evalSib [
            sibMod
            { options.bad = drv; }
            { config.bad = 1; }
          ])).success;
        typedDirect =
          !(builtins.tryEval (evalSib [
            sibMod
            { options.bad = customTypedCycle; }
            { config.bad = 1; }
          ])).success;
        drvNested =
          !(builtins.tryEval (evalSib [
            sibMod
            { options.bad = drv; }
            { config.bad.child = 1; }
          ])).success;
        typedNested =
          !(builtins.tryEval (evalSib [
            sibMod
            { options.bad = customTypedCycle; }
            { config.bad.child = 1; }
          ])).success;
      };
      expected = {
        drvDirect = true;
        typedDirect = true;
        drvNested = true;
        typedNested = true;
      };
    };
  };
}
