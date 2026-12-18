# THE CHECK PASSES ALLOCATE LESS AND KEEP EVERY ANSWER: the
# declaration guard's spine walk, the closed-set stratum, the declaration-plane misuse walk, the
# orphan refusal's grouping and the order pass's marker scan (`lib/modules.nix`) each drop an
# allocation their answer never read. The refusals through the same sites are pinned on
# `testsError` (`../tests-error.nix`, group `check-pass-sharing`).
#
# The order pass at `mergeDefsWith` and at `mergeDefsPartial` had no discriminating cell: dropping
# either site's sort read both suites green. Each order cell below reds exactly its own site.
#
# RED: the declaration fold's root check classifying each root's children (forcing them in the
# `filter`, before the fold zips the trees) changes, on `testsError`, which of two throwing
# declarations refuses. The stratum-1 fold is read on
# its one production route, a gen `submodule` typing a `_module` leaf (`declared-lazy-…`): the public
# door reads the value path's declarations, whose guard forces a throwing sibling as nixpkgs'
# `.options` does, so the fold's own laziness is read on a declaration's `example`.
{ genMerge, ... }:
let
  gm = genMerge;
  t = gm.types;
  orderDefs = [
    {
      file = "/a";
      value = [ "b" ];
    }
    {
      file = "/b";
      value = gm.mkBefore [ "a" ];
    }
  ];
in
{
  flake.tests.check-pass-sharing = {
    test-order-value-fold-sorts-a-before-definition = {
      expr = gm.mergeDefs [ "l" ] (t.listOf t.str) orderDefs;
      expected = [
        "a"
        "b"
      ];
    };
    test-order-partial-fold-sorts-a-before-definition = {
      expr = gm.mergeDefsPartial [ "l" ] (t.listOf t.str) orderDefs;
      expected = [
        "a"
        "b"
      ];
    };
    # The stratum-1 fold's one production route: a `_module` leaf typed by a gen `submodule` folds its
    # declarations without forcing a declaration's `example`. The public stratum-1 door
    # (`declaredOptions`) does not reach that fold; its reads are the control.
    test-declared-lazy-fold-does-not-force-a-throwing-example =
      let
        sub = t.submodule {
          options.a = gm.mkOption {
            type = t.int;
            default = 0;
            example = throw "LAZY";
          };
        };
        leaf = {
          options._module = gm.mkOption { type = sub; };
        };
        x = gm.mkOption { type = t.int; };
      in
      {
        expr = {
          config =
            (gm.evalModuleTree { } [
              leaf
              {
                config.x = 1;
                options.x = x;
              }
            ]).config;
          declared = builtins.attrNames (
            gm.declaredOptions { } [
              leaf
              { options.x = x; }
            ]
          );
        };
        expected = {
          config.x = 1;
          declared = [
            "_module"
            "x"
          ];
        };
      };
  };
}
