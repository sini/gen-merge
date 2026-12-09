# AN `mkIf` WHOSE CONDITION IS NOT A BOOLEAN IS REFUSED BY NAME, as nixpkgs' `dischargeProperties` refuses it
# (`lib/modules.nix`, "‘mkIf’ called with a non-Boolean condition"). Forced inside `builtins.tryEval`, the read
# answers `success = false` on both engines, where a bare `if` on the condition would be an evaluator type error
# that `tryEval` cannot catch, so the whole evaluation would abort. The `true` and `false` controls read values (1
# and the default 0), so a read that never discharged the condition cannot pass. The message is pinned in
# ../tests-error.nix `mkifCondition`.
#
# RED: `lib/priority.nix` at `if v.condition` in `dischargeIn` aborts this suite on
# `expected a Boolean but found a string`; the same in `dischargePropertiesAt` alone aborts the path-twin cells.
{
  genMerge,
  nixpkgsLib,
  prelude,
  ...
}:
let
  gm = genMerge;
  priority = import ../../lib/priority.nix { inherit prelude; };
  read =
    L: eval: cond:
    let
      x =
        (eval [
          {
            options.x = L.mkOption {
              type = L.types.int;
              default = 0;
            };
          }
          { config.x = L.mkIf cond 1; }
        ]).config.x;
    in
    builtins.tryEval (builtins.deepSeq x x);
  gen = read gm (gm.evalModuleTree { });
  stock = read nixpkgsLib (modules: nixpkgsLib.evalModules { inherit modules; });
  at = v: (builtins.tryEval (builtins.deepSeq (priority.dischargePropertiesAt v) true)).success;
in
{
  flake.tests.mkif-condition = {
    test-a-non-boolean-condition-is-refused-catchably = {
      expr = gen "yes";
      expected = stock "yes";
    };
    test-a-true-condition-serves-the-content = {
      expr = gen true;
      expected = {
        success = true;
        value = 1;
      };
    };
    test-a-false-condition-serves-the-default = {
      expr = gen false;
      expected = {
        success = true;
        value = 0;
      };
    };
    test-the-stock-twin-refuses-catchably = {
      expr = stock "yes";
      expected = {
        success = false;
        value = false;
      };
    };
    test-the-path-twin-refuses-catchably = {
      expr = at (gm.mkIf "yes" 1);
      expected = false;
    };
    test-the-path-twin-refuses-beneath-a-merge = {
      expr = at (gm.mkMerge [ (gm.mkIf null 1) ]);
      expected = false;
    };
    test-the-path-twin-discharges-a-boolean = {
      expr = map (x: x.value) (
        priority.dischargePropertiesAt (
          gm.mkMerge [
            (gm.mkIf true 1)
            (gm.mkIf false 2)
          ]
        )
      );
      expected = [ 1 ];
    };
  };
}
