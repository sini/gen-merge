# AN `mkIf` WHOSE CONDITION IS NOT A BOOLEAN IS REFUSED BY NAME, as nixpkgs' `dischargeProperties` refuses it
# (`lib/modules.nix`, "‘mkIf’ called with a non-Boolean condition"). Forced inside `builtins.tryEval`, the read
# answers `success = false` on both engines, where a bare `if` on the condition would be an evaluator type error
# that `tryEval` cannot catch, so the whole evaluation would abort. The `true` and `false` controls read values (1
# and the default 0), so a read that never discharged the condition cannot pass. The message is pinned in
# ../tests-error.nix `mkifCondition`.
#
# The `_module.args` push-down reads a condition before any discharge, where a module's arguments outrank the engine's
# own (`mkIf c (mkForce { … })`): there too it is refused by name once an argument is read, and an unread argument still
# serves, as nixpkgs serves it.
#
# RED: `lib/priority.nix` at `if v.condition` in `dischargeIn` aborts this suite on
# `expected a Boolean but found a string`; the same in `dischargePropertiesAt` alone aborts the path-twin cells, and
# in `lib/modules.nix`'s `_module.args` priority walk (`overridden`, `moduleArgSetsOf`) the `module-args` cells.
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
  # `x` reads the argument `foo` (or not); `foo` is stated by a module whose `_module.args` outranks the engine's own
  # only under `cond`. `second`: another module outranks it first, so `overridden`'s `any` stops before it and the
  # priority fold (`moduleArgSetsOf`'s `top`) reads its condition.
  args =
    L: eval: route: cond:
    let
      optX = {
        options.x = L.mkOption {
          type = L.types.int;
          default = 0;
        };
      };
      stating = {
        _module.args = L.mkIf cond (L.mkForce { foo = 1; });
      };
      reading = { foo, ... }: { config.x = foo; };
      x =
        (eval
          {
            unread = [
              optX
              stating
              { config.x = 2; }
            ];
            read = [
              optX
              stating
              reading
            ];
            second = [
              optX
              { _module.args = L.mkForce { bar = 2; }; }
              stating
              reading
            ];
          }
          .${route}
        ).config.x;
    in
    builtins.tryEval (builtins.deepSeq x x);
  genArgs = args gm (gm.evalModuleTree { });
  stockArgs = args nixpkgsLib (modules: nixpkgsLib.evalModules { inherit modules; });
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
    test-module-args-an-unread-argument-serves = {
      expr = genArgs "unread" "yes";
      expected = stockArgs "unread" "yes";
    };
    test-module-args-a-read-argument-is-refused-catchably = {
      expr = genArgs "read" "yes";
      expected = stockArgs "read" "yes";
    };
    test-module-args-the-priority-fold-refuses-catchably = {
      expr = genArgs "second" "yes";
      expected = stockArgs "second" "yes";
    };
    test-module-args-a-true-condition-serves-the-argument = {
      expr = map (r: genArgs r true) [
        "read"
        "second"
      ];
      expected = [
        {
          success = true;
          value = 1;
        }
        {
          success = true;
          value = 1;
        }
      ];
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
