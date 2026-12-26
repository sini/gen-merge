{
  modulesShLib,
  nixpkgsLib,
  genMerge,
  ...
}:
let
  cases = import ../copy-recovery.nix { inherit modulesShLib nixpkgsLib genMerge; };
  serves = run: {
    expr = run "b";
    expected.k = "b";
  };
  surface =
    engine:
    (engine.evalModules {
      modules = [
        ({ lib, ... }: {
          options.o = lib.mkOption { type = lib.types.bool; };
          config.o = lib.types ? addCheck && !(lib.types ? defineType);
        })
      ];
    }).config.o;
in
{
  flake.tests.copy-recovery = {
    test-stock-module-arguments = {
      expr = map surface [
        nixpkgsLib
        modulesShLib
      ];
      expected = [
        true
        true
      ];
    };
    test-direct-wrapper = serves cases.direct;
    test-completed-attrs = serves cases.genDirect;
    test-completed-nested-attrs = serves cases.genNested;
    test-add-check-stock = serves cases.stockReference;
    test-add-check-bridge = serves cases.stockBridge;
    test-add-check-wrapped = serves cases.stockWrapped;
  };
}
