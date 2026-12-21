# The error-plane half of `tests/hot-path-spellings.nix`'s served test. A module that binds its argument set to an
# identifier (`_:`, `args:`) has no formals, so the served test forces the set it is applied to, and a throwing
# `specialArgs` refuses with its own text. nixpkgs' `evalModules` forces it on the same modules and refuses with the
# same text (the `-nixpkgs-twin` cell). A per-name test over no formals would not force the set, and the evaluation
# would serve the module.
{
  evalRequest,
  genMerge,
  nixpkgsLib,
  ...
}:
let
  forced = {
    type = "ThrownError";
    msg = "specialArgs forced";
  };
  mods = mkOption: [
    {
      options.xs = mkOption { default = [ ]; };
    }
    (_: { xs = [ "a" ]; })
  ];
  force = v: builtins.deepSeq v null;
  # Two modules whose definitions throw, read through config and through the provenance record. The engine
  # forces definitions in reverse module order, so the second module's error is the one raised. The level's key
  # grouping reads whether the evaluation states a freeformType; these cells pin that it forces no definition
  # earlier than the walk did.
  orderDecl = {
    options.a.y = genMerge.mkOption {
      type = genMerge.types.int;
      default = 0;
    };
  };
  orderEval = ms: evalRequest { modules = [ orderDecl ] ++ ms; };
  twoConfigs = orderEval [
    { config = throw "first module"; }
    { config = throw "second module"; }
  ];
  twoGroups = orderEval [
    { config.a = throw "first group"; }
    { config.a = throw "second group"; }
  ];
  withArgs = orderEval [
    {
      _module.args.z = 1;
      a.y = 1;
    }
    { config = throw "plain module"; }
  ];
  thrown = msg: {
    type = "ThrownError";
    inherit msg;
  };
in
{
  flake.testsError.hot-path = {
    test-order-config-read = {
      expr = force twoConfigs.config.a.y;
      expectedError = thrown "second module";
    };
    test-order-provenance-defs = {
      expr = force twoConfigs.provenance.a.y.defs;
      expectedError = thrown "second module";
    };
    test-order-provenance-winners = {
      expr = force twoConfigs.provenance.a.y.winners;
      expectedError = thrown "second module";
    };
    test-order-provenance-priority = {
      expr = force twoConfigs.provenance.a.y.priority;
      expectedError = thrown "second module";
    };
    test-order-provenance-defaulted = {
      expr = force twoConfigs.provenance.a.y.defaulted;
      expectedError = thrown "second module";
    };
    test-order-group-config-read = {
      expr = force twoGroups.config.a.y;
      expectedError = thrown "second group";
    };
    test-order-group-provenance-defs = {
      expr = force twoGroups.provenance.a.y.defs;
      expectedError = thrown "second group";
    };
    test-order-args-config-read = {
      expr = force withArgs.config.a.y;
      expectedError = thrown "plain module";
    };
    test-order-args-provenance-defs = {
      expr = force withArgs.provenance.a.y.defs;
      expectedError = thrown "plain module";
    };
    # A STATED SHORTFALL against ADR-0039's serve half, not a guarantee. nixpkgs' override pass keeps a lone
    # definition with no comparison, so its `evalModules` serves 3 here. Gen diverges: its pass compares the priority
    # with itself, and a set priority refuses, uncatchably, with `cannot compare`. The parity repair of the override
    # pass (nixpkgs' singleton arm) flips this cell, and it must change `filterOverrides`' one-definition arm as well
    # as the general fold, or a lone definition keeps gen's semantics while several follow nixpkgs'.
    test-one-definition-incomparable-priority-shortfall-adr0039 = {
      expr =
        force
          (evalRequest {
            modules = [
              { options.solo = genMerge.mkOption { type = genMerge.types.int; }; }
              { solo = genMerge.mkOverride { } 3; }
            ];
          }).config.solo;
      expectedError = {
        type = "EvalError";
        msg = "cannot compare a set with a set";
      };
    };
    test-no-formals-forces-a-throwing-specialArgs = {
      expr =
        force
          (evalRequest {
            specialArgs = throw "specialArgs forced";
            modules = mods genMerge.mkOption;
          }).config.xs;
      expectedError = forced;
    };
    test-no-formals-forces-a-throwing-specialArgs-nixpkgs-twin = {
      expr =
        force
          (nixpkgsLib.evalModules {
            specialArgs = throw "specialArgs forced";
            modules = mods nixpkgsLib.mkOption;
          }).config.xs;
      expectedError = forced;
    };
  };
}
