# The error-plane half of `tests/hot-path-spellings.nix`'s served test. A module that binds its argument set to an
# identifier (`_:`, `args:`) has no formals, so the served test forces the set it is applied to, and a throwing
# `specialArgs` refuses with its own text. nixpkgs' `evalModules` forces it on the same modules and refuses with the
# same text (the `-nixpkgs-twin` cell). A per-name test over no formals would not force the set, and the evaluation
# would serve the module.
# The served module set's throw (`servedType`, read in place) and a stock root's rebuild refusal (`homedRootAt`)
# are the error-plane halves of `served-module-set` and `root-module-set`; the first refuses on nixpkgs too.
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
  nl = nixpkgsLib;
  declaredIn = ty: [
    {
      _file = "d.nix";
      options.o = nl.mkOption {
        type = ty;
        default = { };
      };
    }
  ];
  # `servedType`'s in-place read of a foreign module set: a throwing set refuses with its own text, on the engine and
  # on nixpkgs' `evalModules`
  throwingSet = declaredIn (nl.types.attrs // { getSubModules = throw "getSubModules forced"; });
  setForced = {
    type = "ThrownError";
    msg = "getSubModules forced";
  };
in
{
  flake.testsError.hot-path = {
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
    test-served-module-set-throws-its-own-text = {
      expr = force (evalRequest { modules = throwingSet; }).options.o.type.getSubModules;
      expectedError = setForced;
    };
    test-served-module-set-throws-its-own-text-nixpkgs-twin = {
      expr = force (nixpkgsLib.evalModules { modules = throwingSet; }).options.o.type.getSubModules;
      expectedError = setForced;
    };
    # `homedRootAt`'s module-set test: a stock root whose rebuild is no option type refuses by name. nixpkgs' `evalModules`
    # aborts uncatchably on the same root (`expected a set but found a string`), so this cell has no nixpkgs twin: a
    # catchable refusal by name over that abort is the move ADR-0039 rule (3) licenses
    test-root-rebuild-refused-by-name = {
      expr =
        force
          (evalRequest {
            modules = declaredIn (nl.types.submodule { } // { substSubModules = _: "nope"; });
          }).config.o;
      expectedError = {
        type = "ThrownError";
        msg = "rebuild over that set is not an option type";
      };
    };
  };
}
