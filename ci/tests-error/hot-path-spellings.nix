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
in
{
  flake.testsError.hot-path = {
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
