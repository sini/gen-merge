# The message half of `tests/lib-instantiation.nix`'s null-instance cell (`lib-instantiation-nested`): a type
# built by an engine given `lib = null`, evaluated inside another instance's evaluation, refuses a module's `lib`
# read by the null instance's own name, as nixpkgs' module system refuses a null instance, and as the null
# engine's own evaluation refuses it. Its value-plane twins (a module reading no `lib`, a caller's `lib`) serve.
{
  genMergeWithLib,
  nixpkgsLib,
  ...
}:
let
  GA = genMergeWithLib (nixpkgsLib.extend (_: _: { marker = "A"; }));
  Gnull = genMergeWithLib null;
in
{
  flake.testsError.nested-instance = {
    test-a-null-instance-type-refuses-a-lib-read-by-the-null-instance-name = {
      expr =
        (GA.evalModuleTree { } [
          {
            options.h = GA.mkOption {
              type = Gnull.types.submodule (
                { lib, ... }:
                {
                  options.x = lib.mkOption { default = "read"; };
                }
              );
            };
          }
          { config.h = { }; }
        ]).config.h.x;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a module read the module argument `lib', and this engine was instantiated with `lib = null'";
      };
    };
  };
}
