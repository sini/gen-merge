# A `_module.freeformType` that is not a type, defined in an evaluation where a module's push-down reads `config`.
# On the seam's stock surface it is refused as nixpkgs' `nullOr optionType` option refuses it, before any key is
# placed: placing the keys pushes every module down, and that read would re-enter the fixpoint (an infinite
# recursion, nixpkgs' own outcome once the type is a valid one). At the root and inside a nixpkgs `submoduleWith`.
{
  modulesShLib,
  ...
}:
let
  L = modulesShLib;
  mods = [
    {
      options.a = L.mkOption {
        type = L.types.int;
        default = 1;
      };
      options.g.x = L.mkOption { default = 0; };
    }
    {
      _file = "freeform-module";
      _module.freeformType = 42;
    }
    (
      { config, ... }:
      {
        g = L.mkMerge [ (L.optionalAttrs (config.a == 1) { x = 1; }) ];
      }
    )
  ];
  refused = path: {
    type = "ThrownError";
    # the sentence is the stock freeform check's own (`stock-freeform-check.nix`); this cell owns only that it is reached
    msg = "^gen-merge: [Aa] definition for option `${path}' is not of type `null or optionType'\\. (TypeError: )?Definition values:\n- In `freeform-module': 42$";
  };
in
{
  flake.testsError.freeform-type-not-a-type = {
    test-at-the-stock-root-it-is-refused-before-the-keys-are-placed = {
      expr = (L.evalModules { modules = mods; }).config.g.x;
      expectedError = refused "_module.freeformType";
    };
    test-in-a-stock-submodule-it-names-the-submodule-path = {
      expr =
        (L.evalModules {
          modules = [
            {
              options.sub = L.mkOption {
                type = L.types.submoduleWith { modules = mods; };
                default = { };
              };
            }
          ];
        }).config.sub.g.x;
      expectedError = refused "sub._module.freeformType";
    };
  };
}
