# A non-attrset config under a property publishes no `_module.args` from the view fold's slice (it wins a merge first,
# as `mergeConfigAttrs` lets it), and the value path refuses it by name, as before the slice
# (`../tests/view-fold-publication.nix` holds the published cells).
{
  modulesShLib,
  nixpkgsLib,
  genMergeWithLib,
  ...
}:
let
  N = nixpkgsLib;
  gm = genMergeWithLib modulesShLib;
in
{
  flake.testsError.view-fold-publication = {
    test-a-non-attrset-config-under-mkIf-is-refused-by-name = {
      expr =
        let
          c =
            (modulesShLib.evalModules {
              modules = [
                {
                  options.z = gm.mkOption {
                    type = gm.types.int;
                    default = 0;
                  };
                }
                (
                  { helper, ... }:
                  {
                    options.p =
                      gm.mkOption {
                        type = gm.types.str;
                        default = builtins.head (builtins.attrNames helper);
                      }
                      // N.optionalAttrs (helper != { }) { };
                  }
                )
                {
                  _module.args.helper = {
                    x = "x";
                  };
                }
                { config = N.mkIf true true; }
              ];
            }).config;
        in
        builtins.deepSeq { inherit (c) p z; } null;
      expectedError = {
        type = "ThrownError";
        msg = "defines its configuration as a value of type `bool', not an attribute set";
      };
    };
  };
}
