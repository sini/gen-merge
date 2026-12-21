# The refusing twin of `../tests/level-key-scan.nix`: a definition that is not an attribute set where a group is
# declared, which only a resolution level meets first. `grp` is `mkIf true 5` exactly where `config.g`, the pending
# node, cannot be read, so the level's walk meets it while `g` is still undecided, and its scan of `pushed` must
# refuse it by name as `defsByKey` does. A scan that dropped the refusal (seed: the non-attrset arm yields `[ ]`)
# lets the level read `grp.ys` as `[ ]`, decide `g` on that reading, and the evaluation then recurses
# through `config.g` instead of refusing.
{
  modulesShLib,
  ...
}:
let
  lib = modulesShLib;
in
{
  flake.testsError.level-key-scan = {
    test-a-group-defined-as-a-non-attrset-refuses-in-the-level = {
      expr =
        let
          ev = lib.evalModules {
            modules = [
              {
                options.grp.ys = lib.mkOption {
                  type = lib.types.listOf lib.types.str;
                  default = [ ];
                };
              }
              (
                { other, ... }:
                {
                  options.g =
                    if other.ok then
                      {
                        a = lib.mkOption {
                          type = lib.types.int;
                          default = 1;
                        };
                      }
                    else
                      throw "the level read a different value";
                }
              )
              ({ config, ... }: { _module.args.other.ok = config.grp.ys == [ ]; })
              (
                { config, ... }:
                {
                  config.grp =
                    if (builtins.tryEval (builtins.attrNames config.g)).success then { } else lib.mkIf true 5;
                }
              )
            ];
          };
        in
        builtins.attrNames ev.options.g;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: module `<unknown-file>' defines the option group `grp' as a value of type `int', not an attribute set of definitions.*";
      };
    };
  };
}
