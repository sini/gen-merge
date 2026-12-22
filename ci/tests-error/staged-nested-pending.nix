# The refusing twins of `../tests/staged-nested-pending.nix`, on the native surface (`evalModuleTree`); through
# nixpkgs' `lib.evalModules` (the seam) the same sets take nixpkgs' own outcome (`../tests/staged-stock-surface.nix`): the pending declaration sits at `g.p` beside a resolved
# `g.r`, and the staged passes must find it under group `g` to raise its own refusal. A walk that skips the group
# raises the guard's "no declaration node is unresolved" instead, under both seeds named there (skip-every-group,
# last-child).
{
  modulesShLib,
  nixpkgsLib,
  genMergeWithLib,
  ...
}:
let
  N = nixpkgsLib;
  gm = genMergeWithLib modulesShLib;
  z = {
    options.z = N.mkOption {
      type = N.types.int;
      default = 0;
    };
  };
  r = N.mkOption {
    type = N.types.int;
    default = 1;
  };
  # a gen-typed `g.p` whose presence reads `pkgs.flag`
  pGen =
    { pkgs, ... }:
    {
      options.g = {
        p =
          gm.mkOption {
            type = gm.types.str;
            default = "x";
          }
          // N.optionalAttrs pkgs.flag { description = "d"; };
        inherit r;
      };
    };
  read =
    mods:
    let
      c = (gm.evalModuleTree { } mods).config;
    in
    builtins.deepSeq {
      inherit (c.g) p r;
      inherit (c) z;
    } null;
in
{
  flake.testsError.staged-nested-pending = {
    # `pkgs.flag` reads `g.p`'s value: a cycle through the nested declaration
    test-a-nested-gen-declaration-on-a-cycle-refuses = {
      expr = read [
        z
        pGen
        (
          { config, ... }:
          {
            _module.args.pkgs = {
              flag = config.g.p == "x";
              t = N.types.str;
            };
          }
        )
      ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a module read `config' while its own declarations were being folded.*";
      };
    };
    # `pkgs.flag` reads an ordinary option's `isDefined`, which a gen record does not answer
    test-a-nested-gen-declaration-reading-isDefined-refuses = {
      expr = read [
        z
        pGen
        (
          { options, ... }:
          {
            _module.args.pkgs = {
              flag = options.z.isDefined;
              t = N.types.str;
            };
          }
        )
      ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a gen option record does not answer `isDefined'.*";
      };
    };
    # `g.p`'s record reads `L`, and `L`'s definition reads `g.p`'s value
    test-a-nested-declaration-reading-its-own-value-refuses = {
      expr = read [
        z
        {
          options.L = N.mkOption {
            type = N.types.bool;
            default = false;
          };
        }
        ({ config, ... }: { config.L = config.g.p == "x"; })
        (
          { config, ... }:
          {
            options.g = {
              p =
                N.mkOption {
                  type = N.types.str;
                  default = "x";
                }
                // N.optionalAttrs config.L { description = "p"; };
              inherit r;
            };
          }
        )
      ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a module read `config' while its own declarations were being folded.*";
      };
    };
  };
}
