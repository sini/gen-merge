# THE STAGED PASSES FIND A PENDING DECLARATION NESTED UNDER A GROUP THAT RESOLVES. Each request declares its pending node
# at `g.p`, beside a resolved sibling `g.r`, so the guard's pending walk (`stagedDeclarations`' `pendingIn`,
# `lib/modules.nix`) must descend into group `g` to find `p`; a walk that skips the group finds no pending node and the
# guard refuses ("the declaration guard's spine did not resolve, and no declaration node is unresolved"). Each cell is
# one request on the replacement bar's bridge (`modules-sh-lib.nix`), its value against nixpkgs' own `evalModules`.
# The refusing twins are `../tests-error/staged-nested-pending.nix`. Each seed below reds every cell here and there:
#   skip-every-group  the walk skips every group whose node is not a leaf (`|| true` for the whole-subtree test)
#   last-child        the whole-subtree test reads only a group's last node, so `g` passes on `g.r` alone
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
  utilsDef = {
    _module.args.utils = {
      t = N.types.str;
    };
  };
  utils2Def =
    { utils, ... }:
    {
      _module.args.utils2 = {
        inherit (utils) t;
      };
    };
  scenes = engine: {
    # a nixpkgs-typed `g.p` whose record reads `pkgs`, and a `pkgs` reading an ordinary option's `isDefined`
    nested-nixpkgs-declaration-reading-pkgs = [
      z
      (
        { pkgs, ... }:
        {
          options.g = {
            p =
              N.mkOption {
                type = N.types.str;
                default = "x";
              }
              // N.optionalAttrs pkgs.flag { description = "d"; };
            inherit r;
          };
        }
      )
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
    # an engine-typed `g.p` whose record reads `utils2`, an argument defined from `utils` at value level
    nested-declaration-reading-a-transitive-argument = [
      z
      (
        { utils2, ... }:
        {
          options.g = {
            p =
              engine.mkOption {
                type = engine.types.str;
                default = "x";
              }
              // N.optionalAttrs (utils2.t != null) { };
            inherit r;
          };
        }
      )
      utilsDef
      utils2Def
    ];
  };
  read =
    ev: engine: mods:
    let
      c = (ev { modules = mods; }).config;
      v = {
        inherit (c.g) p r;
        inherit (c) z;
      };
    in
    builtins.deepSeq v v;
in
{
  flake.tests.staged-nested-pending = N.mapAttrs' (
    n: mods:
    N.nameValuePair "test-${n}" {
      expr = read modulesShLib.evalModules gm mods;
      expected = read N.evalModules N (scenes N).${n};
    }
  ) (scenes gm);
}
