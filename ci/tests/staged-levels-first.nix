# THE RESOLUTION LEVELS DECIDE FIRST, AND THE STAGED PASSES ONLY WHERE THE LEVELS DO NOT SERVE. Every node the guard's
# spine leaves unresolved goes to the levels, beside whether the staged passes admit it (`admitted`, forced lazily per
# node, `lib/modules.nix`'s `stagedDeclarations`). These are the cells a node the passes admit decides: served wherever
# it would be served had the passes run first. Each cell is one request on the replacement bar's bridge
# (`modules-sh-lib.nix`), its value against nixpkgs' own `evalModules`. The refusing twins are
# `../tests-error/staged-levels-first.nix`. Seeds:
#   admitted = false  (the passes never consulted)  reds the two gen-typed cells here
#   admitted = true   (every node admitted)         reds the gen-typed refusals there
{
  modulesShLib,
  nixpkgsLib,
  genMergeWithLib,
  ...
}:
let
  N = nixpkgsLib;
  gm = genMergeWithLib modulesShLib;
  pkgsOn = {
    config._module.args.pkgs = {
      on = true;
    };
  };
  # the flag `pkgs` is defined from, at value level
  flagged = [
    { options.flag = N.mkOption { default = true; }; }
    ({ config, ... }: { config._module.args.pkgs.on = config.flag; })
  ];
  strip = c: removeAttrs c [ "_module" ];
  scenes = engine: {
    # a nested group whose presence reads `pkgs`, a module argument modules define (HM chromium's shape)
    nixpkgs-group-reading-pkgs = [
      (
        { pkgs, ... }:
        {
          options.grp = {
            a = N.mkOption { default = 1; };
          }
          // N.optionalAttrs pkgs.on { b = N.mkOption { default = 2; }; };
        }
      )
      pkgsOn
    ];
    nixpkgs-group-reading-pkgs-defined-from-config = flagged ++ [
      (
        { pkgs, ... }:
        {
          options.grp = {
            a = N.mkOption { default = 1; };
          }
          // N.optionalAttrs pkgs.on { b = N.mkOption { default = 2; }; };
        }
      )
    ];
    # a gen-typed leaf whose record reads `pkgs`: the levels decide it gen-typed, and the passes admit it
    gen-leaf-reading-pkgs = [
      (
        { pkgs, ... }:
        {
          options.grp = {
            a = N.mkOption { default = 1; };
            b =
              engine.mkOption {
                type = engine.types.int;
                default = 2;
              }
              // N.optionalAttrs pkgs.on { };
          };
        }
      )
      pkgsOn
    ];
    # a pending group whose presence reads the declaration of a gen-typed leaf the passes admit
    group-reading-an-admitted-gen-leaf = [
      (
        { pkgs, ... }:
        {
          options.grp.b =
            engine.mkOption {
              type = engine.types.int;
              default = 2;
            }
            // N.optionalAttrs pkgs.on { };
        }
      )
      (
        { options, ... }:
        {
          options.grp2 = {
            a = N.mkOption { default = 1; };
          }
          // N.optionalAttrs (options.grp.b ? default) { c = N.mkOption { default = 3; }; };
        }
      )
      pkgsOn
    ];
  };
in
{
  flake.tests.staged-levels-first = N.mapAttrs' (
    n: mods:
    N.nameValuePair "test-${n}" {
      expr = strip (modulesShLib.evalModules { modules = mods; }).config;
      expected = strip (N.evalModules { modules = (scenes N).${n}; }).config;
    }
  ) (scenes gm);
}
