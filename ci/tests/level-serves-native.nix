# THE RESOLUTION LEVEL'S VALUE PIN, on the native surface (`ctrl2`). A nixpkgs-typed declaration whose own type
# reads `pkgs` is left pending by the staged passes, and the root's `pkgs` reads another option's `isDefined`, so
# no cycle closes: the resolution level serves the declaration, and the evaluation answers nixpkgs' value. A value
# pin: its red is any move off that value, a refusal included (the level no longer serving the node). The set is
# pinned at the root and as the interior of a gen `types.submodule`, so a change confined to nested evaluations
# is red too. The refusing twins of this set (`gctrl`, `gcyc`) are `../tests-error/staged-nested-witness.nix`'s;
# on the nixpkgs-compatible surface the same set takes nixpkgs' own fold and runs no level at all.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  N = nixpkgsLib;
  gm = genMerge;
  ctrl2 = [
    {
      options.z = N.mkOption {
        type = N.types.int;
        default = 0;
      };
    }
    (
      { pkgs, ... }:
      {
        options.p =
          N.mkOption {
            type = pkgs.t;
            default = "x";
          }
          // N.optionalAttrs (pkgs.t != null) { };
      }
    )
    (
      { options, ... }:
      {
        _module.args.pkgs = if options.z.isDefined then { t = N.types.str; } else { t = N.types.str; };
      }
    )
  ];
  # the declaration's value under `tryEval`, so a refusal reads as a red cell, never a crashed suite
  read =
    c:
    builtins.tryEval (
      builtins.deepSeq {
        inherit (c) p z;
      } { inherit (c) p z; }
    );
  served = {
    success = true;
    value = {
      p = "x";
      z = 0;
    };
  };
in
{
  flake.tests.level-serves-native = {
    test-the-level-serves-nixpkgs-value-at-the-root = {
      expr = read (gm.evalModuleTree { } ctrl2).config;
      expected = served;
    };
    test-the-level-serves-nixpkgs-value-nested = {
      expr =
        read
          (gm.evalModuleTree { } [
            {
              options.sub = gm.mkOption {
                type = gm.types.submodule { imports = ctrl2; };
                default = { };
              };
            }
          ]).config.sub;
      expected = served;
    };
    # the anchor: `served` is nixpkgs' own value for the set
    test-nixpkgs-serves-the-same-value = {
      expr = read (N.evalModules { modules = ctrl2; }).config;
      expected = served;
    };
  };
}
