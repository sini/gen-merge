# The accepted half of `tests-error/definition-values.nix`, and the choice no printed value may reach: a
# union reads a member's `headError` to pick its member, on a path that may serve, so a definition that
# aborts when printed is never printed there.
{
  genMerge,
  lib,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  n = nixpkgsLib.types;
  cases = import ./_fixtures/definition-values.nix {
    inherit gm;
    nl = nixpkgsLib;
  };
  read =
    type: values:
    (gm.evalModuleTree { } (
      [ { options.o = gm.mkOption { inherit type; }; } ] ++ map (v: { config.o = v; }) values
    )).config.o;
  whole = nixpkgsLib.mkOptionType {
    name = "whole";
    merge = _: _: "whole";
  };
  # each definition passes the inner union alone and the two together do not, so the choice moves on to `whole`
  unprintable = [
    { v = abort "printed"; }
    "s"
  ];
in
{
  flake.tests.definition-values =
    lib.mapAttrs' (name: c: {
      name = "test-${name}-accepted-twin-serves";
      value = {
        expr = read c.gen [ c.good ];
        expected = c.good;
      };
    }) cases
    // {
      test-a-union-choosing-past-a-member-never-prints-the-definitions = {
        expr = read (t.either (n.nullOr (t.either (t.attrsOf t.raw) t.str)) whole) unprintable;
        expected = "whole";
      };
      test-nixpkgs-union-choosing-past-a-member-never-prints-the-definitions = {
        expr =
          (nixpkgsLib.evalModules {
            modules = [
              {
                options.o = nixpkgsLib.mkOption {
                  type = n.either (n.nullOr (n.either (n.attrsOf n.raw) n.str)) whole;
                };
              }
            ]
            ++ map (v: { config.o = v; }) unprintable;
          }).config.o;
        expected = "whole";
      };
    };
}
