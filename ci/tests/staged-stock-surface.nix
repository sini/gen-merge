# THE STAGED WITNESSES ON THE NIXPKGS-COMPATIBLE SURFACE, the ones nixpkgs SERVES. The module sets the
# native surface refuses by name (`../tests-error/staged-nested-witness.nix`, `../tests-error/staged-nested-pending.nix`)
# evaluated through nixpkgs' `lib.evalModules` (the seam, `modulesShLib`), at the root and as the interior of a
# nixpkgs `types.submoduleWith` option: a nixpkgs construction, so nixpkgs' contract, which serves each of these
# (the read is `deepSeq`'s `null`). The sets nixpkgs aborts on (`infinite recursion encountered`) are not suite
# cells: an abort is a process verdict.
{
  genMerge,
  modulesShLib,
  nixpkgsLib,
  genMergeWithLib,
  ...
}:
let
  L = modulesShLib;
  N = nixpkgsLib;
  sets = import ./_fixtures/staged-nested-sets.nix {
    inherit L;
    gm = genMerge;
  };
  read = c: builtins.deepSeq { inherit (c) p z; } null;
  root = mods: read (L.evalModules { modules = mods; }).config;
  nested =
    mods:
    read
      (L.evalModules {
        modules = [
          {
            options.sub = L.mkOption {
              type = L.types.submoduleWith { modules = mods; };
              default = { };
            };
          }
        ];
      }).config.sub;
  served = [
    "alctrlg"
    "catchdeclg"
    "catchdeclgctl"
    "gcycdis"
    "gctrl"
  ];
  gm = genMergeWithLib modulesShLib;
  # `staged-nested-pending`'s isDefined twin: `pkgs.flag` reads an ordinary option's `isDefined`
  pendingIsDefined = [
    {
      options.z = N.mkOption {
        type = N.types.int;
        default = 0;
      };
    }
    (
      { pkgs, ... }:
      {
        options.g = {
          p =
            gm.mkOption {
              type = gm.types.str;
              default = "x";
            }
            // N.optionalAttrs pkgs.flag { description = "d"; };
          r = N.mkOption {
            type = N.types.int;
            default = 1;
          };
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
in
{
  flake.tests.staged-stock-surface =
    builtins.listToAttrs (
      builtins.concatMap (n: [
        {
          name = "test-${n}-is-served-at-the-root";
          value = {
            expr = root sets.${n};
            expected = null;
          };
        }
        {
          name = "test-${n}-is-served-nested";
          value = {
            expr = nested sets.${n};
            expected = null;
          };
        }
      ]) served
    )
    // {
      test-a-nested-gen-declaration-reading-isDefined-is-served = {
        expr =
          let
            c = (L.evalModules { modules = pendingIsDefined; }).config;
          in
          builtins.deepSeq {
            inherit (c.g) p r;
            inherit (c) z;
          } null;
        expected = null;
      };
    };
}
