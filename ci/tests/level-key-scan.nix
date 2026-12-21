# A RESOLUTION LEVEL READS ITS KEYS AS THE GROUPING WOULD SERVE THEM. In a level's evaluation (`knot.level`,
# `lib/modules.nix`) `mergeTree`'s `subDefs k` scans `pushed` in order for key k instead of reading `defsByKey`.
# Each scene declares a pending node `g` from a module argument `other` that reads config, so level 1 re-evaluates
# the modules and reads those keys through its own walk before the root serves `g`. `other.ok` compares the level's
# reading with the stock one, and `g`'s declaration throws where they differ, so a level that read differently
# leaves `g` unresolved and the cell reads the refusal instead of the value. Each value is against nixpkgs'
# own `evalModules` over the same modules, read the same way. The refusing twin is `../tests-error/level-key-scan.nix`.
# Each seed below reds its cell:
#   reversed-scan  the scan runs over `reverse pushed`        (order)
#   forced-defs    the scan `deepSeq`s each entry's definitions (absent key beside a throwing condition)
{
  modulesShLib,
  nixpkgsLib,
  ...
}:
let
  N = nixpkgsLib;
  scenes = lib: {
    # a key behind mkMerge and mkOverride at equal priority, at the root (`xs`) and below it (`grp.ys`)
    order = {
      ok =
        c:
        c.xs == [
          "e"
          "c"
          "d"
          "a"
          "b"
        ]
        &&
          c.grp.ys == [
            "e"
            "c"
            "d"
            "a"
            "b"
          ];
      mods = [
        {
          config = lib.mkMerge [
            {
              xs = [ "a" ];
              grp.ys = [ "a" ];
            }
            (lib.mkOverride 100 {
              xs = [ "b" ];
              grp.ys = [ "b" ];
            })
          ];
        }
        {
          config = lib.mkIf true (
            lib.mkMerge [
              { xs = [ "c" ]; }
              (lib.mkOverride 100 { xs = [ "d" ]; })
              {
                grp = lib.mkMerge [
                  { ys = [ "c" ]; }
                  (lib.mkOverride 100 { ys = [ "d" ]; })
                ];
              }
            ]
          );
        }
        {
          config.xs = [ "e" ];
          config.grp.ys = [ "e" ];
        }
      ];
      read = c: {
        inherit (c) xs;
        inherit (c.grp) ys;
      };
    };
    # a key no module defines, beside a sibling whose mkIf condition throws, at the root and below it; the sibling
    # itself is read under tryEval, so its throw stays catchable at its own read
    absent-beside-a-throwing-condition = {
      ok = c: c.absent == 42 && c.q == 3 && c.grp.m == 0;
      mods = [
        {
          config = lib.mkMerge [
            (lib.mkIf (throw "the condition was forced") { p = 1; })
            { q = 3; }
          ];
        }
        { config.grp = lib.mkIf (throw "the group's condition was forced") { ys = [ "x" ]; }; }
      ];
      read = c: {
        inherit (c) absent q;
        inherit (c.grp) m;
        p = (builtins.tryEval c.p).success;
      };
    };
  };
  decls = lib: {
    options = {
      xs = lib.mkOption {
        type = lib.types.listOf lib.types.str;
        default = [ ];
      };
      absent = lib.mkOption {
        type = lib.types.int;
        default = 42;
      };
      p = lib.mkOption {
        type = lib.types.int;
        default = 0;
      };
      q = lib.mkOption {
        type = lib.types.int;
        default = 0;
      };
      grp.ys = lib.mkOption {
        type = lib.types.listOf lib.types.str;
        default = [ ];
      };
      grp.m = lib.mkOption {
        type = lib.types.int;
        default = 0;
      };
    };
  };
  gated =
    lib:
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
    };
  read =
    lib: s:
    let
      ev = lib.evalModules {
        modules = [
          (decls lib)
          (gated lib)
          ({ config, ... }: { _module.args.other.ok = s.ok config; })
        ]
        ++ s.mods;
      };
      v = {
        g = builtins.attrNames ev.options.g;
        value = s.read ev.config;
      };
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    # tagged, so a refusal reads as a red cell rather than crashing the batch
    if r.success then
      {
        tag = "value";
        v = r.value;
      }
    else
      { tag = "refused"; };
in
{
  flake.tests.level-key-scan = N.mapAttrs' (
    n: s:
    N.nameValuePair "test-${n}" {
      expr = read modulesShLib s;
      expected = read N (scenes N).${n};
    }
  ) (scenes modulesShLib);
}
