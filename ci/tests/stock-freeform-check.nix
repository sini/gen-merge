# The stock-surface `_module.freeformType` check's admissions (refusals: `../tests-error/stock-freeform-check.nix`):
# an instance with no freeform type, and a valid one used and unused, evaluate as before. The native door keeps
# the lazy reading: a freeform type that is not one is refused only when a key needs it.
{ modulesShLib, genMerge, ... }:
let
  L = modulesShLib;
  gm = genMerge;
  ok = r: (builtins.tryEval (builtins.deepSeq r r)).success;
  base = lib: {
    options.users = lib.mkOption {
      type = lib.types.attrsOf (
        lib.types.submodule {
          options.home = lib.mkOption {
            type = lib.types.str;
            default = "/h";
          };
        }
      );
      default = { };
    };
  };
  stock =
    m:
    (L.evalModules {
      modules = [
        (base L)
        m
      ];
    }).config.users;
  native =
    m:
    (gm.evalModuleTree { } [
      (base gm)
      m
    ]).config.users;
in
{
  flake.tests.stock-freeform-check = {
    test-a-default-instance-serves = {
      expr = stock { users.tux.home = "/x"; };
      expected.tux.home = "/x";
    };
    test-a-valid-freeform-type-in-an-unused-instance-serves = {
      expr = stock { users.tux._module.freeformType = L.types.attrsOf L.types.int; };
      expected.tux.home = "/h";
    };
    test-a-valid-freeform-type-absorbs-a-key = {
      expr = stock {
        users.tux = {
          _module.freeformType = L.types.attrsOf L.types.int;
          extra = 1;
        };
      };
      expected.tux = {
        home = "/h";
        extra = 1;
      };
    };
    test-the-native-door-reads-an-unused-freeform-type-lazily = {
      expr = ok (native {
        users.tux._module.freeformType = gm.types.attrsOf;
      });
      expected = true;
    };
    test-the-native-door-refuses-it-once-a-key-needs-it = {
      expr = ok (native {
        users.tux = {
          _module.freeformType = gm.types.attrsOf;
          extra = 1;
        };
      });
      expected = false;
    };
  };
}
