# Eliding `declaresNestingAt` in `homedAt.hold` on the stock door when `r != null && unstated.success`
# (`lib/interface.nix`, `homedAt`).
#
# Own file so shared-file cost pins do not move. Holds:
#   - RED-1 (`unstated.success` removed): stated `canNest = false` keeps the open fold over a native element and the threaded fold over a foreign one;
#   - RED-2 (always skip): unrecognised `uniq sub` (`r == null`) still takes the open fold;
#   - catchable `declaresNesting` (`true`, `throw`), `//` copies, submodules under `either`/`nullOr`,
#     cyclic `types.json`/TOML, fuel-limit chains, N = 2/3/4 redeclarations, check/verify preservation
#     on root & depth-1 forms, and native-door parity.
# Uncatchable `abort`/infinite-recursion moves live in `tests-process-nesting-elide.nix` (isolated processes).
{
  genMerge,
  interface,
  modulesShLib,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  nl = nixpkgsLib;
  np = nl.types;
  lib = modulesShLib;
  stockDoor = {
    __toString = _: "evalModuleTree";
    stock = true;
  };
  sub = gm.types.submodule {
    options.x = gm.mkOption {
      type = gm.types.int;
      default = 1;
    };
  };
  npSub = np.submodule {
    options.x = nl.mkOption {
      type = np.int;
      default = 1;
    };
  };
  owed = gm.types.int // {
    verify = v: if v == 0 then "no-zero" else null;
  };
  nonBadStr = np.addCheck np.str (s: s != "bad");
  npDeep = k: x: if k <= 0 then x else np.listOf (npDeep (k - 1) x);
  json =
    let
      v = np.nullOr (
        np.oneOf [
          np.bool
          np.int
          np.str
          (np.attrsOf v)
          (np.listOf v)
        ]
      );
    in
    v;
  toml =
    let
      v = np.oneOf [
        np.bool
        np.int
        np.float
        np.str
        (np.attrsOf v)
        (np.listOf v)
      ];
    in
    v;
  evGen =
    mods:
    let
      v = (lib.evalModules { modules = mods; }).config.o;
    in
    builtins.deepSeq v v;
  evStk =
    mods:
    let
      v = (nl.evalModules { modules = mods; }).config.o;
    in
    builtins.deepSeq v v;
  evBoth =
    ty: val:
    let
      mods = [
        (
          { lib, ... }:
          {
            options.o = lib.mkOption { type = ty; };
          }
        )
        { config.o = val; }
      ];
    in
    {
      gen = evGen mods;
      stk = evStk mods;
    };
  evNative =
    ty: val:
    let
      v =
        (gm.evalModuleTree { } [
          { options.o = gm.mkOption { type = ty; }; }
          { config.o = val; }
        ]).config.o;
    in
    builtins.deepSeq v v;
in
{
  flake.tests.nesting-elide = {
    # RED-1: removing `unstated.success` skips `declaresNestingAt` on stated `canNest = false` and drops the open fold
    test-red1-stated-cannest-false-listof-keeps-the-open-fold = {
      expr =
        (interface.homedAt stockDoor [ "o" ] (
          np.listOf sub
          // {
            canNest = false;
            getSubModules = null;
          }
        ))
          ? __openForeign;
      expected = true;
    };
    test-red1-stated-cannest-false-nullor-listof-threads = {
      expr =
        (interface.homedAt stockDoor [ "o" ] (
          np.nullOr (
            np.listOf sub
            // {
              canNest = false;
              getSubModules = null;
            }
          )
        ))
          ? __threadedForeign;
      expected = true;
    };
    # RED-2: always skipping `declaresNestingAt` in hold drops the open fold on unrecognised `r == null` containers
    test-red2-unrecognised-uniq-sub-keeps-the-open-fold = {
      expr = (interface.homedAt stockDoor [ "o" ] (np.uniq sub)) ? __openForeign;
      expected = true;
    };
    # Stated `canNest` values on the stock door
    test-stated-cannest-variants-stock = {
      expr = {
        falseUniqSub = evGen [
          (
            { lib, ... }:
            {
              options.o = lib.mkOption {
                type = np.nullOr (np.either (np.uniq sub // { canNest = false; }) np.int);
              };
            }
          )
          { config.o = 5; }
        ];
        trueStr = evBoth (np.nullOr (np.either (np.str // { canNest = true; }) np.int)) "a";
      };
      expected = {
        falseUniqSub = 5;
        trueStr = {
          gen = "a";
          stk = "a";
        };
      };
    };
    # Catchable `declaresNesting` values on the stock door already serve as stock does
    test-stated-declares-nesting-catchable-stock = {
      expr = {
        trueChild = evBoth (np.nullOr (np.either (np.str // { declaresNesting = true; }) np.int)) "a";
        throwChild = evBoth (np.nullOr (
          np.either (np.str // { declaresNesting = throw "DN-THROW"; }) np.int
        )) "a";
      };
      expected = {
        trueChild = {
          gen = "a";
          stk = "a";
        };
        throwChild = {
          gen = "a";
          stk = "a";
        };
      };
    };
    # `//` copies: merge override, child verify acceptance, plain composite parity
    test-copies-serve-equal-stock = {
      expr = {
        mergeOverride = evBoth (
          np.nullOr (np.either np.int np.str) // { merge = _loc: _defs: "CUSTOM"; }
        ) "a";
        verifyAccept = evGen [
          (
            { lib, ... }:
            {
              options.o = lib.mkOption { type = np.nullOr (np.either owed np.str); };
            }
          )
          { config.o = 5; }
        ];
        plainComposite = evBoth (np.nullOr (np.either np.int np.str)) "a";
      };
      expected = {
        mergeOverride = {
          gen = "CUSTOM";
          stk = "CUSTOM";
        };
        verifyAccept = 5;
        plainComposite = {
          gen = "a";
          stk = "a";
        };
      };
    };
    # Submodules under `either` and under `nullOr` (stock and gen submodules)
    test-submodules-under-either-and-nullor = {
      expr = {
        npSubEither = evBoth (np.nullOr (np.either npSub np.str)) { x = 2; };
        npSubNullOr = evBoth (np.nullOr npSub) { x = 2; };
        genSubEither = evGen [
          (
            { lib, ... }:
            {
              options.o = lib.mkOption { type = np.nullOr (np.either sub np.str); };
            }
          )
          {
            config.o = {
              x = 2;
            };
          }
        ];
        genSubNullOr = evGen [
          (
            { lib, ... }:
            {
              options.o = lib.mkOption { type = np.nullOr sub; };
            }
          )
          {
            config.o = {
              x = 2;
            };
          }
        ];
      };
      expected = {
        npSubEither = {
          gen = {
            x = 2;
          };
          stk = {
            x = 2;
          };
        };
        npSubNullOr = {
          gen = {
            x = 2;
          };
          stk = {
            x = 2;
          };
        };
        genSubEither = {
          x = 2;
        };
        genSubNullOr = {
          x = 2;
        };
      };
    };
    # Cyclic types (`types.json` and TOML)
    test-cyclic-json-and-toml = {
      expr = {
        jsonVal = evBoth json {
          a = [
            1
            "x"
            null
          ];
        };
        tomlVal = evBoth (np.nullOr toml) {
          a = [
            1
            "x"
          ];
        };
      };
      expected = {
        jsonVal = {
          gen = {
            a = [
              1
              "x"
              null
            ];
          };
          stk = {
            a = [
              1
              "x"
              null
            ];
          };
        };
        tomlVal = {
          gen = {
            a = [
              1
              "x"
            ];
          };
          stk = {
            a = [
              1
              "x"
            ];
          };
        };
      };
    };
    # Chains straddling `importedTypeWalkFuel` (32)
    test-fuel-limit-depths = {
      expr = {
        d30 = evBoth (npDeep 30 np.str) [ ];
        d31 = evBoth (npDeep 31 np.str) [ ];
        d32 = evBoth (npDeep 32 np.str) [ ];
        d33 = evBoth (npDeep 33 np.str) [ ];
      };
      expected = {
        d30 = {
          gen = [ ];
          stk = [ ];
        };
        d31 = {
          gen = [ ];
          stk = [ ];
        };
        d32 = {
          gen = [ ];
          stk = [ ];
        };
        d33 = {
          gen = [ ];
          stk = [ ];
        };
      };
    };
    # N = 2, 3 and 4 declarations (including `addCheck` meet)
    test-redeclarations-n2-n3-n4 = {
      expr =
        let
          d =
            ty:
            (
              { lib, ... }:
              {
                options.o = lib.mkOption { type = ty; };
              }
            );
          baseTy = np.nullOr (np.either np.int np.str);
          chkTy = np.nullOr (np.either np.int nonBadStr);
        in
        {
          n2 = {
            gen = evGen [
              (d baseTy)
              (d baseTy)
              { config.o = "a"; }
            ];
            stk = evStk [
              (d baseTy)
              (d baseTy)
              { config.o = "a"; }
            ];
          };
          n3 = {
            gen = evGen [
              (d baseTy)
              (d chkTy)
              (d baseTy)
              { config.o = "ok"; }
            ];
            stk = evStk [
              (d baseTy)
              (d chkTy)
              (d baseTy)
              { config.o = "ok"; }
            ];
          };
          n4 = {
            gen = evGen [
              (d baseTy)
              (d baseTy)
              (d baseTy)
              (d baseTy)
              { config.o = 42; }
            ];
            stk = evStk [
              (d baseTy)
              (d baseTy)
              (d baseTy)
              (d baseTy)
              { config.o = 42; }
            ];
          };
        };
      expected = {
        n2 = {
          gen = "a";
          stk = "a";
        };
        n3 = {
          gen = "ok";
          stk = "ok";
        };
        n4 = {
          gen = 42;
          stk = 42;
        };
      };
    };
    # Root and depth-1 forms with real `check` / `verify` accept good values (refusal twins in tests-error)
    test-root-and-depth1-check-accept = {
      expr = {
        rootCheck = evBoth (np.nullOr (np.either np.int nonBadStr) // { declaresNesting = true; }) "ok";
        rootVerify = evGen [
          (
            { lib, ... }:
            {
              options.o = lib.mkOption {
                type = np.nullOr (np.either owed np.str) // {
                  declaresNesting = true;
                };
              };
            }
          )
          { config.o = 5; }
        ];
        depth1Check = evBoth (np.nullOr (nonBadStr // { declaresNesting = true; })) "ok";
        depth1Verify = evGen [
          (
            { lib, ... }:
            {
              options.o = lib.mkOption {
                type = np.nullOr (owed // { declaresNesting = true; });
              };
            }
          )
          { config.o = 5; }
        ];
      };
      expected = {
        rootCheck = {
          gen = "ok";
          stk = "ok";
        };
        rootVerify = 5;
        depth1Check = {
          gen = "ok";
          stk = "ok";
        };
        depth1Verify = 5;
      };
    };
    # Native door serves plain depth-2 composite
    test-native-door-serves-plain-composite = {
      expr = evNative (np.nullOr (np.either np.str np.int)) "a";
      expected = "a";
    };
  };
}
