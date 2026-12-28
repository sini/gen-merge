# Error-plane cells for `homedAt.hold` `declaresNestingAt` stock-door elision (`tests/nesting-elide.nix`).
# Verifies every catchable refusal stays intact on both doors, including real `check` and `verify`
# rejections on root and depth-1 forms.
{
  genMerge,
  modulesShLib,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  nl = nixpkgsLib;
  np = nl.types;
  lib = modulesShLib;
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
  evStock =
    mods:
    let
      v = (lib.evalModules { modules = mods; }).config.o;
    in
    builtins.deepSeq v v;
  evStockTy =
    ty: val:
    evStock [
      (
        { lib, ... }:
        {
          options.o = lib.mkOption { type = ty; };
        }
      )
      { config.o = val; }
    ];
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
  fail = msg: expr: {
    inherit expr;
    expectedError = {
      type = "ThrownError";
      inherit msg;
    };
  };
in
{
  flake.testsError.nesting-elide = {
    # Stated `canNest` throwing on the stock door is still raised
    test-stated-cannest-throw-stock = fail "^CNT$" (
      evStockTy (np.nullOr (np.either (np.str // { canNest = throw "CNT"; }) np.int)) "a"
    );
    # Native door (`evalModuleTree`) keeps `declaresNestingAt` intact: invalid marker & offer refusals fire
    test-native-declares-nesting-true-refused = fail "states `declaresNesting' as `true'" (
      evNative (np.nullOr (np.either (np.str // { declaresNesting = true; }) np.int)) "a"
    );
    test-native-payload-offered-nesting-refused = fail "offers a type declaring a gen nesting type" (
      evNative (np.nullOr (
        np.either (
          nl.removeAttrs np.str [ "getSubModules" ]
          // {
            functor = {
              name = "x";
              payload = {
                elemType = sub;
              };
            };
          }
        ) np.int
      )) "a"
    );
    # `//` copies: disagreeing payload, disagreeing nestedTypes, ad-hoc check, child verify
    test-copy-functor-disagree-refused =
      fail "states its element in a carrying spelling and offers a different one"
        (
          evStockTy (
            np.nullOr (np.either np.int np.str)
            // {
              nestedTypes.elemType = np.str;
            }
          ) "a"
        );
    test-copy-nested-types-disagree-refused =
      fail "states its members in a carrying spelling and offers a different one"
        (
          evStockTy (np.nullOr (
            np.either np.int np.str
            // {
              nestedTypes = {
                left = npSub;
                right = np.str;
              };
            }
          )) "a"
        );
    test-copy-check-adhoc-refused = fail "ad-hoc `type // \\{ check = \\.\\.\\.; \\}' override" (
      evStockTy (np.nullOr (np.either np.int np.str) // { check = _: true; }) "a"
    );
    test-copy-verify-child-refused = fail "no single `either' member accepts" (
      evStockTy (np.nullOr (np.either owed np.str)) 0
    );
    # Redeclaration N = 3 with `addCheck` meet refuses bad value
    test-redecl-3-addcheck-refused = fail "is not of type" (evStock [
      (
        { lib, ... }:
        {
          options.o = lib.mkOption { type = np.nullOr (np.either np.int np.str); };
        }
      )
      (
        { lib, ... }:
        {
          options.o = lib.mkOption { type = np.nullOr (np.either np.int nonBadStr); };
        }
      )
      (
        { lib, ... }:
        {
          options.o = lib.mkOption { type = np.nullOr (np.either np.int np.str); };
        }
      )
      { config.o = "bad"; }
    ]);
    # Root and depth-1 forms with real `check` or door-copy `verify` still refuse bad values
    test-root-declares-nesting-addcheck-refused = fail "is not of type" (
      evStockTy (np.nullOr (np.either np.int nonBadStr) // { declaresNesting = true; }) "bad"
    );
    test-root-declares-nesting-verify-refused = fail "no single `either' member accepts" (
      evStockTy (np.nullOr (np.either owed np.str) // { declaresNesting = true; }) 0
    );
    test-depth1-declares-nesting-addcheck-refused = fail "is not of type" (
      evStockTy (np.nullOr (nonBadStr // { declaresNesting = true; })) "bad"
    );
    test-depth1-declares-nesting-verify-refused = fail "no-zero" (
      evStockTy (np.nullOr (owed // { declaresNesting = true; })) 0
    );
  };
}
