# FORCING INCLUSION: GEN FORCES NO FOREIGN METADATA THE STOCK EVALUATION OF THE SAME DECLARATIONS NEVER READS.
#
# nixpkgs' one-declaration read of an option forces its type's `getSubModules` (`fixupOptionType`) and the closures its
# merge calls; it reads a type's `functor` only from a second typed declaration (`mergeOptionDecls`' `typeMerge`). So
# the frontier walk asks a record's STATED structure (`nestedTypes`) whether a copy, a stock submodule or an `either`
# sits below it before it reads any functor, and the module-set reads ask nixpkgs' guard (`getSubModules`) before a
# payload. A copy reachable only through a foreign record's unread functor payload is ADR-0039 Not covered under that
# reading (Artemis, OQ5 = FI): its value is nixpkgs' twin's. A check DECLARED on the path (a `verify` on the record, a
# copy the record states, a gen door, a stock `addCheck`) is still enforced.
#
# The cells, at a stock `submodule` host's option [7] (a copy refuses 7), each beside nixpkgs' twin:
#   - the 18 shapes whose copy sits only in the payload: served, at nixpkgs' value;
#   - the same 18 with the check declared four ways: refused (the one served witness is `pll`'s, stated at the outer
#     element, whose value is a list the copy admits; stated at the rejecting depth it refuses);
#   - autorandr's transform type from nixos-26.11 (66c57d83, nixos/modules/services/misc/autorandr.nix:12-42, vendored
#     verbatim: its functor names `lib.types.elemTypeFunctor`, which the locked lib does not export): served with the
#     transform set and unset, and the no-profile control; a second typed declaration aborts as nixpkgs' does.
#
# RED, each by one plant over this change: the stated-structure gate dropped (`frontierAt` = main's walk) refuses the
# 18 and aborts autorandr; the module-set and offer guards reverted abort autorandr at a direct mount; the owed walk
# removed serves the stated witnesses; `replacesVerify` = false serves the record's own `verify`.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  gt = gm.types;
  lib = nixpkgsLib;
  np = lib.types;
  inherit (builtins) deepSeq tryEval mapAttrs;
  read =
    v:
    let
      o = tryEval (deepSeq v v);
    in
    if o.success then o.value else "REFUSED";
  has7 =
    v:
    v == 7
    || (builtins.isList v && builtins.any has7 v)
    || (builtins.isAttrs v && builtins.any has7 (builtins.attrValues v));
  copy = np.int // {
    verify = x: if x == 7 then "rejected by the copy" else null;
  };

  # nixos-26.11 autorandr.nix:12-42, verbatim
  matrixOf =
    n: m: elemType:
    lib.mkOptionType rec {
      name = "matrixOf";
      description = "${toString n}×${toString m} matrix of ${elemType.description}s";
      check =
        xss:
        let
          listOfSize = l: xs: lib.isList xs && lib.length xs == l;
        in
        listOfSize n xss && lib.all (xs: listOfSize m xs && lib.all elemType.check xs) xss;
      merge = lib.mergeOneOption;
      getSubOptions =
        prefix:
        elemType.getSubOptions (
          prefix
          ++ [
            "*"
            "*"
          ]
        );
      getSubModules = elemType.getSubModules;
      substSubModules = mod: matrixOf n m (elemType.substSubModules mod);
      functor = (
        lib.types.elemTypeFunctor "attrsWith" {
          inherit
            elemType
            name
            ;
        }
      );
    };
  transformType = np.nullOr (matrixOf 3 3 np.float);
  arm = transformType.nestedTypes.elemType;
  identity3 = [
    [
      1.0
      0.0
      0.0
    ]
    [
      0.0
      1.0
      0.0
    ]
    [
      0.0
      0.0
      1.0
    ]
  ];

  # the 18 shapes over an element `e`
  shapes =
    e:
    let
      lc = np.listOf e;
      over = x: x // { nestedTypes.elemType = np.int; };
      pcA = lib.mkOptionType {
        name = "matrixOf";
        inherit (arm) description;
        inherit (lc)
          check
          merge
          getSubOptions
          getSubModules
          substSubModules
          functor
          ;
      };
      pc0m = lc // {
        name = "matrixOf";
        nestedTypes = { };
      };
      ccr = lc // {
        name = "plantList";
      };
    in
    {
      pcr = lc // {
        name = "plantList";
        nestedTypes.elemType = np.int;
      };
      par = np.attrsOf e // {
        name = "plantAttrs";
        nestedTypes.elemType = np.int;
      };
      pnr = np.nullOr e // {
        name = "plantNull";
        nestedTypes.elemType = np.int;
      };
      pcm = lc // {
        name = "matrixOf";
        nestedTypes.elemType = np.int;
      };
      pc0r = lc // {
        name = "plantList";
        nestedTypes = { };
      };
      inherit pc0m pcA;
      pc0mX = removeAttrs pc0m [ "nestedTypes" ];
      pcAX = removeAttrs pcA [ "nestedTypes" ];
      ccrX = removeAttrs ccr [ "nestedTypes" ];
      pc = over lc;
      pcx = lc // {
        nestedTypes = {
          elemType = np.int;
          x = np.int;
        };
      };
      pc0 = lc // {
        nestedTypes = { };
      };
      pa = over (np.attrsOf e);
      pn = over (np.nullOr e);
      pu = over (np.uniq e);
      pll = np.listOf (over lc);
      pcs = lc // {
        name = "attrsOf";
        nestedTypes.elemType = np.int;
      };
    };
  value =
    s:
    {
      pa = {
        a = 7;
      };
      par = {
        a = 7;
      };
      pn = 7;
      pnr = 7;
      pu = 7;
      pll = [ [ 7 ] ];
    }
    .${s} or [ 7 ];
  # the shape's value at a stock submodule host's option, on gen's engine (gn) or nixpkgs' (np)
  atHost =
    eng: T: v:
    let
      mods = [
        {
          options.s = (if eng == "np" then lib.mkOption else gm.mkOption) {
            type = np.submodule { options.y = lib.mkOption { type = T; }; };
          };
        }
        { config.s.y = v; }
      ];
    in
    read (
      if eng == "np" then
        (lib.evalModules { modules = mods; }).config.s.y
      else
        (gm.evalModuleTree { } mods).config.s.y
    );
  variants = {
    raw = shapes copy;
    door = shapes (gt.defineType copy);
    ver = mapAttrs (
      _: T: T // { verify = v: if has7 v then "rejected by the declared check" else null; }
    ) (shapes copy);
    ck = mapAttrs (_: T: np.addCheck T (v: !(has7 v))) (shapes copy);
    # (a) the copy's stock `check` throws: stock runs it through the container's closures, so both engines refuse
    chk = shapes (copy // { check = _: throw "the copy's stock check ran"; });
    # (b) the copy's `check` admits (int's) and its `verify` throws when forced: stock never reads it, and gen must not
    tv = shapes (np.int // { verify = throw "a payload-only verify was forced"; });
    wit = mapAttrs (
      _: T:
      T
      // {
        nestedTypes = (T.nestedTypes or { }) // {
          elemType = copy;
        };
      }
    ) (shapes copy);
  };
  on = eng: variant: mapAttrs (s: T: atHost eng T (value s)) variants.${variant};
  refusedAll = mapAttrs (_: _: "REFUSED") (shapes copy);
  servedAll = mapAttrs (s: _: value s) (shapes copy);
  # one representative per mechanism beyond the stock-submodule host's frontier walk: a direct mount at a gen top
  # option (the module-set and offer guards), `either` and `oneOf` at the host (the frontier's either arm), and gen's own
  # `listOf` at the top (the carried-element chain); `pcA` (C3) and `pc` (C2) over the variant's element
  placed =
    eng: variant:
    let
      top =
        T: v:
        read (
          if eng == "np" then
            (lib.evalModules {
              modules = [
                { options.y = lib.mkOption { type = T; }; }
                { config.y = v; }
              ];
            }).config.y
          else
            (gm.evalModuleTree { } [
              { options.y = gm.mkOption { type = T; }; }
              { config.y = v; }
            ]).config.y
        );
      at = s: T: {
        top = top T [ 7 ];
        either = atHost eng (np.either np.str T) [ 7 ];
        oneOf = atHost eng (np.oneOf [
          np.str
          T
        ]) [ 7 ];
        list = top ((if eng == "np" then np else gt).listOf T) [ [ 7 ] ];
      };
    in
    {
      pcA = at "pcA" variants.${variant}.pcA;
      pc = at "pc" variants.${variant}.pc;
    };
  placedAll = x: {
    pcA = {
      top = x;
      either = x;
      oneOf = x;
      list = x;
    };
    pc = {
      top = x;
      either = x;
      oneOf = x;
      list = x;
    };
  };

  # the autorandr profile declarations (autorandr.nix's profileModule / configModule, the options the read reaches)
  autorandr =
    eng: profiles:
    let
      mk = if eng == "np" then lib.mkOption else gm.mkOption;
      configModule = np.submodule {
        options.enable = lib.mkOption {
          type = np.bool;
          default = true;
        };
        options.transform = lib.mkOption {
          type = transformType;
          default = null;
        };
      };
      profileModule = np.submodule {
        options.fingerprint = lib.mkOption {
          type = np.attrsOf np.str;
          default = { };
        };
        options.config = lib.mkOption {
          type = np.attrsOf configModule;
          default = { };
        };
      };
      mods = [
        {
          options.profiles = mk {
            type = np.attrsOf profileModule;
            default = { };
          };
        }
        { config.profiles = profiles; }
      ];
      cfg =
        if eng == "np" then
          (lib.evalModules { modules = mods; }).config
        else
          (gm.evalModuleTree { } mods).config;
    in
    read cfg.profiles;
  profileWith = cfg: {
    p = {
      fingerprint.DP1 = "00ffffffffffff00";
      config.DP1 = {
        enable = true;
      }
      // cfg;
    };
  };
  # a gen container carrying an element (no module set), its functor throwing, below a foreign record over a gen nesting
  # type at a gen top option: the threaded path never reads a carried record's functor
  carried =
    let
      X = gt.attrsOf (gt.submodule { options.a = gm.mkOption { type = gt.int; }; }) // {
        functor = throw "a carried record's functor was read";
      };
    in
    (gm.evalModuleTree { } [
      { options.y = gm.mkOption { type = np.uniq X; }; }
      { config.y.k.a = 1; }
    ]).config.y;
in
{
  flake.tests.foreign-forcing-inclusion = {
    # the precondition every autorandr cell rests on: the vendored functor aborts on this lock's lib
    test-the-locked-lib-does-not-export-elemTypeFunctor = {
      expr = np ? elemTypeFunctor;
      expected = false;
    };
    test-the-eighteen-payload-only-copies-are-served-at-their-value = {
      expr = on "gn" "raw";
      expected = mapAttrs (s: _: value s) (shapes copy);
    };
    test-nixpkgs-serves-the-eighteen-at-the-same-value = {
      expr = on "np" "raw";
      expected = mapAttrs (s: _: value s) (shapes copy);
    };
    test-a-verify-declared-on-the-record-is-refused-on-each = {
      expr = on "gn" "ver";
      expected = refusedAll;
    };
    test-a-copy-the-record-states-is-refused-on-each-but-pll-outer = {
      expr = on "gn" "wit";
      expected = refusedAll // {
        pll = [ [ 7 ] ];
      };
    };
    # `pll`'s witness at the element its value has at that depth: the copy judges `7` there, and refuses it
    test-pll-with-the-copy-stated-at-the-rejecting-depth-is-refused = {
      expr = atHost "gn" (np.listOf (np.listOf copy // { nestedTypes.elemType = copy; })) [ [ 7 ] ];
      expected = "REFUSED";
    };
    test-a-copy-through-a-gen-door-is-refused-on-each-as-nixpkgs-refuses = {
      expr = {
        gen = on "gn" "door";
        nixpkgs = on "np" "door";
      };
      expected = {
        gen = refusedAll;
        nixpkgs = refusedAll;
      };
    };
    test-a-stock-addCheck-is-refused-on-each-as-nixpkgs-refuses = {
      expr = {
        gen = on "gn" "ck";
        nixpkgs = on "np" "ck";
      };
      expected = {
        gen = refusedAll;
        nixpkgs = refusedAll;
      };
    };
    test-autorandr-transform-set-is-served-as-nixpkgs-serves-it = {
      expr = autorandr "gn" (profileWith {
        transform = identity3;
      });
      expected = autorandr "np" (profileWith {
        transform = identity3;
      });
    };
    test-autorandr-transform-unset-is-served-as-nixpkgs-serves-it = {
      expr = autorandr "gn" (profileWith { });
      expected = autorandr "np" (profileWith { });
    };
    test-autorandr-no-profile-control = {
      expr = autorandr "gn" { };
      expected = { };
    };
    test-the-transform-type-mounted-directly-is-served = {
      expr =
        read
          (gm.evalModuleTree { } [
            { options.y = gm.mkOption { type = transformType; }; }
            { config.y = identity3; }
          ]).config.y;
      expected = identity3;
    };
    test-the-transform-type-served-under-either-and-oneOf = {
      expr = {
        either = atHost "gn" (np.either np.str transformType) identity3;
        oneOf = atHost "gn" (np.oneOf [
          np.str
          transformType
        ]) identity3;
      };
      expected = {
        either = identity3;
        oneOf = identity3;
      };
    };
    # (a) STOCK CHECK STILL RUNS. Expected, stated before running: nixpkgs throws in the copy's check on every shape
    # (it runs the container's closures), so it refuses; the candidate refuses alike, at the host and at each placement
    test-a-throwing-stock-check-refuses-each-as-nixpkgs-does = {
      expr = {
        gen = on "gn" "chk";
        nixpkgs = on "np" "chk";
      };
      expected = {
        gen = refusedAll;
        nixpkgs = refusedAll;
      };
    };
    test-a-throwing-stock-check-refuses-at-each-placement-as-nixpkgs-does = {
      expr = {
        gen = placed "gn" "chk";
        nixpkgs = placed "np" "chk";
      };
      expected = {
        gen = placedAll "REFUSED";
        nixpkgs = placedAll "REFUSED";
      };
    };
    # (b) ADMITTING CHECK, THROWING VERIFY. Expected, stated before running: nixpkgs serves every shape at its value (it
    # never reads `verify`); the candidate serves the same value with the throw unforced (a forced throw reads "REFUSED")
    test-an-admitting-check-with-a-throwing-payload-verify-is-served-unforced = {
      expr = {
        gen = on "gn" "tv";
        nixpkgs = on "np" "tv";
      };
      expected = {
        gen = servedAll;
        nixpkgs = servedAll;
      };
    };
    test-an-admitting-check-with-a-throwing-payload-verify-is-served-unforced-at-each-placement = {
      expr = {
        gen = placed "gn" "tv";
        nixpkgs = placed "np" "tv";
      };
      expected = {
        gen = {
          pcA = {
            top = [ 7 ];
            either = [ 7 ];
            oneOf = [ 7 ];
            list = [ [ 7 ] ];
          };
          pc = {
            top = [ 7 ];
            either = [ 7 ];
            oneOf = [ 7 ];
            list = [ [ 7 ] ];
          };
        };
        nixpkgs = {
          pcA = {
            top = [ 7 ];
            either = [ 7 ];
            oneOf = [ 7 ];
            list = [ [ 7 ] ];
          };
          pc = {
            top = [ 7 ];
            either = [ 7 ];
            oneOf = [ 7 ];
            list = [ [ 7 ] ];
          };
        };
      };
    };
    test-a-carried-record-below-a-threaded-foreign-record-keeps-its-functor-unread = {
      expr = carried;
      expected = {
        k.a = 1;
      };
    };
  };
}
