# KEPT CELLS FROM THE REVERTED `carryBy` VALUE GUARD: the eight cells that still pass on the
# reverted library (C1's export/door value guard, plus controls and two pinned open defects).
# Kept in their own file beside `ci/tests/v2-value-guard.nix` so C1's guard and the two open
# defects stay pinned without the reverted `carryBy` cells.
{
  genMerge,
  nixpkgsLib,
  modulesShLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  s = nixpkgsLib.types;
  ss = modulesShLib.types;
  tryV =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then { ok = r.value; } else "REFUSED";
  doors = {
    np =
      ty: v:
      (nixpkgsLib.evalModules {
        modules = [
          { options.o = nixpkgsLib.mkOption { type = ty; }; }
          { o = v; }
        ];
      }).config.o;
  };
  over =
    m: mode:
    m
    // {
      merge = m.merge // {
        v2 =
          args:
          let
            z = m.merge.v2 args;
          in
          if mode == "mask" then z // { headError = null; } else z;
      };
    };
  v2At =
    ty: v:
    ty.merge.v2 {
      loc = [ "o" ];
      defs = [
        {
          file = "a";
          value = v;
        }
      ];
    };
  stockEither = t.defineType (s.either s.int s.bool);
  verifiedEither = t.defineType (
    s.either s.int s.bool // { verify = v: if v == 3 then "V3" else null; }
  );
  meet =
    ty:
    (nixpkgsLib.evalModules {
      modules = [
        { options.o = nixpkgsLib.mkOption { type = ty; }; }
        { options.o = nixpkgsLib.mkOption { type = ty; }; }
      ];
    }).options.o.type;
  bothReads = ty: bad: {
    plain = tryV (doors.np ty bad);
    masked = tryV (doors.np (over ty "mask") bad);
    accepted = tryV (doors.np (over ty "mask") 4);
  };
  refuses = {
    plain = "REFUSED";
    masked = "REFUSED";
    accepted.ok = 4;
  };
  twiceDeclaredList =
    type:
    (nixpkgsLib.evalModules {
      modules = [
        { options.o = nixpkgsLib.mkOption { inherit type; }; }
        {
          options.o = nixpkgsLib.mkOption { inherit type; };
          config.o = throw "unread redeclared list";
        }
      ];
    }).options.o;
  listOption = twiceDeclaredList (t.defineType (s.listOf s.int));
  stockListOption = twiceDeclaredList (s.listOf s.int);
  # one option of type `f types`, one definition module per entry of `defs`, on stock nixpkgs, on nixpkgs' lib over
  # this engine, and on this engine alone
  onEach =
    f: defs:
    let
      read =
        L: evalModules: types:
        tryV
          (evalModules (
            [ { options.o = L.mkOption { type = f types; }; } ] ++ map (v: { config.o = v; }) defs
          )).config.o;
    in
    {
      stock = read nixpkgsLib (modules: nixpkgsLib.evalModules { inherit modules; }) s;
      seam = read modulesShLib (modules: modulesShLib.evalModules { inherit modules; }) ss;
      gen = read gm (gm.evalModuleTree { }) s;
    };
  onEachAll = a: {
    stock = a;
    seam = a;
    gen = a;
  };
  nullOrModule = T: T.nullOr (T.submodule { });
in
{
  flake.tests.v2-value-guard-kept = {
    test-carry-stock-once = {
      expr = bothReads stockEither "bad";
      expected = refuses;
    };
    test-carry-verified-twice = {
      expr = bothReads (meet verifiedEither) "bad";
      expected = refuses;
    };
    # the element of a container declared twice, owing its own `verify`: `verifiedMerge` lies on the join's unguarded
    # element there, so its guard is the only one
    test-carry-verified-element-of-a-twice-declared-container-refuses =
      let
        container = t.defineType (s.attrsOf (s.either s.int s.bool // { verify = _: null; }));
        met =
          (gm.evalModuleTree { } [
            { options.o = gm.mkOption { type = container; }; }
            { options.o = gm.mkOption { type = container; }; }
          ]).options.o.type;
        read =
          v:
          let
            r = v2At met.nestedTypes.elemType v;
          in
          {
            rejected = r.headError != null;
            value = tryV r.value;
          };
      in
      {
        expr = map read [
          "bad"
          4
        ];
        expected = [
          {
            rejected = true;
            value = "REFUSED";
          }
          {
            rejected = false;
            value.ok = 4;
          }
        ];
      };
    # control: definitions agreeing on null or on module sets serve
    test-carry-null-or-submodule-agreeing-definitions-serve = {
      expr = map (onEach nullOrModule) [
        [ null ]
        [
          null
          null
        ]
        [ { } ]
        [
          { }
          { }
        ]
      ];
      expected = map (v: onEachAll { ok = v; }) [
        null
        null
        { }
        { }
      ];
    };
    # OPEN DEFECT, pinned at today's answer: below a stock `coercedTo`, null defined beside a submodule loses the
    # clash on another path, so gen and the seam serve null and silently drop the other definition where nixpkgs
    # refuses the pair
    test-carry-null-beside-a-coerced-submodule-open-serves-null =
      let
        ty = T: T.coercedTo T.int (_: { }) (nullOrModule T);
      in
      {
        expr = [
          (onEach ty [
            null
            { }
          ])
          (onEach ty [
            { }
            null
          ])
        ];
        expected = builtins.genList (_: {
          stock = "REFUSED";
          seam.ok = null;
          gen.ok = null;
        }) 2;
      };
    # OPEN DEFECT, pinned at today's answer: on a `defineType` list declared twice, a metadata (`valueMeta`) read
    # forces the definition and throws where the stock twin leaves the definition unread and serves the metadata keys
    test-carry-metadata-open-forces-the-definition = {
      expr = {
        twice = tryV (builtins.attrNames listOption.valueMeta);
        stockTwice = tryV (builtins.attrNames stockListOption.valueMeta);
      };
      expected = {
        twice = "REFUSED";
        stockTwice.ok = [
          "_internal"
          "list"
        ];
      };
    };
    test-carry-stock-control = {
      expr = bothReads (meet (s.either s.int s.bool)) "bad";
      expected = refuses // {
        masked.ok = "bad";
      };
    };
    test-carry-demanded-poison = {
      expr = tryV listOption.value;
      expected = "REFUSED";
    };
  };
}
