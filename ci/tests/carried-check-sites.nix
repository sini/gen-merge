# the proposed cells: one rejected definition among two, in either place, and alone, per check site
{ genMerge, nixpkgsLib, ... }:
let
  M = nixpkgsLib;
  s = M.types;
  t = genMerge.types;
  form = v2: {
    inherit v2;
    __functor =
      self: loc: defs:
      (self.v2 { inherit loc defs; }).value;
  };
  base = M.mkOptionType {
    name = "lazyCount";
    check = {
      __functor = _: _: true;
      isV2MergeCoherent = true;
    };
    merge = form (a: {
      headError = null;
      valueMeta = { };
      value = builtins.length a.defs;
    });
  };
  j = base // {
    typeMerge = _: j;
  };
  veto = w: s.addCheck base (x: x != w) // { typeMerge = _: j; };
  strict = base // {
    check = x: x != "bad";
    typeMerge = _: strict;
  };
  gen = genMerge.evalModuleTree { };
  stock = modules: M.evalModules { inherit modules; };
  met = run: ts: (run (map (type: { options.o = M.mkOption { inherit type; }; }) ts)).options.o.type;
  two =
    run: x:
    met run [
      x
      x
    ];
  heads =
    ty:
    builtins.concatStringsSep "" (
      map
        (
          vs:
          if
            (ty.merge.v2 {
              loc = [ "o" ];
              defs = map (value: {
                file = "f";
                inherit value;
              }) vs;
            }).headError == null
          then
            "T"
          else
            "F"
        )
        [
          [ "good" ]
          [ "bad" ]
          [
            "good"
            "good"
          ]
          [
            "bad"
            "good"
          ]
          [
            "good"
            "bad"
          ]
        ]
    );
  types = {
    carried = two stock (t.defineType (veto "bad"));
    carriedVerify = two stock (t.defineType (veto "bad" // { verify = _: null; }));
    met = two gen (veto "bad");
    metSeveral = met gen [
      (veto "other")
      (veto "bad")
      (veto "third")
    ];
    join = two gen (base // { typeMerge = _: strict; });
  };
in
{
  flake.tests.carried-check-sites = builtins.listToAttrs (
    map (name: {
      name = "test-" + name;
      value = {
        expr = heads types.${name};
        expected = "TFTFF";
      };
    }) (builtins.attrNames types)
  );
}
