{
  genMerge,
  nixpkgsLib,
  modulesShLib,
  ...
}:
let
  s = nixpkgsLib.types;
  engines = {
    gen = genMerge.evalModuleTree { };
    stock = modules: nixpkgsLib.evalModules { inherit modules; };
    seam = modules: modulesShLib.evalModules { inherit modules; };
  };
  option = type: nixpkgsLib.mkOption { inherit type; };
  member = s.submodule { options.a = option s.int; };
  free = check: genMerge.types.defineType (s.addCheck (s.attrsOf member) check);
  allA = labels: builtins.all (label: label ? a) (builtins.attrValues labels);
  good = {
    k.a = 1;
  };
  top =
    run: value:
    removeAttrs
      (run [
        { freeformType = free allA; }
        { config = value; }
      ]).config
      [ "_module" ];
  pair = {
    name.a = 1;
    port.a = 2;
  };
  sub =
    run:
    (run [
      { options.o = option (s.submodule { freeformType = free (labels: labels ? name); }); }
      { config.o = pair; }
    ]).config.o;

  force =
    site: loser: run:
    let
      type = free allA;
      win.k = nixpkgsLib.mkForce { a = 7; };
      lose.k = loser;
      read =
        parts:
        let
          x =
            if site == "top" then
              removeAttrs (run ([ { freeformType = type; } ] ++ map (config: { inherit config; }) parts)).config [
                "_module"
              ]
            else
              (run (
                [ { options.o = option (s.submodule { freeformType = type; }); } ]
                ++ map (v: { config.o = v; }) parts
              )).config.o;
          r = builtins.tryEval (builtins.deepSeq x x);
        in
        if r.success then r.value else "REFUSED";
    in
    {
      first = read [
        win
        lose
      ];
      last = read [
        lose
        win
      ];
      alone = read [ lose ];
    };
  each = read: expected: {
    expr = builtins.mapAttrs (_: run: read run) engines;
    expected = builtins.mapAttrs (_: _: expected) engines;
  };
in
{
  flake.tests.carried-freeform = {
    test-force-top-bare = each (force "top" (throw "losing key")) {
      first = "REFUSED";
      last = "REFUSED";
      alone = "REFUSED";
    };
    test-force-top-field = each (force "top" { a = throw "losing field"; }) {
      first.k.a = 7;
      last.k.a = 7;
      alone = "REFUSED";
    };
    test-force-top-wrapped = each (force "top" (nixpkgsLib.mkDefault (throw "losing default"))) {
      first.k.a = 7;
      last.k.a = 7;
      alone = "REFUSED";
    };
    test-force-sub-bare = each (force "sub" (throw "losing key")) {
      first = "REFUSED";
      last = "REFUSED";
      alone = "REFUSED";
    };
    test-force-sub-field = each (force "sub" { a = throw "losing field"; }) {
      first.k.a = 7;
      last.k.a = 7;
      alone = "REFUSED";
    };
    test-force-sub-wrapped = each (force "sub" (nixpkgsLib.mkDefault (throw "losing default"))) {
      first.k.a = 7;
      last.k.a = 7;
      alone = "REFUSED";
    };
    test-plain = each (run: top run good) good;
    test-true-condition = each (run: top run (nixpkgsLib.mkIf true good)) good;
    test-discarded-sibling = each (
      run:
      top run (
        nixpkgsLib.mkMerge [
          good
          (nixpkgsLib.mkIf false { zz = throw "discarded sibling"; })
        ]
      )
    ) good;
    test-default = each (run: top run { k = nixpkgsLib.mkDefault { a = 1; }; }) good;
    test-submodule-two-keys = each sub pair;
    test-bad-member = each (
      run: (builtins.tryEval (builtins.deepSeq (top run { k = 1; }) true)).success
    ) false;
  };
}
