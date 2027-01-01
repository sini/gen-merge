{ genMerge, nixpkgsLib, ... }:
let
  gm = genMerge;
  nl = nixpkgsLib;
  gt = gm.types;
  door = gt.defineType (
    gt.attrsOf gt.int
    // {
      verify = v: if v.a == 1 && v.b == 1 then null else "expected both ones";
    }
  );
  stock = nl.types.attrsOf nl.types.int;
  read =
    native: types: a:
    let
      mk = if native then gm.mkOption else nl.mkOption;
      modules = map (type: { options.x = mk { inherit type; }; }) types ++ [
        { x = { inherit a; }; }
        { x.b = 1; }
      ];
      result = if native then gm.evalModuleTree { } modules else nl.evalModules { inherit modules; };
      v = result.config.x;
      o = builtins.tryEval (builtins.deepSeq v v);
    in
    if o.success then o.value else "REFUSED";
  good = {
    a = 1;
    b = 1;
  };
  bad = {
    a = 2;
    b = 1;
  };
in
{
  flake.tests.redeclared-door-order.test-stock-controls-the-last-stock-declaration = {
    expr =
      map
        (
          types:
          map
            (
              native:
              map (read native types) [
                1
                2
              ]
            )
            [
              false
              true
            ]
        )
        [
          [
            door
            stock
          ]
          [
            stock
            door
          ]
        ];
    expected = [
      [
        [
          good
          bad
        ]
        [
          good
          "REFUSED"
        ]
      ]
      [
        [
          good
          "REFUSED"
        ]
        [
          good
          "REFUSED"
        ]
      ]
    ];
  };
}
