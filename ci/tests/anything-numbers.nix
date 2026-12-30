{ genMerge, nixpkgsLib, ... }:
let
  fixtures = L: {
    intFloat = [
      1
      1.0
    ];
    floatInt = [
      1.0
      1
    ];
    thirdFloat = [
      1
      1
      1.0
    ];
    thirdInt = [
      1.0
      1.0
      1
    ];
    nested = [
      { a = 1; }
      { a = 1.0; }
    ];
    deep = [
      { a.b = 1; }
      { a.b = 1.0; }
    ];
    override = [
      { a = L.mkOverride 100 1; }
      { a = 1.0; }
    ];
    defaults = [
      (L.mkDefault 1)
      (L.mkDefault 1.0)
    ];
    merged = [
      (L.mkMerge [
        1
        1.0
      ])
    ];
    forced = [
      (L.mkForce 1)
      1.0
    ];
    equalInts = [
      1
      1
    ];
    equalFloats = [
      1.5
      1.5
    ];
    singleFloat = [ 1.0 ];
    lists = [
      [ 1 ]
      [ 1.0 ]
    ];
  };
  modules =
    L: name:
    [ { options.x = L.mkOption { type = L.types.anything; }; } ]
    ++ map (x: { inherit x; }) (fixtures L).${name};
  gen = name: (genMerge.evalModuleTree { } (modules genMerge name)).config.x;
  reference = name: (nixpkgsLib.evalModules { modules = modules nixpkgsLib name; }).config.x;
  observe =
    x:
    let
      result = builtins.tryEval (builtins.deepSeq x x);
    in
    if result.success then
      {
        type = builtins.typeOf x;
        value = x;
      }
    else
      null;
  expected = {
    intFloat = null;
    floatInt = null;
    thirdFloat = null;
    thirdInt = null;
    nested = null;
    deep = null;
    override = null;
    defaults = null;
    merged = null;
    forced = {
      type = "int";
      value = 1;
    };
    equalInts = {
      type = "int";
      value = 1;
    };
    equalFloats = {
      type = "float";
      value = 1.5;
    };
    singleFloat = {
      type = "float";
      value = 1.0;
    };
  };
in
{
  flake.tests.anything-numbers =
    builtins.listToAttrs (
      map (name: {
        name = "test-${name}";
        value = {
          expr = [
            (observe (gen name))
            (observe (reference name))
          ];
          expected = [
            expected.${name}
            expected.${name}
          ];
        };
      }) (builtins.attrNames expected)
    )
    // {
      test-lists-still-concatenate = {
        expr = map builtins.typeOf (gen "lists");
        expected = [
          "float"
          "int"
        ];
      };
      test-reading-the-key-set-leaves-the-conflict-lazy = {
        expr = builtins.attrNames (gen "deep").a;
        expected = [ "b" ];
      };
    };
}
