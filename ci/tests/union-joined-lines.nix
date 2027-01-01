{
  genMerge,
  modulesShLib,
  nixpkgsLib,
  ...
}:
let
  languageType =
    t:
    let
      short = t.addCheck t.lines (s: builtins.stringLength s < 4 || abort "checked the joined lines");
      language = t.oneOf [
        t.int
        short
        (t.attrsOf language)
        (t.listOf language)
      ];
    in
    t.coercedTo (t.listOf language) (xs: { language = xs; }) (t.addCheck language builtins.isAttrs);
  definitions = [
    { a = "ab"; }
    { a = "cd"; }
  ];
in
{
  flake.tests.union-joined-lines = {
    test-recursive-coercion = {
      expr =
        (modulesShLib.evalModules {
          modules = [
            { options.o = modulesShLib.mkOption { type = languageType modulesShLib.types; }; }
          ]
          ++ map (o: { config.o = o; }) definitions;
        }).config.o;
      expected.a = "cd\nab";
    };
    test-recursive-coercion-in-stock-submodule = {
      expr =
        (genMerge.evalModuleTree { } (
          [
            {
              options.o = nixpkgsLib.mkOption {
                type = nixpkgsLib.types.submodule {
                  options.y = nixpkgsLib.mkOption { type = languageType nixpkgsLib.types; };
                };
              };
            }
          ]
          ++ map (y: { config.o.y = y; }) definitions
        )).config.o.y;
      expected.a = "ab\ncd";
    };
  };
}
