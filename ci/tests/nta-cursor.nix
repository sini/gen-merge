{
  genMerge,
  genScope,
  genMergeWithScope,
  nixpkgsLib,
  ...
}:
let
  trap = genMergeWithScope (genScope // { ntaCursor = _: throw "forced NTA cursor"; });
  value =
    gm: type: v:
    (gm.evalModuleTree { } [
      {
        options.options.deep.child = gm.mkOption { inherit type; };
        options.unread = gm.mkOption {
          type = gm.types.int;
          default = throw "unread default";
        };
        config.options.deep.child = v;
      }
    ]).config.options.deep.child;
  nested = gm: (value gm nixpkgsLib.types.toml { server.k = 17; }).server.k;
  nestedSub =
    gm:
    (value gm (gm.types.submodule { options.k = gm.mkOption { type = gm.types.int; }; }) {
      k = 17;
    }).k;
in
{
  flake.tests.nested-cursor.test-cursor-is-demanded-only-by-the-nested-reader = {
    expr = [
      (value trap trap.types.int 7)
      (nested genMerge)
      (builtins.tryEval (nested trap)).success
      (builtins.tryEval (nestedSub trap)).success
    ];
    expected = [
      7
      17
      true
      false
    ];
  };
  flake.tests.nested-cursor.test-three-segment-group = {
    expr =
      (genMerge.evalModuleTree { } [
        {
          options.a.b.c = genMerge.mkOption {
            type = genMerge.types.submodule { options.x = genMerge.mkOption { type = genMerge.types.int; }; };
          };
          config.a.b.c.x = 4;
        }
      ]).config.a.b.c.x;
    expected = 4;
  };
}
