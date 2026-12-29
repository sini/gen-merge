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
  nestedProp = gm: (value gm nixpkgsLib.types.toml { server = gm.mkForce { k = 17; }; }).server.k;
  sub = gm: gm.types.submodule { options.k = gm.mkOption { type = gm.types.int; }; };
  nestedSub = gm: (value gm (sub gm) { k = 17; }).k;
  nestedUnderLazy =
    gm: (value gm (gm.types.lazyAttrsOf (gm.types.attrsOf (sub gm))) { a.b.k = 17; }).a.b.k;
  nestedUnion1 =
    gm:
    (value gm
      (gm.types.lazyAttrsOf (
        gm.types.oneOf [
          gm.types.int
          (gm.types.attrsOf (sub gm))
        ]
      ))
      {
        a.b.k = 17;
      }
    ).a.b.k;
  nestedUnion2 =
    gm:
    (value gm (gm.types.oneOf [
      gm.types.int
      (gm.types.attrsOf (
        gm.types.oneOf [
          gm.types.int
          (gm.types.attrsOf (sub gm))
        ]
      ))
    ]) { a.b.k = 17; }).a.b.k;
in
{
  flake.tests.nested-cursor.test-cursor-is-demanded-only-by-the-nested-reader = {
    expr = [
      (value trap trap.types.int 7)
      (nested genMerge)
      (builtins.tryEval (nested trap)).success
      (nestedProp genMerge)
      (builtins.tryEval (nestedProp trap)).success
      (nestedUnderLazy genMerge)
      (builtins.tryEval (nestedUnderLazy trap)).success
      (nestedUnion1 genMerge)
      (builtins.tryEval (nestedUnion1 trap)).success
      (nestedUnion2 genMerge)
      (builtins.tryEval (nestedUnion2 trap)).success
      (builtins.tryEval (nestedSub trap)).success
    ];
    expected = [
      7
      17
      true
      17
      false
      17
      false
      17
      false
      17
      false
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
