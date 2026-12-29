{
  arm,
  nixpkgsSrc,
  libSrc,
  genPreludeSrc,
  genIdentitySrc,
  genAlgebraSrc,
  genGraphSrc,
  genTypesSrc,
  genMemoSrc,
  genScopeSrc,
  ...
}:
let
  prelude = import "${genPreludeSrc}/lib";
  identity = import "${genIdentitySrc}/lib";
  algebra = import "${genAlgebraSrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  m = import libSrc {
    inherit prelude;
    types = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
    memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
    scope = import "${genScopeSrc}/lib" {
      inherit
        algebra
        graph
        identity
        prelude
        ;
    };
  };
  lib = import "${nixpkgsSrc}/lib";
  s = lib.types;
  member = m.types.defineType (s.addCheck (s.listOf s.int) (v: v != [ 5 ]));
  modules = builtins.genList (_: { options.o = lib.mkOption { type = member; }; }) 2;
  carried = (lib.evalModules { inherit modules; }).options.o.type;
  form = v2: {
    __functor =
      self: loc: defs:
      (self.v2 { inherit loc defs; }).value;
    inherit v2;
  };
  b0 = lib.mkOptionType {
    name = "lz";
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
  b = b0 // {
    typeMerge = _: b;
  };
  j = b0 // {
    check = _: true;
    typeMerge = _: j;
  };
  owe = to: s.addCheck b (v: v != [ 5 ]) // { typeMerge = _: to; };
  two =
    type:
    (m.evalModuleTree { } (builtins.genList (_: { options.o = lib.mkOption { inherit type; }; }) 2))
    .options.o.type;
  selected =
    {
      inherit carried;
      met = two (owe b);
      join = two (owe j);
    }
    .${builtins.substring 4 7 arm};
  count = builtins.fromJSON (builtins.substring 0 1 arm);
  reads = builtins.fromJSON (builtins.substring 2 1 arm);
  defs = builtins.genList (_: {
    file = "f";
    value = [ 1 ];
  }) count;
in
builtins.foldl' (
  total: _:
  assert
    (selected.merge.v2 {
      loc = [ "o" ];
      inherit defs;
    }).headError == null;
  total + 1
) 0 (builtins.genList (i: i) reads)
