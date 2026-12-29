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
    (carried.merge.v2 {
      loc = [ "o" ];
      inherit defs;
    }).headError == null;
  total + 1
) 0 (builtins.genList (i: i) reads)
