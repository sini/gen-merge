# Measure a stack of foreign wrappers without changing the bindings of unrelated process cells.
{
  arm,
  libSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genTypesSrc,
  genAlgebraSrc,
  genMemoSrc,
  genScopeSrc,
  label ? "",
  nixpkgsSrc ? null,
  chainK ? "",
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
  np = (import "${nixpkgsSrc}/lib").types;
  sub = m.types.submodule {
    options.x = m.mkOption {
      type = m.types.int;
      default = 9;
    };
  };
  wrapped = np.uniq (np.uniq sub);
  n = builtins.fromJSON chainK;
  keys = builtins.genList (i: "k${toString i}") n;
  tree =
    f:
    builtins.listToAttrs (
      map (name: {
        inherit name;
        value = f name;
      }) keys
    );
  values = tree (_: {
    x = 1;
  });
  root = m.evalModuleTree { } [
    {
      options = tree (_: m.mkOption { type = wrapped; });
      config = values;
    }
  ];
  container = m.evalModuleTree { } [
    {
      options.z = m.mkOption {
        type = m.types.int;
        default = 1;
      };
    }
    {
      options.o = m.mkOption { type = m.types.attrsOf wrapped; };
      config.o = values;
    }
  ];
in
builtins.foldl' (a: x: a + x) 0 (
  if arm == "chain-options" then
    map (k: root.config.${k}.x) keys
  else if arm == "chain-elements" then
    map (v: v.x) (builtins.attrValues container.config.o)
  else
    throw "unknown foreign chain shape"
)
