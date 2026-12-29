# Two declaring modules take the zip path. Only one contributes to each measured key.
{
  arm,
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
  names = builtins.genList (i: "k${toString i}") (builtins.fromJSON arm);
  option = m.mkOption { type = m.types.int; };
  result = m.evalModuleTree { } [
    {
      _file = "other";
      options.unrelated = option;
    }
    {
      _file = "owner";
      options = builtins.listToAttrs (
        map (name: {
          inherit name;
          value = option;
        }) names
      );
    }
  ];
  files = builtins.concatMap (k: result.options.${k}.declarations) names;
in
assert builtins.all (file: file == "owner") files;
builtins.length files
