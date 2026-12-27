{ seamSrc }:
{
  arm,
  chainK,
  libSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genTypesSrc,
  genAlgebraSrc,
  genMemoSrc,
  genScopeSrc,
  nixpkgsSrc,
  ...
}:
let
  N = import "${nixpkgsSrc}/lib";
  L = import seamSrc {
    orig = N;
    inherit
      libSrc
      genPreludeSrc
      genIdentitySrc
      genGraphSrc
      genTypesSrc
      genAlgebraSrc
      genMemoSrc
      genScopeSrc
      ;
  };
  n = builtins.fromJSON chainK;
  ty = {
    str = L.types.str;
    nullable = L.types.nullOr L.types.str;
    either = L.types.either L.types.int L.types.str;
    composite = L.types.nullOr ty.either;
  };
  names = builtins.genList (i: "k${toString i}") n;
  many =
    f:
    builtins.listToAttrs (
      map (name: {
        inherit name;
        value = f name;
      }) names
    );
  shared = ty.${arm};
  config =
    (L.evalModules {
      modules = [
        { options = many (_: L.mkOption { type = shared; }); }
        { config = many (k: k); }
      ];
    }).config;

  # Read the live private walker without exposing a new library field.
  prelude = import "${genPreludeSrc}/lib";
  identity = import "${genIdentitySrc}/lib";
  algebra = import "${genAlgebraSrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  types = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
  memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
  scope = import "${genScopeSrc}/lib" {
    inherit
      prelude
      identity
      algebra
      graph
      ;
  };
  core = import "${libSrc}/modules.nix" {
    inherit
      prelude
      types
      scope
      memo
      ;
    priority = import "${libSrc}/priority.nix" { inherit prelude; };
    strategies = import "${libSrc}/types.nix" { inherit prelude types core; };
    leaves =
      (import libSrc {
        inherit
          prelude
          types
          scope
          memo
          ;
      }).types;
  };
  sees = pred: core.interface.rebuildClosed.walk "at" pred;
  original = ty.either;
  edited = original // {
    carries.only = L.types.bool;
  };
  bad = original // {
    nestedTypes = throw "edited roles demanded";
  };
  mixed = {
    carries = many (_: { }) // {
      z = [
        { }
        { hit = true; }
      ];
    };
  };
in
if arm == "roles-carries" then
  sees (t: t.name or null == "str") original
  && !(sees (t: t.name or null == "str") edited)
  && sees (t: t.name or null == "bool") edited
else if arm == "roles-edited" then
  sees (_: false) bad
else if arm == "roles-mixed" then
  sees (t: t.hit or false) mixed
else
  map (k: config.${k}) names == names
