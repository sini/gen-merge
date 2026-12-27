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
  chainK,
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
  t = m.types;
  mk = m.mkOption;
  b = builtins;
  point = b.fromJSON chainK;
  d = if arm == "depth" then point else 3;
  w = if arm == "depth" then 1 else point;
  n = if arm == "wide8" then 8 else 16;
  pair =
    let
      ev = ms: (m.evalModuleTree { } ms).config;
      sibs = b.listToAttrs (
        b.genList (j: {
          name = "n${toString j}";
          value = mk {
            type = t.int;
            default = j;
          };
        }) w
      );
      chainT =
        ws: dd:
        if dd == 0 then
          t.int
        else
          t.submodule {
            options = (if ws then sibs else { }) // {
              next = mk { type = chainT ws (dd - 1); };
            };
          };
      chainV = dd: v: if dd == 0 then v else { next = chainV (dd - 1) v; };
      chainR = dd: x: if dd == 0 then x else chainR (dd - 1) x.next;
    in
    chainR d
      (ev [
        {
          options = sibs // {
            next = mk { type = chainT true d; };
          };
          config.next = chainV d 7;
        }
      ]).next;
  wide =
    let
      sibs = b.listToAttrs (
        b.genList (j: {
          name = "o${toString j}";
          value = mk {
            type = t.int;
            default = j;
          };
        }) w
      );
      inst = t.submodule {
        options = sibs // {
          inner = mk { type = t.submodule { options.v = mk { type = t.int; }; }; };
        };
      };
      cfg =
        (m.evalModuleTree { } [
          {
            options.hs = mk { type = t.attrsOf inst; };
            config.hs = b.listToAttrs (
              b.genList (i: {
                name = "h${toString i}";
                value.inner.v = i;
              }) n
            );
          }
        ]).config;
    in
    b.genList (i: cfg.hs."h${toString i}".inner.v) n;
in
if arm == "depth" || arm == "width" then
  pair
else if arm == "wide8" || arm == "wide16" then
  wide
else
  throw "unknown native cursor arm"
