{ genMerge, nixpkgsLib }:
let
  g = genMerge;
  n = nixpkgsLib;
  t = g.types;
  stock = n.types;
  elemWith = import ./declaration-element.nix g;
  element = elemWith true [ ];
  engines = {
    gen = g.evalModuleTree { };
    nixpkgs = modules: (n.evalModules { inherit modules; });
  };
  forms = {
    native = t;
    foreign = stock;
  };
  write = file: value: {
    _file = file;
    config.loom = value;
  };
  read =
    ev: types: defs:
    (ev (
      map (type: { options.loom = n.mkOption { inherit type; }; }) types
      ++ n.imap1 (i: v: write "file-${toString i}" v) defs
    )).config.loom;
  at = type: read engines.gen [ type ];
  reject = type: type // { verify = v: if v ? bad then "bad weave" else null; };
  custom = types: types.unique { message = "Choose one weave."; };
  free =
    ev: type: defs:
    (ev ([ { freeformType = type; } ] ++ map (config: { inherit config; }) defs)).config;
  observe =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  address = type: (at type [ { tag = "silk"; } ]).seen;
  foreign = {
    direct = stock.uniq element;
    double = stock.uniq (stock.uniq element);
    inner = stock.uniq (stock.coercedTo stock.str (tag: { inherit tag; }) element);
    outer = stock.coercedTo stock.str (tag: { inherit tag; }) (stock.uniq element);
  };
in
{
  inherit
    g
    n
    t
    stock
    elemWith
    element
    engines
    forms
    write
    read
    at
    reject
    custom
    free
    observe
    address
    foreign
    ;
}
