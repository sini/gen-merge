{ genMerge, nixpkgsLib, ... }:
let
  gm = genMerge;
  nl = nixpkgsLib;
  N = nl.types;
  G = N // {
    inherit (gm.types)
      listOf
      attrsOf
      lazyAttrsOf
      nullOr
      either
      oneOf
      submodule
      int
      str
      ;
  };
  run =
    stock:
    let
      T = if stock then N else G;
      sub = T.submodule {
        options.p = nl.mkOption {
          type = T.int;
          default = 7;
        };
      };
      EL = x: x // { emptyValue.value = "EL"; };
      WR = x: x // { emptyValue.value = "WR"; };
      leaf = EL (T.listOf sub);
      off = nl.mkIf false (throw "forced");
      F = N.functionTo;
      co = N.coercedTo N.bool (_: throw "coerced");
      eval =
        o: ds:
        let
          mods = [ { options.o = nl.mkOption o; } ] ++ map (v: { config.o = v; }) ds;
        in
        (if stock then nl.evalModules { modules = mods; } else gm.evalModuleTree { } mods).config.o;
      call = ty: (eval { type = T.either ty T.int; } [ (_: off) ]) 1;
      q = N.uniq leaf;
      list = T.listOf sub;
      read =
        wrap: result: body:
        (eval { type = T.either (wrap (F result)) T.int; } [ body ]) 1;
      cases = wrap: {
        lazy =
          (read wrap (N.uniq (N.lazyAttrsOf list)) (_: {
            k = off;
          })).k;
        nullable =
          (read wrap (N.nullOr (N.lazyAttrsOf list)) (_: {
            k = off;
          })).k;
        nested = read wrap (N.uniq (F list)) (_: _: off) 2;
        local =
          (read wrap (WR (N.uniq (N.lazyAttrsOf leaf))) (_: {
            k = off;
          })).k;
      };
      custom =
        kind: x:
        let
          f = F x;
          merge = _: _: _: { own = 42; };
          substSubModules = ms: custom kind (x.substSubModules ms);
          fields = {
            name = "functionTo";
            inherit (f)
              description
              check
              getSubOptions
              getSubModules
              nestedTypes
              ;
            inherit merge substSubModules;
          };
        in
        if kind == "overlay" then
          f // { inherit merge substSubModules; }
        else
          nl.mkOptionType (fields // nl.optionalAttrs (kind == "copy") { inherit (f) functor; });
      foreign = N.uniq (EL (N.either (N.submodule { }) N.int));
      stockCall = x: v: (eval { type = N.either (F x) N.int; } [ (_: v) ]) 1;
    in
    {
      stockResult = stockCall (WR foreign) off;
      stockDefined = stockCall (foreign // { emptyValue = throw "unused"; }) 3;
      unique = call (N.uniq (F q));
      coerce = call (co (F q));
      nested = (eval { type = T.either (F (F q)) T.int; } [ (_: _: off) ]) 1 2;
      inner = cases (x: x);
      outer = cases N.uniq;
      coerced = cases co;
      authored = map (kind: call (custom kind q)) [
        "overlay"
        "copy"
        "default"
      ];
      unused = builtins.seq (eval {
        type = T.either (F (q // { emptyValue = throw "unused"; })) T.int;
      } [ (_: off) ]) true;
      defined =
        (eval { type = T.either (F (q // { emptyValue = throw "defined"; })) T.int; } [ (_: [ ]) ])
          0;
      inherited = call (F (N.addCheck (N.uniq (T.listOf sub)) (_: throw "default check")));
      lawful = call (N.uniq (F (N.uniq ((T.listOf sub) // { emptyValue.value = [ { p = 9; } ]; }))));
      plain = call (F q);
      direct = (eval { type = F q; } [ (_: off) ]) 1;
    };
  judge =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  read = stock: builtins.mapAttrs (_: judge) (run stock);
  answers = {
    lazy = [ ];
    nullable = [ ];
    nested = [ ];
    local = "EL";
  };
  expected = {
    stockResult = "WR";
    stockDefined = 3;
    unique = "EL";
    coerce = "EL";
    nested = "EL";
    inner = answers;
    outer = answers;
    coerced = answers;
    authored = nl.replicate 3 { own = 42; };
    plain = "EL";
    direct = [ ];
    unused = true;
    defined = [ ];
    inherited = [ ];
    lawful = [ { p = 9; } ];
  };
in
{
  flake.tests.written-function-result = {
    test-stock = {
      expr = read true;
      inherit expected;
    };
    test-native = {
      expr = read false;
      inherit expected;
    };
  };
}
