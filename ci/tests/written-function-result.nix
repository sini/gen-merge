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
  behindFunction =
    stock: t:
    let
      sub = t.submodule {
        options.p = nl.mkOption {
          type = t.int;
          default = 7;
        };
      };
      co = N.coercedTo N.bool (_: throw "not coerced");
      off = nl.mkIf false [ ];

      eval =
        modules:
        (if stock then nl.evalModules { inherit modules; } else gm.evalModuleTree { } modules).config;
      call =
        outer: elem:
        let
          fn = outer (N.functionTo (t.lazyAttrsOf elem));
          u = t.either fn t.int;
          body = _: { e = off; };
          declared =
            ty: value:
            (eval [
              { options.o = nl.mkOption { type = ty; }; }
              { o = value; }
            ]).o;
          free =
            ty:
            (eval [
              { freeformType = ty; }
              { k = body; }
            ]).k;
          ask = f: judge ((f null).e);
        in
        {
          direct = ask (declared u body);
          nested = ask (declared (t.lazyAttrsOf fn) { k = body; }).k;
          lazy = ask (free (t.lazyAttrsOf fn));
          freeEither = ask (free (t.lazyAttrsOf u));
          attrs = ask (free (t.attrsOf fn));
          live = judge ((declared u (_: { })) null);
        };
      run = outer: {
        list = call outer (N.uniq (N.listOf sub));
        value = call outer (co (co sub));
      };
    in
    {
      unique = run N.uniq;
      coerced = run co;
    };
  rows =
    list: value:
    let
      allFive = v: {
        direct = v;
        nested = v;
        attrs = v;
        lazy = v;
        freeEither = v;
        live = { };
      };
      pair = {
        list = allFive list;
        value = allFive value;
      };
    in
    {
      unique = pair;
      coerced = pair;
    };
  lazyUnderUnion =
    t: eval:
    let
      sub = t.submodule {
        options.x = nl.mkOption {
          type = t.int;
          default = 9;
        };
      };
      list = t.listOf sub;
      co = N.coercedTo N.int (x: [ { inherit x; } ]);
      wrappers = [
        N.uniq
        co
      ];
      forms = [
        (x: t.either x t.int)
        (
          x:
          t.oneOf [
            t.int
            x
          ]
        )
      ];
      at =
        form: sibling: value:
        let
          modules = [
            { options.o = nl.mkOption { type = form (t.lazyAttrsOf value); }; }
            { config.o.k = nl.mkIf false (throw "inactive"); }
          ]
          ++ nl.optional sibling {
            options.z = nl.mkOption {
              type = t.int;
              default = 1;
            };
          };
        in
        (eval modules).config.o.k;
    in
    nl.concatMap (
      outer:
      nl.concatMap (
        inner:
        nl.concatMap (
          form:
          nl.concatMap
            (
              sibling:
              let
                wrap = l: outer (inner l);
                el = wrap (list // { emptyValue.value = "EL"; });
              in
              map (at form sibling) [
                el
                ((wrap list) // { emptyValue.value = "WR"; })
                (el // { emptyValue.value = "WR"; })
              ]
            )
            [
              false
              true
            ]
        ) forms
      ) wrappers
    ) wrappers;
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
    test-an-empty-key-below-an-unexposed-function = {
      expr = {
        stock = behindFunction true N;
        mounted = behindFunction true G;
        native = behindFunction false G;
      };
      expected = {
        stock = rows [ ] { p = 7; };
        mounted = rows [ ] { p = 7; };
        # Gen's own engine still refuses these unexposed reads.
        native = rows "REFUSED" "REFUSED";
      };
    };
    test-a-lazy-key-below-a-union-keeps-the-written-field = {
      expr = lazyUnderUnion G (gm.evalModuleTree { });
      expected = lazyUnderUnion N (modules: nl.evalModules { inherit modules; });
    };
    test-an-unknown-root-cannot-replace-a-written-empty-key =
      let
        co = N.coercedTo N.bool (_: throw "not coerced");
        shapes = nl.cartesianProduct {
          outer = [
            N.uniq
            co
            (x: N.uniq (co x))
            (x: co (N.uniq x))
          ];
          inner = [
            N.uniq
            co
          ];
          twice = [
            true
            false
          ];
          list = [
            true
            false
          ];
          inside = [
            true
            false
          ];
          lawful = [
            true
            false
          ];
        };
        sample =
          {
            outer,
            inner,
            twice,
            list,
            inside,
            lawful,
          }:
          let
            value =
              if !lawful then
                "written"
              else if list then
                [ { p = 9; } ]
              else
                { p = 9; };
            mark = x: x // { emptyValue = { inherit value; }; };
            runAt =
              t: eval:
              let
                sub = t.submodule {
                  options.p = nl.mkOption {
                    type = t.int;
                    default = 7;
                  };
                };
                leaf = if list then t.listOf sub else sub;
                item = if inside then inner (mark leaf) else mark (inner leaf);
                f = N.functionTo (t.lazyAttrsOf item);
                type = t.either (outer (if twice then N.functionTo f else f)) t.int;
                body = _: { k = nl.mkIf false (throw "inactive"); };
                fn =
                  (eval [
                    { options.o = nl.mkOption { inherit type; }; }
                    { o = if twice then (_: body) else body; }
                  ]).config.o;
              in
              ((if twice then fn null else fn) null).k;
          in
          runAt N (modules: nl.evalModules { inherit modules; }) == value
          && judge (runAt G (gm.evalModuleTree { })) == "REFUSED";
      in
      {
        expr = map sample shapes;
        expected = nl.replicate 128 true;
      };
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
