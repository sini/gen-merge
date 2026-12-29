{
  genMerge,
  nixpkgsLib,
  modulesShLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  s = nixpkgsLib.types;
  stock = modules: nixpkgsLib.evalModules { inherit modules; };
  gen = gm.evalModuleTree { };
  seam = modules: modulesShLib.evalModules { inherit modules; };
  check = {
    __functor = _: _: true;
    isV2MergeCoherent = true;
  };
  form = v2: {
    inherit v2;
    __functor =
      self: loc: defs:
      (self.v2 { inherit loc defs; }).value;
  };
  base = nixpkgsLib.mkOptionType {
    name = "lazyCount";
    inherit check;
    merge = form (a: {
      headError = null;
      valueMeta = { };
      value = {
        count = builtins.length a.defs;
        items = map (d: d.value) a.defs;
      };
    });
  };
  lazyType = base // {
    typeMerge = _: base;
  };
  twice =
    run: ty:
    (run (builtins.genList (_: { options.o = nixpkgsLib.mkOption { type = ty; }; }) 2)).options.o.type;
  general =
    extra:
    let
      d = t.defineType (
        lazyType
        // {
          typeMerge =
            _:
            t.either t.int t.str
            // {
              inherit check;
              inherit (base) merge;
            };
        }
        // extra
      );
    in
    d.typeMerge d.functor;
  verified = {
    verify = _: null;
  };
  join = base // {
    check = _: true;
    typeMerge = _: join;
  };
  types = {
    once = t.defineType lazyType;
    stockTwice = twice stock (s.addCheck lazyType (_: true));
    twice = twice stock (t.defineType lazyType);
    twiceAc = twice stock (t.defineType (s.addCheck lazyType (_: true)));
    twiceV = twice stock (t.defineType (lazyType // verified));
    twiceGen = twice gen (t.defineType lazyType);
    general = general { };
    generalV = general verified;
    seamFix =
      (seam [
        {
          options.o = modulesShLib.mkOption {
            type = lazyType // {
              getSubModules = [ ];
              substSubModules = _: lazyType;
            };
          };
        }
      ]).options.o.type;
    incoherent = twice gen (base // { typeMerge = _: join; });
  };
  wrap =
    merge:
    s.str
    // {
      name = "wrapper";
      inherit check;
      merge = form merge;
    };
  selfRef =
    ty:
    (stock [
      ({ config, ... }: {
        options.o = nixpkgsLib.mkOption {
          type = wrap (
            a:
            ty.merge.v2 (
              a
              // {
                defs = map (d: if config.o.count > 1 then d // { value = "many"; } else d) a.defs;
              }
            )
          );
        };
        config.o = "one";
      })
    ]).config.o;
  read =
    ty:
    (stock [
      { options.o = nixpkgsLib.mkOption { type = ty; }; }
      { config.o = "one"; }
    ]).config.o;
  observe =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then r.value else "REFUSED";
  union =
    run: mode:
    let
      counted = base // {
        merge = form (a: {
          headError = null;
          valueMeta = { };
          value = if mode == "selected" then throw "selected computation" else builtins.length a.defs;
        });
        typeMerge = _: counted;
      };
      first = s.addCheck counted (x: x != "bad") // {
        typeMerge = _: counted;
      };
      other = s.addCheck counted (x: x != "other") // {
        typeMerge = _: other;
      };
      met =
        (run [
          {
            options.o = nixpkgsLib.mkOption {
              type = other // {
                typeMerge = _: first;
              };
            };
          }
          { options.o = nixpkgsLib.mkOption { type = first; }; }
        ]).options.o.type;
      member = wrap (
        a:
        met.merge.v2 (
          a
          // {
            defs = [
              {
                file = "first";
                value =
                  if
                    builtins.elem mode [
                      "reject"
                      "reverse"
                      "throwValue"
                    ]
                  then
                    "bad"
                  else
                    "good";
              }
              (
                if mode == "throwValue" then
                  {
                    file = "last";
                    value = throw "value";
                  }
                else if
                  builtins.elem mode [
                    "valid"
                    "selected"
                  ]
                then
                  {
                    file = "last";
                    value = "good";
                  }
                else
                  throw "record"
              )
            ];
          }
        )
      );
    in
    observe (read (if mode == "reverse" then s.either s.str member else s.either member s.str));
  strictJoin = base // {
    check = x: x != "bad";
    typeMerge = _: strictJoin;
  };
  coherentJoin = base // {
    typeMerge = _: coherentJoin;
  };
  veto = s.addCheck base (x: x != "bad") // {
    typeMerge = _: coherentJoin;
  };
  headChecks =
    ty:
    let
      accepts =
        def:
        observe (
          (ty.merge.v2 {
            loc = [ "o" ];
            defs = [ def ];
          }).headError == null
        );
    in
    {
      good = accepts {
        file = "f";
        value = "good";
      };
      bad = accepts {
        file = "f";
        value = "bad";
      };
      demanded = accepts (throw "record");
    };
  checked = {
    good = true;
    bad = false;
    demanded = "REFUSED";
  };
  answer = {
    count = 1;
    items = [ "one" ];
  };
in
{
  flake.tests.carried-demand = {
    test-lone-definition-keeps-the-carried-check = {
      expr = headChecks (twice stock (t.defineType veto));
      expected = checked;
    };
    test-lone-definition-keeps-the-owed-check = {
      expr = headChecks (twice gen veto);
      expected = checked;
    };
    test-lone-definition-keeps-the-joins-own-check = {
      expr = headChecks (twice gen (base // { typeMerge = _: strictJoin; }));
      expected = checked;
    };
    test-self-reference = {
      expr = builtins.mapAttrs (_: selfRef) types;
      expected = builtins.mapAttrs (_: _: answer) types;
    };
    test-throwing-definition = {
      expr = builtins.mapAttrs (
        _: ty:
        (ty.merge.v2 {
          loc = [ "o" ];
          defs = [ (throw "unread definition") ];
        }).value.count
      ) types;
      expected = builtins.mapAttrs (_: _: 1) types;
    };
    # Stock drops the rejecting check at the meet. Gen keeps it and falls through to str.
    test-union-rejected-first = {
      expr = {
        gen = union gen "reject";
        stock = union stock "reject";
      };
      expected = {
        gen = "one";
        stock = 2;
      };
    };
    test-union-reversed = {
      expr = union gen "reverse";
      expected = "one";
    };
    test-union-selected-throw = {
      expr = union gen "selected";
      expected = "REFUSED";
    };
    test-union-no-earlier-rejection = {
      expr = union gen "unread";
      expected = "REFUSED";
    };
    test-union-valid = {
      expr = union gen "valid";
      expected = 2;
    };
    test-union-throwing-value = {
      expr = union gen "throwValue";
      expected = "one";
    };
  };
}
