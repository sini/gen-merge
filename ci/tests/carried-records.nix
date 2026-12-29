{
  genMerge,
  nixpkgsLib,
  modulesShLib,
  ...
}:
let
  observe =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then r.value else "REFUSED";
  free =
    lib: run: reuse: key:
    let
      s = lib.types;
      ty = s.addCheck (s.attrsOf (s.submodule { options.a = lib.mkOption { type = s.int; }; })) (
        x: !(x ? zz)
      );
    in
    observe
      (run [
        ({ options, ... }: {
          options.o = lib.mkOption {
            type = ty;
            default = { };
          };
          options.p = lib.mkOption {
            type = s.submodule { freeformType = if reuse then options.o.type else ty; };
          };
        })
        { p.${key}.a = 1; }
      ]).config.p;
  routes = read: {
    expr = {
      reused = read true "zz";
      inline = read false "zz";
      goodReuse = read true "ok";
      goodInline = read false "ok";
    };
    expected = {
      reused = "REFUSED";
      inline.zz.a = 1;
      goodReuse.ok.a = 1;
      goodInline.ok.a = 1;
    };
  };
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
      value.count = builtins.length a.defs;
    });
  };
  lazyType = base // {
    typeMerge = _: base;
  };
  door = genMerge.types.defineType lazyType;
  twice =
    run: ty:
    (run (builtins.genList (_: { options.o = nixpkgsLib.mkOption { type = ty; }; }) 2)).options.o.type;
  stock = modules: nixpkgsLib.evalModules { inherit modules; };
  gen = genMerge.evalModuleTree { };
  count =
    ty:
    observe
      (stock [
        {
          options.o = nixpkgsLib.mkOption {
            type = nixpkgsLib.types.str // {
              inherit check;
              merge = form (a: ty.merge.v2 (a // { defs = map (_: throw "unread definition") a.defs; }));
            };
          };
        }
        { config.o = "one"; }
      ]).config.o.count;
in
{
  flake.tests.carried-records = {
    # Stock serves even the key rejected by addCheck on both freeform routes.
    test-stock-freeform = {
      expr = (routes (free nixpkgsLib stock)).expr;
      expected = {
        reused.zz.a = 1;
        inline.zz.a = 1;
        goodReuse.ok.a = 1;
        goodInline.ok.a = 1;
      };
    };
    test-gen-freeform = routes (free nixpkgsLib gen);
    test-seam-freeform = routes (
      free modulesShLib (modules: modulesShLib.evalModules { inherit modules; })
    );
    # Open defect c5k6t. Counting definitions should leave their contents unread.
    test-open-c5k6t-throwing-definition = {
      expr = {
        plain = count (twice stock lazyType);
        once = count door;
        twiceStock = count (twice stock door);
        twiceGen = count (twice gen door);
      };
      expected = {
        plain = 1;
        once = 1;
        twiceStock = "REFUSED";
        twiceGen = "REFUSED";
      };
    };
  };
}
