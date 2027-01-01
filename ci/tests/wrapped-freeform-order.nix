{ genMerge, nixpkgsLib, ... }:
let
  np = nixpkgsLib;
  stock = np.types;
  gen = genMerge.types;
  union =
    t:
    t.oneOf [
      t.bool
      t.int
      t.str
      (t.attrsOf t.anything)
      (t.listOf t.anything)
    ];
  evaluate =
    type: nested: modules:
    let
      run = ms: (np.evalModules { modules = ms; }).config;
      freeform = [ { freeformType = type; } ] ++ modules;
    in
    builtins.removeAttrs (
      if nested then
        (run [
          {
            options.scope = np.mkOption {
              type = stock.submodule { imports = freeform; };
              default = { };
            };
          }
        ]).scope
      else
        run freeform
    ) [ "_module" ];
  wrappers = {
    plain = x: x;
    after = np.mkAfter;
    before = np.mkBefore;
    order = np.mkOrder 777;
  };
  cases = wrap: {
    single = [ { config = wrap { b = false; }; } ];
    colliding = [
      { config = wrap { b = [ 1 ]; }; }
      { config.b = [ 3 ]; }
    ];
    disjoint = [
      { config = wrap { c = 1; }; }
      { config.b = 3; }
    ];
    nestedOrder = [ { config = wrap (np.mkBefore { b = false; }); } ];

  };
  split = {
    orderKeys = [
      { config._type = "order"; }
      {
        config = {
          priority = 200;
          content.b = 4;
        };
      }
    ];

  };
  cells =
    name: modules:
    builtins.listToAttrs (
      map
        (where: {
          name = "test-${where}-${name}";
          value = {
            expr = evaluate (union gen) (where == "submodule") modules;
            expected = evaluate stock.toml (where == "submodule") modules;
          };
        })
        [
          "root"
          "submodule"
        ]
    );
  rank = np.mkOptionType {
    name = "order-rank";
    check = _: true;
    merge = _: defs: (builtins.head defs) ? priority;
  };
  rankModules = [
    { options.x = np.mkOption { type = rank; }; }
    { config.x._type = "order"; }
  ];
in
{
  flake.tests.wrapped-freeform-config = builtins.foldl' (a: b: a // b) { } (
    (np.mapAttrsToList cells split)
    ++ np.concatLists (
      np.mapAttrsToList (
        name: wrap: np.mapAttrsToList (sample: cells "${name}-${sample}") (cases wrap)
      ) wrappers
    )
  );
  flake.tests.wrapped-freeform-order.test-bare-order-tag-does-not-carry-rank = {
    expr = {
      gen = (genMerge.evalModuleTree { } rankModules).config.x;
      stock = (np.evalModules { modules = rankModules; }).config.x;
    };
    expected = {
      gen = false;
      stock = true;
    };
  };
  # nixpkgs aborts here, Gen serves the data as written.
  flake.tests.wrapped-freeform-order.test-bare-order-tag-is-data = {
    expr =
      (genMerge.evalModuleTree { } [
        { options.x = np.mkOption { type = gen.anything; }; }
        { config.x._type = "order"; }
      ]).config.x;
    expected = {
      _type = "order";
    };
  };
}
