# A freeform merge receives pieces, including property wrappers. A check on
# the author's whole definition cannot be applied to each piece in isolation.
{
  genMerge,
  nixpkgsLib,
  modulesShLib,
  ...
}:
let
  L = nixpkgsLib;
  s = L.types;
  engines = {
    stock = modules: L.evalModules { inherit modules; };
    seam = modules: modulesShLib.evalModules { inherit modules; };
    gen = genMerge.evalModuleTree { };
  };
  observe =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then r.value else "REFUSED";
  each = f: builtins.mapAttrs (_: run: observe (f run)) engines;
  all = value: builtins.mapAttrs (_: _: value) engines;
  checked =
    predicate:
    genMerge.types.defineType (
      s.addCheck (s.attrsOf (
        s.submodule {
          options.a = L.mkOption { type = s.int; };
        }
      )) predicate
    );
  atRoot =
    config:
    each (
      run:
      removeAttrs
        (run [
          {
            freeformType = checked (x: builtins.all (v: builtins.isAttrs v && v ? a) (builtins.attrValues x));
          }
          { inherit config; }
        ]).config
        [ "_module" ]
    );
  inside =
    value:
    each (
      run:
      (run [
        { options.o = L.mkOption { type = s.submodule { freeformType = checked (x: x ? name); }; }; }
        { config.o = value; }
      ]).config.o
    );
  good.k.a = 1;
  serves = config: {
    expr = atRoot config;
    expected = all good;
  };
  # A caller can erase the head after two declarations have met.
  twice =
    type:
    let
      merged =
        (L.evalModules {
          modules = builtins.genList (_: { options.o = L.mkOption { inherit type; }; }) 2;
        }).options.o.type;
      masked = merged // {
        merge = merged.merge // {
          v2 = args: (merged.merge.v2 args) // { headError = null; };
        };
      };
      read =
        ty: value:
        observe
          (L.evalModules {
            modules = [
              { options.o = L.mkOption { type = ty; }; }
              { config.o = value; }
            ];
          }).config.o;
    in
    {
      plain = read merged "bad";
      erased = read masked "bad";
      accepted = read masked 4;
    };
  clash =
    values:
    each (
      run:
      (run (
        [ { options.o = L.mkOption { type = s.nullOr (s.submodule { }); }; } ]
        ++ map (v: { config.o = v; }) values
      )).config.o
    );
in
{
  flake.tests.freeform-pieces = {
    test-plain = serves good;
    test-if-true = serves (L.mkIf true good);
    test-if-false-beside-good = serves (
      L.mkMerge [
        good
        (L.mkIf false { zz = 1; })
      ]
    );
    test-default = serves { k = L.mkDefault { a = 1; }; };
    test-invalid-submodule = {
      expr = atRoot { k = 1; };
      expected = all "REFUSED";
    };
    test-two-keys-of-one-definition = {
      expr = inside {
        name.a = 1;
        port.a = 2;
      };
      expected = all {
        name.a = 1;
        port.a = 2;
      };
    };
    # Open: the called merge also serves a whole value missing the required key.
    test-open-rejected-key-served = {
      expr = inside { port.a = 2; };
      expected = all { port.a = 2; };
    };
    # Open defect: masking a rejected head serves the invalid string.
    test-open-masked-twice-declared-union =
      let
        ty = s.either s.int s.bool;
        leaked = {
          plain = "REFUSED";
          erased = "bad";
          accepted = 4;
        };
      in
      {
        expr = {
          stock = twice ty;
          door = twice (genMerge.types.defineType ty);
        };
        expected = {
          stock = leaked;
          door = leaked;
        };
      };
    # Open defect: a mixed-null clash silently drops the non-null definition.
    # Stock refuses in both orders. The returned nulls are the defect.
    test-open-mixed-null-drops-submodule = {
      expr = map clash [
        [
          null
          { }
        ]
        [
          { }
          null
        ]
      ];
      expected = builtins.genList (_: {
        stock = "REFUSED";
        seam = null;
        gen = null;
      }) 2;
    };
  };
}
