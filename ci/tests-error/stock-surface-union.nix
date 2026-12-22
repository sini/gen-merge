# ONE OPTION DECLARED TWICE BY NATIVE NESTING TYPES over a module set whose declarations read `config`: the union stays
# native and refuses by name, in both declaration orders, under the native root and the seam's stock root. A union
# with a stock-surface partner is the partner's join and takes nixpkgs' outcome, an abort, so it is a process cell
# (`../tests-process-stock-cells.nix`); the sets both surfaces serve are `../tests/stock-surface-union.nix`.
# A type stating `nests.stock = true` is an ordinary author key and names no surface: it refuses as natively.
{
  genMergeWithLib,
  modulesShLib,
  ...
}:
let
  L = modulesShLib;
  gm = genMergeWithLib modulesShLib;
  configRead = {
    type = "ThrownError";
    msg = "^gen-merge: a module read `config' while its own declarations were being folded, and the declaration stratum does not consume the value stratum's output.*";
  };
  tA =
    { lib, ... }:
    {
      options.to = lib.mkOption {
        type = lib.types.int;
        default = 1;
      };
      options.flag = lib.mkOption { default = true; };
    };
  n1 =
    { config, lib, ... }:
    {
      options =
        if config.flag then
          {
            extra = lib.mkOption {
              type = lib.types.int;
              default = 3;
            };
          }
        else
          { };
    };
  pairs = {
    evaluation-evaluation = {
      a =
        (gm.evalModuleTree { } [
          tA
          n1
        ]).type;
      b = (gm.evalModuleTree { } [ ]).type;
    };
    submodule-submodule = {
      a = gm.types.submodule {
        imports = [
          tA
          n1
        ];
      };
      b = gm.types.submodule { };
    };
  };
  libOf = {
    native = gm;
    stock = L;
  };
  roots = {
    native = ms: (gm.evalModuleTree { } ms).config;
    stock = ms: (L.evalModules { modules = ms; }).config;
  };
  read = c: builtins.deepSeq (builtins.removeAttrs c.s [ "_module" ]) null;
  cell =
    p: r: n1First:
    let
      ad = {
        options.s = libOf.${r}.mkOption {
          type = pairs.${p}.a;
          default = { };
        };
      };
      bd = {
        options.s = libOf.${r}.mkOption { type = pairs.${p}.b; };
      };
    in
    read (
      roots.${r} (
        if n1First then
          [
            ad
            bd
          ]
        else
          [
            bd
            ad
          ]
      )
    );
in
{
  flake.testsError.stock-surface-union =
    builtins.listToAttrs (
      builtins.concatMap (
        p:
        builtins.concatMap (r: [
          {
            name = "test-native-${p}-reading-config-first-under-the-${r}-root-refuses-natively";
            value = {
              expr = cell p r true;
              expectedError = configRead;
            };
          }
          {
            name = "test-native-${p}-reading-config-second-under-the-${r}-root-refuses-natively";
            value = {
              expr = cell p r false;
              expectedError = configRead;
            };
          }
        ]) (builtins.attrNames roots)
      ) (builtins.attrNames pairs)
    )
    // {
      test-a-type-stating-nests-stock-refuses-natively = {
        expr =
          let
            t = gm.types.submodule {
              imports = [
                tA
                n1
              ];
            };
          in
          read
            (gm.evalModuleTree { } [
              {
                options.s = gm.mkOption {
                  type = t // {
                    nests = t.nests // {
                      stock = true;
                    };
                  };
                  default = { };
                };
              }
            ]).config;
        expectedError = configRead;
      };
    };
}
