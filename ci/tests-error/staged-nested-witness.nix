# THE STAGED WITNESSES AT A NESTED POSITION, on the native surface. Each staged refusal below is pinned twice
# over one module set: once as a root `evalModuleTree` evaluation and once as the interior of a gen
# `types.submodule` option under one, so the nested evaluation is the engine's own, at a non-empty prefix. A
# change confined to nested evaluations (the staged passes skipped below the root, say) is green on every root
# cell and red here. The same sets through nixpkgs' `lib.evalModules` (the seam, `modulesShLib`) are the
# nixpkgs-compatible surface, which takes nixpkgs' own outcome: `../tests/staged-stock-surface.nix` pins the
# ones nixpkgs serves.
{
  genMerge,
  modulesShLib,
  ...
}:
let
  L = modulesShLib;
  inherit (L) mkOption;
  gm = genMerge;
  sets = import ../tests/_fixtures/staged-nested-sets.nix { inherit L gm; };
  configRead = {
    type = "ThrownError";
    msg = "^gen-merge: a module read `config' while its own declarations were being folded, and the declaration stratum does not consume the value stratum's output.*";
  };
  pkgsRead = {
    type = "ThrownError";
    msg = "^gen-merge: a module read the module argument `pkgs' while its own declarations were being folded.*";
  };
  isDefinedRead = {
    type = "ThrownError";
    msg = "^gen-merge: a gen option record does not answer `isDefined'.*";
  };
  expected = {
    valcyc = configRead;
    gcyc = configRead;
    gcycn = configRead;
    alcyc2 = configRead;
    alcyc2g = configRead;
    npcyc2 = configRead;
    npdef2 = pkgsRead;
    catchdeclg = configRead;
    catchdeclgctl = configRead;
    gcycdis = isDefinedRead;
    alctrlg = isDefinedRead;
    gctrl = isDefinedRead;
  };
  read = c: builtins.deepSeq { inherit (c) p z; } null;
  root = mods: read (gm.evalModuleTree { } mods).config;
  nested =
    mods:
    read
      (gm.evalModuleTree { } [
        {
          options.sub = mkOption {
            type = gm.types.submodule { imports = mods; };
            default = { };
          };
        }
      ]).config.sub;
in
{
  flake.testsError.staged-nested-witness = builtins.listToAttrs (
    builtins.concatMap (n: [
      {
        name = "test-${n}-refuses-at-the-root";
        value = {
          expr = root sets.${n};
          expectedError = expected.${n};
        };
      }
      {
        name = "test-${n}-refuses-nested";
        value = {
          expr = nested sets.${n};
          expectedError = expected.${n};
        };
      }
    ]) (builtins.attrNames sets)
  );
}
