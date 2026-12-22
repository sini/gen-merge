# THE SERVED TREE'S DECLARING SITES. The entries `declaringSitesAt` builds for the served `options` and for the
# stratum-1 door carry each module's `content`, and the trie and `declarationPositions` read the options off it, so
# those entries allocate no `options` thunk (`lib/modules.nix`). Each cell reads what those readers produce for the
# served `options`, on the engine and on nixpkgs' `evalModules` over the same modules, so a served-tree reader that
# loses an entry's options, or reads the wrong ones, reds here. The stratum-1 door's stamped tree is not read here; its
# oracle is `declared-options-door.nix`:
#   redeclared-leaf   a leaf two modules declare: its `declarations` and `declarationPositions` (one per declaring
#                     module, in nixpkgs' order) and the value the two declarations fold
#   stock-root        a stock submodule root one module declares, beside a leaf: the root's positions, declarations
#                     and the module set its type states, located at the declaring file
{ evalRequest, nixpkgsLib, ... }:
let
  nl = nixpkgsLib;
  caught =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  # the engine's value path and nixpkgs' `evalModules` on one module list, read by one function
  both = ms: rd: [
    (caught (
      rd (evalRequest {
        modules = ms;
      })
    ))
    (caught (rd (nl.evalModules { modules = ms; })))
  ];
  positions =
    o:
    map (p: {
      inherit (p) line column;
      file = baseNameOf p.file;
    }) o.declarationPositions;
  reduced =
    r:
    if r == "refused" then
      r
    else
      builtins.mapAttrs (
        n: v: if n == "positions" || n == "leafPositions" then map (p: p.file) v else v
      ) r;
  stockSub = nl.types.submodule {
    options.x = nl.mkOption {
      type = nl.types.int;
      default = 2;
    };
  };
in
{
  flake.tests.served-sites = {
    test-redeclared-leaf =
      let
        read = r: {
          declarations = r.options.p.q.declarations;
          positions = positions r.options.p.q;
          value = r.config.p.q;
        };
        arms = both [
          {
            _file = "e1.nix";
            options.p.q = nl.mkOption {
              type = nl.types.int;
              default = 1;
            };
          }
          {
            _file = "e2.nix";
            options.p.q = nl.mkOption { description = "again"; };
            config.p.q = 2;
          }
        ] read;
      in
      {
        # `agree` compares every field, positions' lines and columns included, with nixpkgs; `engine` pins what both
        # read, with each position reduced to its file so a reformat of this file moves no expectation
        expr = {
          agree = builtins.elemAt arms 0 == builtins.elemAt arms 1;
          engine = reduced (builtins.elemAt arms 0);
        };
        expected = {
          agree = true;
          engine = {
            declarations = [
              "e2.nix"
              "e1.nix"
            ];
            positions = [
              "served-declaration-sites.nix"
              "served-declaration-sites.nix"
            ];
            value = 2;
          };
        };
      };
    test-stock-root =
      let
        read = r: {
          declarations = r.options.r.declarations;
          positions = positions r.options.r;
          leafPositions = positions r.options.n.s;
          files = map (m: m._file or "<nofile>") r.options.r.type.getSubModules;
          value = r.config.r;
        };
        arms = both [
          {
            _file = "one.nix";
            options.r = nl.mkOption {
              type = stockSub;
              default = { };
            };
            options.n.s = nl.mkOption {
              type = nl.types.str;
              default = "s";
            };
          }
        ] read;
      in
      {
        # `agree` compares every field, positions' lines and columns included, with nixpkgs; `engine` pins what both
        # read, with each position reduced to its file so a reformat of this file moves no expectation
        expr = {
          agree = builtins.elemAt arms 0 == builtins.elemAt arms 1;
          engine = reduced (builtins.elemAt arms 0);
        };
        expected = {
          agree = true;
          engine = {
            declarations = [ "one.nix" ];
            positions = [ "served-declaration-sites.nix" ];
            leafPositions = [ "served-declaration-sites.nix" ];
            files = [ "one.nix" ];
            value = {
              x = 2;
            };
          };
        };
      };
  };
}
