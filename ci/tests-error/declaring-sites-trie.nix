# A DEMANDED FAILURE AT A DEEP LEAF NAMES ITS PATH through the served record, whose declaring sites are read off the
# trie node the served tree descends (`lib/modules.nix` `serveOptions`). The leaf's own records are read first, so
# the refusal is the value's, at the leaf the walk reached. The value cells are `ci/tests/declaring-sites-trie.nix`.
{ genMerge, nixpkgsLib, ... }:
let
  L = nixpkgsLib;
  served =
    (genMerge.evalModuleTree { } [
      {
        _file = "a.nix";
        options.g.h.i.j = {
          u = L.mkOption { type = L.types.str; };
          x = L.mkOption {
            type = L.types.str;
            default = "a";
          };
        };
      }
    ]).options.g.h.i.j;
in
{
  flake.testsError.declaring-sites-trie = {
    test-deep-undefined-leaf-names-its-path = {
      expr = builtins.seq (builtins.deepSeq [
        served.u.declarations
        served.u.loc
        served.x.declarations
      ] null) served.u.value;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `g[.]h[.]i[.]j[.]u' is used but not defined$";
      };
    };
  };
}
