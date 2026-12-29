# A DEMANDED FAILURE AT A DEEP LEAF NAMES ITS PATH through the served record, whose declaring sites are read off the
# trie node the served tree descends (`lib/modules.nix` `serveOptions`). The leaf's own records are read first, so
# the refusal is the value's, at the leaf the walk reached. The value cells are `ci/tests/declaring-sites-trie.nix`.
{ genMerge, nixpkgsLib, ... }:
let
  L = nixpkgsLib;
  # The engine reports files for immediate children of _module.args.
  # Only anchor is a leaf. The pure group foo contributes no sites,
  # whether it occurs in one declaring module or in two.
  groupError =
    repeat:
    let
      option = L.mkOption {
        type = L.types.int;
        default = 7;
      };
      modules = [
        {
          _file = "owner";
          options._module.args.anchor = option;
        }
        {
          _file = "a";
          options._module.args.foo.x = option;
        }
      ]
      ++ L.optional repeat {
        _file = "b";
        options._module.args.foo.y = option;
      };
    in
    {
      expr = (genMerge.evalModuleTree { } modules).config;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `_module[.]args' is the engine's own, and its type does not support nested options, so it cannot be the parent of `_module[.]args[.]anchor', `_module[.]args[.]foo'; declared in owner$";
      };
    };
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
    test-groupSole = groupError false;
    test-groupRepeat = groupError true;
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
