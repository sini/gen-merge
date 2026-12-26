# THE SERVED AND STAMPED TREES READ A LEAF'S DECLARING SITES OFF THE TRIE NODE THEY DESCEND
# (`lib/modules.nix` `serveOptions`, `stampOptions`, `declaringSitesAt`'s `under`). A leaf's sites are the
# node the tree walk already holds, so these cells pin that the node is the leaf's own at a deep path:
#
# - `twin-*`: one fixture read on both engines, nixpkgs' `mkOption` and types, `expr` gen-merge's reading and
#   `expected` nixpkgs'. An option declared by two files five levels down, a once-declared sibling and a
#   shallower option: their `declarations`, `declarationPositions` (file, line, column), `loc` and name, read
#   from the evaluation's `options` and from a module's own `options` argument.
# - `stamped-*`: the declaration door (`declaredOptions`) states the same `declarations` and `loc`.
# - `sibling-*`: reading one leaf's records forces no sibling's value. The sibling's default throws when
#   forced, and its control forces it.
#
# The refusal naming a deep path is `ci/tests-error/declaring-sites-trie.nix`; the per-leaf cost, flat in depth,
# is `ci/tests-process.nix`'s `decl-sites-cost`.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  L = nixpkgsLib;
  TY = L.types;
  gm = genMerge;
  sentinel = "declaring-sites-trie: the undemanded sibling was forced";
  mods = [
    {
      _file = "a.nix";
      options.g.h.i.j = {
        x = L.mkOption {
          type = TY.str;
          default = "a";
        };
        y = L.mkOption {
          type = TY.str;
          default = throw sentinel;
        };
      };
    }
    {
      _file = "b.nix";
      options.g.h.i.j.x = L.mkOption { description = "x, again"; };
    }
    {
      _file = "c.nix";
      options.g.k = L.mkOption {
        type = TY.str;
        default = "c";
      };
    }
    (
      { options, ... }:
      {
        _file = "d.nix";
        options.seen = L.mkOption {
          type = TY.anything;
          default = {
            x = options.g.h.i.j.x.declarations;
            y = options.g.h.i.j.y.declarations;
            k = options.g.k.declarations;
          };
        };
      }
    )
  ];
  readRecord = o: {
    inherit (o) declarations loc;
    name = toString o;
    positions = map (p: { inherit (p) file line column; }) o.declarationPositions;
  };
  readEval =
    ev:
    let
      e = ev mods;
    in
    {
      x = readRecord e.options.g.h.i.j.x;
      y = readRecord e.options.g.h.i.j.y;
      k = readRecord e.options.g.k;
      arg = e.config.seen;
    };
  gen = readEval (gm.evalModuleTree { });
  nixpkgs = readEval (ms: L.evalModules { modules = ms; });
  stamped = gm.declaredOptions { } mods;
  served = (gm.evalModuleTree { } mods).options;
  forces = v: (builtins.tryEval (builtins.deepSeq v null)).success;
in
{
  flake.tests.declaring-sites-trie =
    builtins.listToAttrs (
      map (name: {
        name = "test-twin-${name}-equals-nixpkgs";
        value = {
          expr = gen.${name};
          expected = nixpkgs.${name};
        };
      }) (builtins.attrNames gen)
    )
    // {
      # the twin's own reading, stated: a deep twin agreeing on an empty list would agree on nothing
      test-twin-x-names-both-declaring-files = {
        expr = builtins.sort builtins.lessThan gen.x.declarations;
        expected = [
          "a.nix"
          "b.nix"
        ];
      };
      test-stamped-declarations-equal-served = {
        expr = map (o: { inherit (o) declarations loc; }) [
          stamped.g.h.i.j.x
          stamped.g.h.i.j.y
          stamped.g.k
        ];
        expected = map (o: { inherit (o) declarations loc; }) [
          served.g.h.i.j.x
          served.g.h.i.j.y
          served.g.k
        ];
      };
      test-sibling-unforced-when-a-leaf-is-read = {
        expr = forces (readRecord served.g.h.i.j.x) && forces (readRecord served.g.h.i.j.y);
        expected = true;
      };
      # the control: the sibling's sentinel fires where its value is demanded
      test-sibling-control-value-forced-throws = {
        expr = forces served.g.h.i.j.y.value;
        expected = false;
      };
    };
}
