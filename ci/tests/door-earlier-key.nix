# A door declared before a gen-native type: the fold step's veto (`lib/modules.nix` `bandedLeaves`) is not asked where the
# key agrees, so the later type decides, as in nixpkgs, and the author's relation is never applied. The pairs are
# `_fixtures/door-earlier-key.nix`'s; the refusals and aborts, and the guard's conjuncts, are in
# `../tests-error-door-earlier-key.nix`. A served cell's expected value is nixpkgs' own evaluation of the same
# declarations, except where nixpkgs aborts.
{ genMerge, nixpkgsLib, ... }:
let
  cells = import ./_fixtures/door-earlier-key.nix {
    gm = genMerge;
    nl = nixpkgsLib;
  };
  gen =
    cell:
    let
      c = cells.${cell};
      r =
        (genMerge.evalModuleTree { } (
          map (t: { options.x = genMerge.mkOption { type = t; }; }) c.gen ++ map (d: { x = d; }) c.defs
        )).config.x;
    in
    builtins.deepSeq r r;
  twin =
    cell:
    let
      c = cells.${cell};
    in
    (nixpkgsLib.evalModules {
      modules =
        map (t: { options.x = nixpkgsLib.mkOption { type = t; }; }) c.twin ++ map (d: { x = d; }) c.defs;
    }).config.x;
  serves = cell: {
    expr = gen cell;
    expected = twin cell;
  };
in
{
  flake.tests.door-earlier-key = {
    # an `int` door before gen's `int`, its relation answering `null`, throwing or aborting: nixpkgs never asks it
    test-a-door-whose-relation-answers-null-before-gen-int-serves-as-nixpkgs = serves "d/null/PG";
    test-a-door-whose-relation-throws-before-gen-int-serves-as-nixpkgs = serves "d/throw/PG";
    test-a-door-whose-relation-aborts-before-gen-int-serves-as-nixpkgs = serves "d/abort/PG";
    # a renamed door's compatible relation is still asked, and it serves
    test-a-renamed-door-whose-relation-answers-int-before-gen-int-serves-as-nixpkgs = serves "e/compat/PG";
    # gen's `int` first: gen-native relations decide, the author's is not applied; nixpkgs aborts here, in the
    # door's relation, so the expected value is the base's own
    test-gen-int-before-an-aborting-door-serves-4 = {
      expr = gen "d/abort/GP";
      expected = 4;
    };
  };
}
