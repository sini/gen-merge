# `canNest`'s walk, read at every fuel over the records each of its readings reaches: the shapes `declaredWrapped`
# separates (a record stating `carries`, one stating roles in `nestedTypes`, one evaluating its own roles, one stating
# only an `elemType`, a leaf), list-valued roles, roles that throw, a `nestedTypes` that is no attribute set, and the
# forcing order beside a sibling. Each shape is met `k` levels below nixpkgs' `listOf` (fuel 32 - k at the shape) in three
# contexts: alone, as the right member of an `either` whose left member answers `false`, and as the left member of an
# `either` whose right member is a gen nesting type. Every answer is read through `tryEval`, so a
# throw is an outcome compared like a value. The expected table is the walk's own at gen-merge 91016a2, pinned.
{
  genMerge,
  interface,
  nixpkgsLib,
  ...
}:
let
  np = nixpkgsLib.types;
  inherit (import ./_fixtures/cannest-shapes.nix { inherit genMerge nixpkgsLib; }) shapes sub npDeep;
  depths = builtins.genList (k: k) 35;
  readT =
    x:
    let
      r = builtins.tryEval (interface.canNest x);
    in
    if r.success then r.value else "throws";
  grid = s: {
    alone = map (k: readT (npDeep k s)) depths;
    beside = map (k: readT (np.either np.str (npDeep k s))) depths;
    first = map (k: readT (np.either (npDeep k s) sub)) depths;
  };
in
{
  flake.tests.cannest-walk = {
    test-the-walk-answers-as-at-91016a2-over-every-reading-and-fuel = {
      expr = builtins.mapAttrs (_: grid) shapes;
      expected = builtins.fromJSON (builtins.readFile ./cannest-walk-expected.json);
    };
  };
}
