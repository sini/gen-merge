# `canNest` spells `isNesting` and `declaredWrapped`'s reading inline (its docblock says why), so the two texts must
# read the same fields in the same order. `cannest-walk.nix` pins `canNest`'s answers, which catches an edit to the
# walk; this cell catches an edit to either side by comparing the walk with one over the LIVE `isNesting` and
# `declaredWrapped`: `rebuildClosed.walk` descends exactly `declaredWrapped`, and asked for a nesting record it is
# `canNest`'s walk except at exhaustion, where it answers `false` and `canNest` answers `true`. So the two are compared
# where neither walk exhausts: every shape of `_fixtures/cannest-shapes.nix` but the two self-referential JSON values,
# and four records for the presence arm, at depths 0..24 below nixpkgs' `listOf`, in the three contexts
# `cannest-walk.nix` reads. Each answer is read through `tryEval`, so a throw on one side and an answer on the other
# disagrees.
{
  genMerge,
  interface,
  nixpkgsLib,
  ...
}:
let
  np = nixpkgsLib.types;
  inherit (import ./_fixtures/cannest-shapes.nix { inherit genMerge nixpkgsLib; }) shapes sub npDeep;
  # the two shapes whose walk exhausts at every depth (nixpkgs' `types.json` shape) are left out; the presence arm's
  # records are added, since a shape stating one of `isNesting`'s two fields without the other separates its spellings
  decided =
    removeAttrs shapes [
      "elemJson"
      "jsonValue"
    ]
    // {
      nestsAlone = np.str // {
        nests = { };
      };
      threadedAlone = np.str // {
        mergeDefs.threaded = null;
      };
      nestingBoth = np.str // {
        nests = { };
        mergeDefs.threaded = null;
      };
      threadedForeign = np.str // {
        __threadedForeign = true;
      };
    };
  live = interface.rebuildClosed.walk "at" (x: interface.isNesting x || x ? __threadedForeign);
  read =
    f: x:
    let
      r = builtins.tryEval (f x);
    in
    if r.success then r.value else "throws";
  depths = builtins.genList (k: k) 25;
  contexts = s: {
    alone = map (k: npDeep k s) depths;
    beside = map (k: np.either np.str (npDeep k s)) depths;
    first = map (k: np.either (npDeep k s) sub) depths;
  };
  readings = builtins.concatLists (
    builtins.attrValues (
      builtins.mapAttrs (
        name: s:
        builtins.concatLists (
          builtins.attrValues (
            builtins.mapAttrs (
              ctx: xs:
              builtins.genList (
                k:
                let
                  x = builtins.elemAt xs k;
                in
                {
                  at = "${name}.${ctx}.${toString k}";
                  canNest = read interface.canNest x;
                  declared = read live x;
                }
              ) (builtins.length xs)
            ) (contexts s)
          )
        )
      ) decided
    )
  );
  outcomes = map (r: r.canNest) readings;
in
{
  flake.tests.cannest-readings = {
    test-canNest-reads-as-isNesting-and-declaredWrapped-read-where-neither-walk-exhausts = {
      expr = map (r: r.at) (builtins.filter (r: r.canNest != r.declared) readings);
      expected = [ ];
    };
    # the comparison is not vacuous: it meets both answers and a throw, over every decided shape and context
    test-the-comparison-meets-both-answers-and-a-throw = {
      expr = {
        readings = builtins.length readings;
        true = builtins.elem true outcomes;
        false = builtins.elem false outcomes;
        throws = builtins.elem "throws" outcomes;
      };
      expected = {
        readings = 28 * 3 * 25;
        true = true;
        false = true;
        throws = true;
      };
    };
  };
}
