# A `canNest` a type states is read exactly as the base lib reads it (`ci/tests/cannest-held.nix`): a bool as written,
# and an attrset, which is no answer, refused by the evaluator where the walk reads it as one. The engine's own held
# answer lives under a name of its own (`importedTypeWalkFuel`, `lib/interface.nix`), so no shape a type states under
# `canNest` is read as the engine's: an author's own type and a foreign (nixpkgs) type carrying an attrset there
# refuse as they did before the cache.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  np = nixpkgsLib.types;
  deep = np.listOf (np.listOf np.str);
  fold =
    ty:
    builtins.deepSeq
      (gm.evalModuleTree { } [
        { options.h = gm.mkOption { type = ty; }; }
        { config.h = [ [ "x" ] ]; }
      ]).config.h
      null;
  notABool = {
    type = "TypeError";
    msg = "^expected a Boolean but found a set";
  };
in
{
  flake.testsError.cannest-held-shape = {
    # an author's type stating a height-shaped `canNest`
    test-an-authored-height-under-cannest-is-refused-as-before = {
      expr = fold (deep // { canNest.fuel = 1; });
      expectedError = notABool;
    };
    # an author's type stating the engine's `true` shape under `canNest`
    test-an-authored-empty-set-under-cannest-is-refused-as-before = {
      expr = fold (deep // { canNest = { }; });
      expectedError = notABool;
    };
    # a foreign container carrying a height-shaped `canNest` field
    test-a-foreign-height-under-cannest-is-refused-as-before = {
      expr = fold (np.attrsOf (np.listOf np.str) // { canNest.fuel = 1; });
      expectedError = notABool;
    };
  };
}
