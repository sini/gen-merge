# A `canNest` a type states is read exactly as the base lib reads it (`ci/tests/cannest-held.nix`): a bool as written,
# and an attrset, which is no answer, refused by the evaluator where the walk reads it as one. The engine's own held
# answer lives under a name of its own (`importedTypeWalkFuel`, `lib/interface.nix`), so no shape a type states under
# `canNest` is read as the engine's: an author's own type and a foreign (nixpkgs) type carrying an attrset there
# refuse as they did before the cache, a mistyped or ill-typed one included. The engine's own field refuses, by
# name, any shape the engine does not write.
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
    # mistyped and ill-typed attrsets under `canNest`: the base lib's refusal, as every attrset there
    test-a-mistyped-key-under-cannest-is-refused-as-before = {
      expr = fold (deep // { canNest.fuell = 1; });
      expectedError = notABool;
    };
    test-a-string-fuel-under-cannest-is-refused-as-before = {
      expr = fold (deep // { canNest.fuel = "3"; });
      expectedError = notABool;
    };
    test-a-null-fuel-under-cannest-is-refused-as-before = {
      expr = fold (deep // { canNest.fuel = null; });
      expectedError = notABool;
    };
    # the engine's own field in a shape it does not write is refused by name
    test-an-unwritten-shape-of-the-engine-s-answer-is-refused-by-name = {
      expr = fold (deep // { importedTypeWalkFuel.fuell = 1; });
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option type `listOf' states `importedTypeWalkFuel', the walk's answer the engine holds, in a shape the engine does not write";
      };
    };
    # a foreign container carrying a height-shaped `canNest` field
    test-a-foreign-height-under-cannest-is-refused-as-before = {
      expr = fold (np.attrsOf (np.listOf np.str) // { canNest.fuel = 1; });
      expectedError = notABool;
    };
  };
}
