{ genMergeWithScope, genScope, ... }:
let
  refuses = scope: reason: {
    expr = builtins.deepSeq (genMergeWithScope scope).evalModuleTree null;
    expectedError = {
      type = "ThrownError";
      msg = "^gen-merge: declares a `scope' " + reason + "$";
    };
  };
in
{
  flake.testsError.nested-cursor = {
    test-old-scope = refuses (removeAttrs genScope [
      "ntaCursor"
    ]) "with no ntaCursor — the evaluator terms this engine drives the module-tree knot through";
    test-bad-cursor = refuses (genScope // { ntaCursor = 42; }) "whose ntaCursor cannot be applied";
  };
}
