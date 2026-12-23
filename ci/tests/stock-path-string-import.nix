# ONE FILE IMPORTED TWICE BY ITS PATH'S TEXT, at one level of the stock surface (nixpkgs' `lib.evalModules` on the
# seam). nixpkgs keys a string-named file by that text, so the two imports are one module and its option is declared
# once. A level whose key test reads a path but not a path string keeps both entries, and the second declaration
# refuses. No other cell holds two string-named imports of one file at one level; the once-imported set is the control.
{ modulesShLib, ... }:
let
  L = modulesShLib;
  f = toString ./_fixtures/stock-string-import.nix;
  x =
    imports:
    let
      v = (L.evalModules { modules = [ { inherit imports; } ]; }).config.x;
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
in
{
  flake.tests.stock-path-string-import = {
    test-a-file-imported-once-by-its-text-serves = {
      expr = x [ f ];
      expected = 1;
    };
    test-a-file-imported-twice-by-its-text-is-one-module = {
      expr = x [
        f
        f
      ];
      expected = 1;
    };
    test-the-text-is-a-path-string = {
      expr = builtins.isString f && builtins.substring 0 1 f == "/";
      expected = true;
    };
  };
}
