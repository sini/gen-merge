# THE GUARDED v2 VALUE'S REFUSAL TEXTS (`../tests/v2-value-guard.nix` holds the value cells). The guard forces the
# fold first, so a fold that refuses keeps its own words: a masked union over a rejected definition refuses with the
# union's text, not the head's. Only where the fold would serve (the breach record) is the head's text thrown, under
# the guard's own message. Red: throwing the head before forcing the fold replaces the first text with the second form.
{ nixpkgsLib, genMerge, ... }:
let
  gm = genMerge;
  t = gm.types;
  v2rec =
    f: b:
    b
    // {
      merge = {
        __functor =
          self: loc: defs:
          (self.v2 { inherit loc defs; }).value;
        v2 = f b;
      };
    };
  np =
    ty: v:
    builtins.deepSeq
      (nixpkgsLib.evalModules {
        modules = [
          { options.o = nixpkgsLib.mkOption { type = ty; }; }
          { o = v; }
        ];
      }).config.o
      null;
  rej = t.str // {
    verify = v: if v == "bad" then "REJ-BAD" else null;
  };
  hb = t.either t.int rej;
  maskV = v2rec (b: a: (b.merge.v2 a) // { headError = null; });
  brk = t.defineType ((t.either t.int t.str) // { check = _: false; });
  maskOverBrk = v2rec (
    _: a:
    let
      m = brk.merge.v2 a;
    in
    {
      headError = null;
      inherit (m) value;
      valueMeta = { };
    }
  ) (t.either t.int t.str);
in
{
  flake.testsError.v2-value-guard = {
    test-masked-union-keeps-the-folds-own-refusal = {
      expr = np (maskV hb) "bad";
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `o' has definitions no single `either' member accepts [(]`int' rejects .*; `string' rejects .*[)]$";
      };
    };
    test-masked-breach-refuses-with-the-heads-text = {
      expr = np maskOverBrk 5;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the value of option `o' was read past its own refusal: Definition values: `.*'$";
      };
    };
  };
}
