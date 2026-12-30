# The v2 guard forces the fold to WHNF. A refusal at WHNF retains the fold's own message.
# A masked union keeps its union refusal. If the fold reaches WHNF, the rejecting head supplies
# the diagnostic. Throwing it before the fold would replace the union's message.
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
  s = nixpkgsLib.types;
  nullable = s.nullOr (s.submodule { });
  coerce = s.coercedTo s.int (_: { }) nullable;
  check = s.addCheck nullable (_: true);
  clash = container: child: {
    expr =
      (gm.evalModuleTree { } [
        { freeformType = container (t.mkOptionType child); }
        { k = null; }
        { k = { }; }
      ]).config.k;
    expectedError = {
      type = "ThrownError";
      msg = "^gen-merge: a definition for option `k' .* is defined both null and not null, in .*$";
    };
  };
in
{
  flake.testsError.v2-value-guard = {
    test-freeform-coerced-null-conflict = clash s.attrsOf coerce;
    test-freeform-lazy-coerced-null-conflict = clash s.lazyAttrsOf coerce;
    test-freeform-checked-null-conflict = clash s.attrsOf check;
    test-freeform-lazy-checked-null-conflict = clash s.lazyAttrsOf check;
    test-neighbour-owes-whole-freeform-verdict = {
      expr =
        (gm.evalModuleTree { } [
          {
            freeformType = t.defineType (
              (nixpkgsLib.types.attrsOf nixpkgsLib.types.anything)
              // {
                verify = x: if x.n == 9 then "nine is forbidden" else null;
              }
            );
          }
          {
            n = 9;
            m = 4;
          }
        ]).config.m;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option .* is not of the expected type: nine is forbidden$";
      };
    };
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
