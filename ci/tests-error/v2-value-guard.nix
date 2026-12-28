# The v2 guard forces the fold to WHNF. A refusal at WHNF retains the fold's own message.
# A masked union keeps its union refusal. If the fold reaches WHNF, the rejecting head supplies
# the diagnostic. Throwing it before the fold would replace the union's message.
{
  nixpkgsLib,
  genMerge,
  modulesShLib,
  ...
}:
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
  # `nullOr (submodule { })` defined null and as a module set: the clash nixpkgs' `nullOr` states in its head
  clash =
    L: evalModules: defs:
    builtins.deepSeq
      (evalModules (
        [ { options.o = L.mkOption { type = L.types.nullOr (L.types.submodule { }); }; } ]
        ++ map (v: { config.o = v; }) defs
      )).config.o
      null;
  stock = clash nixpkgsLib (modules: nixpkgsLib.evalModules { inherit modules; });
  seam = clash modulesShLib (modules: modulesShLib.evalModules { inherit modules; });
  gen = clash (nixpkgsLib // { inherit (gm) mkOption; }) (gm.evalModuleTree { });
  nullFirst = [
    null
    { }
  ];
  nullLast = [
    { }
    null
  ];
  # the sentence is nixpkgs' own on every engine; the words before it are the engine's
  clashError = prefix: {
    type = "ThrownError";
    msg = "^${prefix}The option `o` is defined both null and not null, in `<unknown-file>' and `<unknown-file>'[.]$";
  };
  stockClash = clashError "A definition for option `o' is not of type `null or [(]submodule[)]'[.] TypeError: ";
  guardClash = clashError "gen-merge: the value of option `o' was read past its own refusal: ";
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
    test-null-beside-a-submodule-null-first-stock = {
      expr = stock nullFirst;
      expectedError = stockClash;
    };
    test-null-beside-a-submodule-null-last-stock = {
      expr = stock nullLast;
      expectedError = stockClash;
    };
    test-null-beside-a-submodule-null-first-seam = {
      expr = seam nullFirst;
      expectedError = guardClash;
    };
    test-null-beside-a-submodule-null-last-seam = {
      expr = seam nullLast;
      expectedError = guardClash;
    };
    test-null-beside-a-submodule-null-first-gen = {
      expr = gen nullFirst;
      expectedError = guardClash;
    };
    test-null-beside-a-submodule-null-last-gen = {
      expr = gen nullLast;
      expectedError = guardClash;
    };
  };
}
