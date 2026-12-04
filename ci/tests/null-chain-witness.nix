# Finite `nullOr` chains and the contractive lazy cycle `lcyc = lazyAttrsOf (nullOr lcyc)` (den-hoag-yt6hx groups P
# and L). Every cell carries one of two labels, and the label says what its green means:
#
# - FINITE PARITY EVIDENCE: gen's answer beside nixpkgs' own for the same finite type and datum, read in the same
#   run. Green is parity on that finite case and nothing wider.
# - FINITE UNFOLDING EVIDENCE: gen beside the unfolding at a stated number of laps, for a non-null datum the
#   unfolding refuses (its message is pinned on the error plane, `tests-error-null-chain.nix`). It is NOT a check
#   oracle: not a (b′)(ii) oracle for lcyc's null serve, which stays an open defect (arm β).
#
# V-lcyc is an open (b′)(iv) defect, read observationally off every plane (den-hoag-yt6hx).
#
# The unfolding twin is nixpkgs' `lazyAttrsOf (nullOr …)` at a stated number of laps, cut at a leaf. At two laps the
# `int` leaf sits where `a.b` lands and serves `5`, so refusal twins are read at three laps or more.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  np = nixpkgsLib.types;
  try =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    {
      ok = r.success;
      value = if r.success then r.value else null;
    };
  gen =
    ty: defs:
    try
      (gm.evalModuleTree { } (
        [ { options.s = gm.mkOption { type = ty; }; } ] ++ map (d: { s = d; }) defs
      )).config.s;
  ref =
    ty: defs:
    try
      (nixpkgsLib.evalModules {
        modules = [
          { options.s = nixpkgsLib.mkOption { type = ty; }; }
        ]
        ++ map (d: { config.s = d; }) defs;
      }).config.s;
  nest =
    n: c: x:
    if n == 0 then x else c (nest (n - 1) c x);
  lcyc = t.lazyAttrsOf (t.nullOr lcyc);
  unfold =
    laps: leaf: if laps == 0 then leaf else np.lazyAttrsOf (np.nullOr (unfold (laps - 1) leaf));
  leaves = {
    int = np.int;
    str = np.str;
    empty = np.enum [ ];
  };
  twins = datum: laps: builtins.mapAttrs (_: leaf: ref (unfold laps leaf) [ datum ]) leaves;
  served = value: {
    ok = true;
    inherit value;
  };
  refused = {
    ok = false;
    value = null;
  };
  everyLeaf = v: builtins.mapAttrs (_: _: v) leaves;
in
{
  flake.tests.null-chain-witness = {
    # FINITE PARITY EVIDENCE (P-33-null): `nullOr^33 int` holding null serves null on both engines.
    test-finite-parity-evidence-nullOr33-int-null = {
      expr = {
        gen = gen (nest 33 t.nullOr t.int) [ null ];
        nixpkgs = ref (nest 33 np.nullOr np.int) [ null ];
      };
      expected = {
        gen = served null;
        nixpkgs = served null;
      };
    };
    # FINITE PARITY EVIDENCE (P0 = P-33-5): a non-null datum walks 33 `nullOr` links to `int` and serves 5 on both
    # engines; a construction refusing past 32 links would red here.
    test-finite-parity-evidence-nullOr33-int-5 = {
      expr = {
        gen = gen (nest 33 t.nullOr t.int) [ 5 ];
        nixpkgs = ref (nest 33 np.nullOr np.int) [ 5 ];
      };
      expected = {
        gen = served 5;
        nixpkgs = served 5;
      };
    };
    # FINITE PARITY EVIDENCE (P-33-s): the leaf's own check refuses `"s"` at the end of the chain, on both engines.
    test-finite-parity-evidence-nullOr33-int-refuses-a-string = {
      expr = {
        gen = gen (nest 33 t.nullOr t.int) [ "s" ];
        nixpkgs = ref (nest 33 np.nullOr np.int) [ "s" ];
      };
      expected = {
        gen = refused;
        nixpkgs = refused;
      };
    };
    # FINITE UNFOLDING EVIDENCE, K-lcyc: `5` at `a.b` is not an attribute set where `lcyc` puts a `lazyAttrsOf`, so
    # gen refuses it catchably, and the unfolding at 3 and 4 laps refuses it at every leaf. The 2-lap row is the
    # too-shallow control: there `a.b` meets the leaf itself, and the `int` leaf serves 5. NOT a check oracle: not a
    # (b′)(ii) oracle for lcyc's null serve, which stays an open defect (arm β).
    test-finite-unfolding-evidence-lcyc-refuses-a-non-attrset = {
      expr = {
        gen = gen lcyc [ { a.b = 5; } ];
        laps2 = twins { a.b = 5; } 2;
        laps3 = twins { a.b = 5; } 3;
        laps4 = twins { a.b = 5; } 4;
      };
      expected = {
        gen = refused;
        laps2 = {
          int = served { a.b = 5; };
          str = refused;
          empty = refused;
        };
        laps3 = everyLeaf refused;
        laps4 = everyLeaf refused;
      };
    };
  };
}
