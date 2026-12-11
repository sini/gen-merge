# Finite `nullOr` chains and the contractive lazy cycle `lcyc = lazyAttrsOf (nullOr lcyc)`.
# Every cell carries one of two labels, and the label says what its green means:
#
# - FINITE PARITY EVIDENCE: gen's answer beside nixpkgs' own for the same finite type and datum, read in the same
#   run. Green is parity on that finite case and nothing wider.
# - FINITE UNFOLDING EVIDENCE: gen beside the unfolding at a stated number of laps, for a non-null datum the
#   unfolding refuses (its message is pinned on the error plane, `tests-error-null-chain.nix`). It is NOT a check
#   oracle: not a (b′)(ii) oracle for lcyc's null serve, which stays an open defect (arm β).
#
# V-lcyc is an open (b′)(iv) defect, read observationally off every plane.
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
  # The long chain: one common length on every evaluator family, served by nixpkgs on each, so a cell reads gen
  # beside nixpkgs at a length a chain of extra frames per link cannot reach.
  long = 4000;
  # The refusal chain: a common length inside every evaluator family's measured catchable-refusal ceiling. On
  # Determinate gen refuses a string catchably up to 4989 links where nixpkgs does up to 4993, and the process plane
  # (`tests-process.nix`, block `nullor-chain`) pins a catchable refusal at 4000 beside nixpkgs on every family.
  # These cells witness refusal below that on every evaluator; they claim no equivalence above it.
  refuseLong = 3000;
  # The leaf three ways on each side: the vocabulary's `int`, and one descriptor through each door that builds a
  # type from it (`mkOptionType` at the top level and in `types`), beside nixpkgs' own `mkOptionType` of it.
  descriptor = {
    name = "int'";
    check = builtins.isInt;
    merge = nixpkgsLib.options.mergeEqualOption;
  };
  genLeaves = {
    int = t.int;
    mkOptionType = gm.mkOptionType descriptor;
    typesMkOptionType = t.mkOptionType descriptor;
  };
  npLeaves = {
    int = np.int;
    mkOptionType = nixpkgsLib.mkOptionType descriptor;
    typesMkOptionType = np.mkOptionType descriptor;
  };
  # every leaf, gen beside nixpkgs, `nullOr^long` over it holding `defs`
  longPairAt =
    k: defs:
    builtins.mapAttrs (n: _: {
      gen = gen (nest k t.nullOr genLeaves.${n}) defs;
      nixpkgs = ref (nest k np.nullOr npLeaves.${n}) defs;
    }) genLeaves;
  longPair = longPairAt long;
  refusePair = longPairAt refuseLong;
  everyLeafPair =
    v:
    builtins.mapAttrs (_: _: {
      gen = v;
      nixpkgs = v;
    }) genLeaves;
in
{
  flake.tests.null-chain-witness = {
    # FINITE PARITY EVIDENCE: `nullOr^4000` over each leaf holding 5 serves 5 on both engines.
    test-finite-parity-evidence-long-chain-serves-5 = {
      expr = longPair [ 5 ];
      expected = everyLeafPair (served 5);
    };
    # FINITE PARITY EVIDENCE: the leaf's own check refuses `"s"` at the end of `nullOr^3000`, catchably, on both.
    test-finite-parity-evidence-long-chain-refuses-a-string = {
      expr = refusePair [ "s" ];
      expected = everyLeafPair refused;
    };
    # FINITE PARITY EVIDENCE: two, three and four equal definitions serve their value on both engines.
    test-finite-parity-evidence-long-chain-equal-definitions = {
      expr = map longPair [
        [
          5
          5
        ]
        [
          5
          5
          5
        ]
        [
          5
          5
          5
          5
        ]
      ];
      expected = builtins.genList (_: everyLeafPair (served 5)) 3;
    };
    # FINITE PARITY EVIDENCE: definitions that disagree are refused at `nullOr^3000` in every order, on both engines.
    test-finite-parity-evidence-long-chain-refuses-unequal-definitions = {
      expr = map refusePair [
        [
          5
          5
          6
        ]
        [
          5
          6
          5
        ]
        [
          6
          5
          5
        ]
      ];
      expected = builtins.genList (_: everyLeafPair refused) 3;
    };
    # FINITE PARITY EVIDENCE: null beside a value is refused in either order; all null serves null.
    test-finite-parity-evidence-long-chain-null-beside-a-value = {
      expr = map longPair [
        [
          null
          5
        ]
        [
          5
          null
        ]
      ];
      expected = builtins.genList (_: everyLeafPair refused) 2;
    };
    test-finite-parity-evidence-long-chain-all-null = {
      expr = map longPair [
        [ null ]
        [
          null
          null
        ]
      ];
      expected = builtins.genList (_: everyLeafPair (served null)) 2;
    };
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
