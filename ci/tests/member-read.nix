# A UNION'S CHECKED MEMBERSHIP: the value cells beside `tests-error-member-read.nix`, which holds the refusals. A union's
# `check` over a member that is no type refuses catchably; a member reached first that takes the value answers, so the
# check is path-local; a typed union answers both ways. Stated, not owned: nixpkgs' container `check` does not descend,
# and a hand `//` record dropping a union's `carries` is read by membership, as at base. No union record carries a field
# for checked membership: its `mergeDefs` names are the constructor's fold slots alone.
{
  genMerge,
  genAlgebra,
  evalRequest,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  np = nixpkgsLib.types;
  # a combinator record, not a type
  ae = genAlgebra.either;
  u = t.either ae t.str;
  read =
    type: v:
    builtins.deepSeq
      (evalRequest {
        modules = [
          { options.p = gm.mkOption { inherit type; }; }
          { p = v; }
        ];
      }).config
      null;
  succeeds = map (c: (builtins.tryEval c).success);
  uc = u // {
    carries = { };
  };
  nc = t.nullOr ae // {
    carries = { };
  };
  ucok = t.either t.str t.int // {
    carries = { };
  };
  dok = gm.deriveType { } "tagged" (t.either t.str t.int);
in
{
  flake.tests.member-read = {
    # ── the refusal is catchable
    test-the-member-read-refusal-is-catchable = {
      expr = succeeds [
        ((t.either ae t.str).check 1)
        ((t.nullOr ae).check 1)
      ];
      expected = [
        false
        false
      ];
    };
    test-nested-check-refusal-is-catchable = {
      expr = succeeds [
        ((t.either (t.either ae t.str) t.int).check 1)
        ((t.either (t.nullOr ae) t.int).check "a")
      ];
      expected = [
        false
        false
      ];
    };
    test-nested-nullOr-refusal-is-catchable = {
      expr = (builtins.tryEval ((t.nullOr (t.nullOr ae)).check 1)).success;
      expected = false;
    };
    # ── live controls: a union of types answers both ways, and a member that takes the value is asked first
    test-control-either-of-types-answers = {
      expr = [
        ((t.either t.str t.str).check 1)
        ((t.either t.str t.int).check 1)
        ((t.nullOr t.str).check 1)
        ((t.either t.str ae).check "s")
      ];
      expected = [
        false
        true
        false
        true
      ];
    };
    test-control-nested-check-lazy = {
      expr = [
        ((t.either (t.either t.str ae) t.int).check "s")
        ((t.either t.int (t.either ae t.str)).check 1)
        ((t.either (t.either t.str t.int) t.int).check 1)
        ((t.either (t.either t.str t.str) t.str).check 1)
      ];
      expected = [
        true
        true
        true
        false
      ];
    };
    test-control-rewrite-check-is-path-local = {
      expr = (np.addCheck (t.either t.str ae) (_: true)).check "s";
      expected = true;
    };
    # the deferral keeps the refinement: with no defect on the path a rewritten nested union folds
    test-fold-nested-rewrite-no-defect = {
      expr = read (t.either (np.addCheck (t.either t.str ae) (_: true)) t.int) "s";
      expected = null;
    };
    # ── stated, not owned: nixpkgs' container `check` does not descend into the union
    test-attrsOf-check-does-not-descend = {
      expr = (t.attrsOf u).check { a = 1; };
      expected = true;
    };
    test-listOf-check-does-not-descend = {
      expr = (t.listOf u).check [ 1 ];
      expected = true;
    };
    # ── stated, not owned: a hand `//` record dropping a union's `carries` is read by membership when nested
    test-nested-roleless-copy-is-read-by-membership = {
      expr = [
        ((t.either uc t.int).check 1)
        ((t.either nc t.int).check 1)
        (builtins.tryEval ((t.either uc t.int).check 1)).success
      ];
      expected = [
        true
        true
        true
      ];
    };
    test-control-typed-roleless-copy = {
      expr = [
        (ucok.check 1)
        (ucok.check "s")
        (ucok.check true)
        ((t.either ucok t.bool).check 1)
        ((t.either ucok t.bool).check 1.5)
      ];
      expected = [
        true
        true
        false
        true
        false
      ];
    };
    test-control-typed-roleless-copy-folds = {
      expr = read ucok 1;
      expected = null;
    };
    # ── a derived typed union answers both ways
    test-control-derived-typed-union = {
      expr = [
        (dok.check 1)
        (dok.check true)
      ];
      expected = [
        true
        false
      ];
    };
    # ── no record field: each union's fold slots are its constructor's
    test-either-carries-no-membership-field = {
      expr = builtins.attrNames u.mergeDefs;
      expected = [
        "__functor"
        "completed"
        "headJudge"
        "threaded"
      ];
    };
    # its carrying twins (`carrying`, `threadedCarrying`) are folds, not a membership field
    test-nullOr-carries-no-membership-field = {
      expr = builtins.attrNames (t.nullOr ae).mergeDefs;
      expected = [
        "__functor"
        "carrying"
        "completed"
        "container"
        "headJudge"
        "threaded"
        "threadedCarrying"
      ];
    };
  };
}
