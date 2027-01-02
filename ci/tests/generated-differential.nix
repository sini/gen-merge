# Bounded seeded differential + signature-preserving shrink over Gen-own types, nested property
# wrappers, and evalModuleTree (G29), wired through gen-differential (gd.mkRun & gd.register).
{
  lib,
  genMerge,
  evalRequest,
  differential,
  ...
}:
let
  fx = import ./_fixtures/generated.nix {
    inherit
      lib
      genMerge
      evalRequest
      differential
      ;
    seed0 = 1;
    count = 80;
    foreignCount = 10;
  };
in
{
  flake.tests.generatedDifferential = {
    # Exact failing case IDs are [54, 73], both `anything` + `value-mismatch`, with zero unregistered divergences
    test-face1-only-exact-h76uk-diverges = {
      expr =
        map (r: r.i) fx.face1Failures == [
          54
          73
        ]
        && builtins.all (r: r.shapeMatches && r.kindMatches && r.unregistered == [ ]) fx.h76ukApplied;
      expected = true;
    };

    # Both per-ID h76uk register entries are live (discharged, non-missing, 1 registered divergence each)
    test-face1-h76uk-register-is-live = {
      expr =
        builtins.length fx.h76ukApplied == 2
        && builtins.all (
          r: r.discharged && r.missing == [ ] && builtins.length r.registered == 1
        ) fx.h76ukApplied;
      expected = true;
    };

    # Face 2: nixpkgs types via foreign boundary (n=10) agree with nixpkgs
    test-face2-foreign-types-parity = {
      expr = builtins.all (r: r.same) fx.face2Rows;
      expected = true;
    };

    # Identity controls green on both faces
    test-identity-controls-green = {
      expr = builtins.all (r: r.idOk) fx.face1Rows && builtins.all (r: r.idOk) fx.face2Rows;
      expected = true;
    };

    # Signature-preserving shrinker reduces the failing case while preserving both outcomes
    test-shrink-preserves-signature-and-outcomes = {
      expr =
        fx.shrunk != null
        && fx.shrunk.shrunkModuleCount < fx.shrunk.originalModuleCount
        && fx.shrunk.candidateOutcome.outcome == "value"
        && fx.shrunk.referenceOutcome.outcome == "value"
        && fx.shrunk.candidateOutcome.value != fx.shrunk.referenceOutcome.value;
      expected = true;
    };
  };
}
