# The error-plane half of `tests/foreign-depth-attribution.nix`: a nixpkgs `addCheck` over a gen submodule, below a
# chain of nixpkgs containers that each forward one role, refuses at any depth with the check's own reason naming the
# definition's file, also where two entries share one key; `functionTo`'s passing twin still refuses by exposure, as
# it did; and the two-position container's refusals keep the depth-1 head rule's verdict and text.
#
# ★ OPEN DEFECTS, NOT ACCEPTED SEMANTICS (parity-defect rule 1; no ADR-0025 or ADR-0034 exception): `P1F.l` and
# `PQF.r` refuse at a position that owes no check (one witness names every position of the two-position container).
# Each pins today's verdict so that a change is seen, and is expected to flip when a construction for that residue
# lands.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  f = import ./tests/_fixtures/foreign-depth-attribution.nix { inherit genMerge nixpkgsLib; };
  F = f.rows false;
  T = f.rows true;
  pF = pos: f.pairs false pos;
  # the check's refusal at option path `p` (a regex), naming the definition's file
  refused = cell: p: {
    expr = builtins.deepSeq cell null;
    expectedError = {
      type = "ThrownError";
      msg = "^gen-merge: a definition for option `${p}' is not of type `submodule'[.] Definition values:\n- In `def\\.nix':";
    };
  };
  # `functionTo`'s exposure refusal at option path `p`
  unexposed = cell: p: {
    expr = builtins.deepSeq cell null;
    expectedError = {
      type = "ThrownError";
      msg = "^gen-merge: `evalModuleTree' at option `${p}': the option type `functionTo' folds its gen nesting element at a position its own merge does not expose";
    };
  };
  entry = ''"\[definition 1-entry 1\]"'';
  body = "<function body>";
in
{
  flake.testsError.foreign-depth-attribution = {
    # depth 1: a direct position (the controls)
    test-depth-1-below-attrListOf-refuses = refused F.rf "o\\.k";
    test-depth-2-below-attrsOf-refuses = refused F.a2 "o\\.k\\.${entry}";
    # depth 2 and below, one cell per walked row
    test-depth-2-below-attrListOf-listOf-refuses = refused F.d2 "o\\.k\\.${entry}";
    test-depth-2-below-a-gen-attrsOf-refuses = refused F.Ud2 "o\\.j\\.k\\.${entry}";
    test-coercedTo-finalType-below-attrListOf-refuses = refused F.cA "o\\.k";
    test-attrsWith-below-attrListOf-refuses = refused F.aW "o\\.k\\.k2";
    test-nullOr-below-attrListOf-refuses = refused F.nO "o\\.k";
    test-unique-below-attrListOf-refuses = refused F.uq "o\\.k";
    test-a-refinement-over-a-defineType-copy-refuses = refused F.dc "o\\.k\\.${entry}";
    # below `functionTo`: the check's reason where it rejects, the exposure refusal where it passes
    test-functionTo-listOf-refuses-by-the-check = refused F.fn "o\\.${body}\\.${entry}";
    test-functionTo-attrListOf-refuses-by-the-check = refused F.fA "o\\.${body}\\.k";
    test-functionTo-below-a-gen-attrsOf-refuses-by-the-check = refused F.UfN "o\\.j\\.${body}\\.${entry}";
    test-functionTo-listOf-passing-refuses-by-exposure = unexposed T.fn "o\\.${body}\\.${entry}";
    test-functionTo-attrListOf-passing-refuses-by-exposure = unexposed T.fA "o\\.${body}\\.k";
    test-functionTo-below-a-gen-attrsOf-passing-refuses-by-exposure = unexposed T.UfN "o\\.j\\.${body}\\.${entry}";
    # two entries at one key, read through the shared-loc arm (`childFold`): depth 1 is the control, a direct position
    test-two-entries-at-one-key-depth-1-refuses = refused (f.shared false).sh1 "o\\.k0";
    test-two-entries-at-one-key-depth-2-refuses = refused (f.shared false).sh2 "o\\.k0\\.${entry}";
    test-two-entries-at-one-key-depth-4-refuses = refused (f.shared false).sh4 "o\\.k0\\.${entry}\\.${entry}\\.${entry}";
    # the two-position container: the depth-1 head rule's verdicts
    test-a-two-position-container-refuses-at-its-refined-position = refused (pF "r").P1 "o\\.r";
    test-a-two-position-container-refuses-at-its-refined-direct-position = refused (pF "l").PQ "o\\.l";
    # ★ OPEN DEFECT: a refusal at the unrefined position `l`
    test-open-defect-a-two-position-container-refuses-at-its-unrefined-position = refused (pF "l").P1 "o\\.l";
    # ★ OPEN DEFECT: a refusal at `r`'s depth 2, which owes no check, by `l`'s refinement
    test-open-defect-a-two-position-container-refuses-below-its-unrefined-position = refused (pF "r").PQ "o\\.r\\.${entry}";
  };
}
