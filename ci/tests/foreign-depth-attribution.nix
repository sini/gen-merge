# (ADR-0039, "a FOREIGN `addCheck` over a submodule is enforced at every depth") A foreign rebuild hands each element
# of a threaded foreign container back as the record its `substSubModules` closes over, from before any refinement,
# so the check an element owes is found on the declared side. Along a chain of nixpkgs containers that each forward
# one role (`listOf`, `attrListOf`, `attrsWith`, `nullOr`, `unique`, `functionTo`, `coercedTo`'s `finalType`), the
# element's position is a function of the container alone, and the check declared there is carried at any depth.
#
# The refusals are on the error plane (`../tests-error-foreign-depth-attribution.nix`). This file holds the values
# each passing twin serves, and the verdicts of a two-position container no table row describes: there the
# carriage is the depth-1 head rule, unchanged (`pairOf`, two positions holding one `S`).
#
# ★ OPEN DEFECTS, NOT ACCEPTED SEMANTICS (parity-defect rule 1; no ADR-0025 or ADR-0034 exception): on the
# two-position container one witness names both positions, so a refusal is applied at a position that owes none
# (`P1F.l`, `PQF.r`, error plane) and a refined position below the container's direct ones is folded without its
# check (`P2F.r`, below). Each cell pins today's verdict so that a change is seen; each is expected to flip when a
# construction for that residue lands, and is rewritten then.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  f = import ./_fixtures/foreign-depth-attribution.nix { inherit genMerge nixpkgsLib; };
  inherit (f) e;
  T = f.rows true;
  pT = pos: f.pairs true pos;
  pF = pos: f.pairs false pos;
  l1 = [ { k = e; } ];
  l2 = [ { k = [ e ]; } ];
in
{
  flake.tests.foreign-depth-attribution = {
    # every walked row's passing twin keeps the value, at depth 1 and 2
    test-a-passing-refinement-keeps-the-value-at-every-row = {
      expr = {
        inherit (T)
          rf
          d2
          Ud2
          a2
          cA
          aW
          nO
          uq
          dc
          ;
      };
      expected = {
        rf = l1;
        d2 = l2;
        Ud2.j = l2;
        a2 = {
          k = [ e ];
        };
        cA = l1;
        aW = [ { k.k2 = e; } ];
        nO = l1;
        uq = l1;
        dc = l2;
      };
    };
    # two entries at one key, read through the shared-loc arm: the passing twin keeps both
    test-a-passing-refinement-keeps-two-entries-at-one-key = {
      expr = f.shared true;
      expected = {
        sh1 = [
          { k0 = e; }
          { k0 = e; }
        ];
        sh2 = [
          { k0 = [ e ]; }
          { k0 = [ e ]; }
        ];
        sh4 = [
          { k0 = [ [ [ e ] ] ]; }
          { k0 = [ [ [ e ] ] ]; }
        ];
      };
    };
    test-a-two-position-container-serves-its-unrefused-cells = {
      expr = {
        P1Tl = (pT "l").P1;
        P1Tr = (pT "r").P1;
        P2Tl = (pT "l").P2;
        P2Tr = (pT "r").P2;
        P2Fl = (pF "l").P2;
        PQTl = (pT "l").PQ;
        PQTr = (pT "r").PQ;
      };
      expected = {
        P1Tl.l = e;
        P1Tr.r = e;
        P2Tl = [ { k.l = e; } ];
        P2Tr = [ { k.r = e; } ];
        P2Fl = [ { k.l = e; } ];
        PQTl.l = e;
        PQTr.r = [ e ];
      };
    };
    # ★ OPEN DEFECT: the refined position `r` at depth 2 below the two-position container is folded without its
    # check, so a value its refinement rejects is served.
    test-open-defect-a-refined-position-below-a-two-position-container-is-served-unchecked = {
      expr = (pF "r").P2;
      expected = [ { k.r = e; } ];
    };
  };
}
