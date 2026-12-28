# A VALUE JUDGED BELOW NIXPKGS' `coercedTo` (`judged`, `lib/interface.nix`): the values it serves. A non-null value of
# `nullOr`, `unique`, `coercedTo` or a container's element was made by one child, so that child's `verify` judges it even
# where its `check`, a condition on each definition, does not admit it. The refusals, and both controls on an author's
# failing `verify`, are in `../tests-error/coercion-judge.nix`, over the same cases (`_fixtures/coercion-judge-cases.nix`).
# Which defect each cell answers to, each seed applied alone:
#   asks-a-union      a union is asked past a false check: the four `union-below` cells
#   lifts-the-member  a member's false check no longer ends the judging: `union-above`
#   keeps-the-defs    the definitions are passed on past a false check: `a-converted-definition`
#   picks-by-defs     the member is chosen by the definitions: the four `another-producer` cells, and the open defects of
#                     a union's final side, coercion side, list member and copy member
#   every-member      a union no member of which admits the value is judged by its left one: `a-join-no-member-admits`
#   rebuilds          the final type is folded in place of the author's merge: `an-authored-swap` and every open defect
#   forces-whole      the merged value is forced before it is judged: both cells of the last group before the defects
#   refuses-by-name   a type's name decides its domain: `a-type-widened` and `a-namesake`
{ genMerge, modulesShLib, ... }:
let
  c = import ./_fixtures/coercion-judge-cases.nix { inherit genMerge modulesShLib; };
  # caught, so a refusal fails its cell and not the whole plane
  serves = value: expected: {
    expr = builtins.tryEval (builtins.deepSeq value value);
    expected = {
      success = true;
      value = expected;
    };
  };
in
{
  flake.tests.coercion-judge = {
    # ── the good twin of each refusal
    test-a-nullOr-serves-a-join-its-child-admits = serves c.nullOrGood "ef\nab";
    test-a-nullOr-element-serves-a-join-its-child-admits = serves c.attrsNullOrGood { q = "ef\nab"; };
    test-coerced-definitions-serve-a-join-the-child-admits = serves c.coercedToEachGood "ef\nab";
    test-a-split-definition-serves-a-join-the-child-admits = serves c.splitGood "ab\nef";
    test-a-submodule-option-serves-a-value-its-child-admits = serves c.submoduleGood "7";
    test-a-coercedTo-element-serves-a-join-its-child-admits = serves c.coercedGood { q = "ef\nab"; };
    test-a-list-serves-elements-its-child-admits = serves c.listGood [
      2
      1
    ];
    test-a-nullOr-in-a-stock-submodule-serves-a-join-its-child-admits = serves c.hostedNullOrGood "ab\nef";
    test-a-coercedTo-element-in-a-stock-submodule-serves-a-join-its-child-admits =
      serves c.hostedCoercedGood
        { q = "ab\nef"; };
    # ── past a false check, a union is not asked: the value does not say which member made it
    test-union-below-a-nullOr-keeps-the-value-its-right-member-made = serves c.unionBelow "7";
    test-union-below-a-list-keeps-the-value-its-right-member-made = serves c.unionBelowList [ "7" ];
    test-union-below-a-coercedTo-keeps-the-value-its-right-member-made = serves c.unionBelowCoerced "7";
    test-union-below-in-a-stock-submodule-keeps-the-value-its-right-member-made = serves c.unionBelowHosted "7";
    test-union-above-a-false-check-keeps-the-join-its-right-member-made = serves c.unionAbove {
      a = "cd\nab";
      b = "x";
    };
    test-a-converted-definition-is-not-judged-past-a-false-check = serves c.rawDefinition "8";
    # ── another producer made the value than the member the definitions, or the value, point at
    test-another-producer-the-outer-coercion-made-the-left-members-string = serves c.convertedAbove "7";
    test-another-producer-the-outer-coercion-made-the-definition-read = serves c.convertedAboveTo8 "8";
    test-another-producer-the-author-made-the-value-over-a-coercion-side = serves c.authoredCoercionSide "7";
    test-another-producer-the-author-made-the-value-over-a-final-side = serves c.authoredFinalSide "7";
    test-a-join-no-member-admits-is-served = serves c.noMemberAdmits "cd\nab";
    test-an-authored-swap-keeps-the-authors-value = serves c.authoredSwap {
      a = "x";
      b = "cd\nab";
    };
    # ── a domain its author widened, and a namesake: what the type admits is served, whatever the name says
    test-a-type-widened-by-its-author-serves-what-it-admits = serves c.widened 5;
    test-a-namesake-of-str-serves-its-own-value = serves c.namesake 12;
    # ── each element is judged at its own read
    test-names-alone-read-no-element = serves c.keysPoisoned [
      "a"
      "b"
    ];
    test-an-admitted-element-is-served-beside-a-throwing-one = serves c.goodBesidePoison "ef\nab";
    # ── OPEN DEFECTS, each served at a value a copy rejects, pinned at the value nixpkgs serves too: the result states
    # nothing that tells the member, or the author's merge, that made it
    test-open-defect-a-unions-final-side = serves c.openFinalSide "7";
    test-open-defect-a-unions-coercion-side = serves c.openCoercionSide "7";
    test-open-defect-a-unions-list-member = serves c.openList [
      2
      7
    ];
    test-open-defect-a-definition-converted-to-a-rejected-value = serves c.openConverted "7";
    test-open-defect-a-join-no-member-could-make-but-the-copy = serves c.openMemberCopy "cd\nab";
    test-open-defect-a-join-no-member-could-make-but-a-nullOr-copy = serves c.openMemberNullOr "cd\nab";
    test-open-defect-a-rejected-element-masked-by-the-authors-merge = serves c.openMasked "y";
  };
}
