# A VALUE JUDGED BELOW NIXPKGS' `coercedTo` (`judged`, `lib/interface.nix`): the refusals, over the cases
# `../tests/coercion-judge.nix` reads its values from, and both controls on an author's failing `verify`. An error the
# author's own `verify` raises on the value demanded is the author's, and no `tryEval` catches an abort: a control's
# served twins are here beside it, so that an abort in one fails its cell alone.
# Which defect each cell answers to, each seed applied alone:
#   nullOr-gate      a `nullOr`'s false check ends the judging: every refusal but the two `coercedTo` ones and the kept one
#   coercedTo-gate   a `coercedTo`'s false check ends it: the two `coercedTo-element` refusals
#   judges-null      `null` is judged past a false check: the two `null` cells, `an-authored-null`
#   drops-the-rules  both checks lifted and nothing else kept: `a-null-the-child-made`
#   every-member     a union no member of which admits the value is judged by its left one: both `losing-member` cells
#   forces-whole     the merged value is forced before it is judged: the `beside-a-throwing` cells
#   aborts-itself    the engine aborts past a false check: every abort cell, by its text
{
  genMerge,
  modulesShLib,
  ...
}:
let
  c = import ../tests/_fixtures/coercion-judge-cases.nix { inherit genMerge modulesShLib; };
  force = v: builtins.deepSeq v v;
  refuses = type: msg: value: {
    expr = force value;
    expectedError = { inherit type msg; };
  };
  serves = value: expected: {
    expr = force value;
    inherit expected;
  };
  byCopyAt =
    loc:
    refuses "ThrownError" "^gen-merge: a definition for option `${loc}' is not of the expected type: rejected by the copy$";
  authorAborts = refuses "Abort" "the author's check aborts";
  lengthOf5 = refuses "TypeError" "cannot coerce an integer to a string";
  siblingRead = refuses "ThrownError" "^the sibling is read$";
in
{
  flake.testsError.coercion-judge = {
    # ── the one child that made the value rejects it
    test-a-nullOr-refuses-a-join-its-child-rejects = byCopyAt "o" c.nullOrBad;
    test-a-nullOr-element-refuses-a-join-its-child-rejects = byCopyAt "o" c.attrsNullOrBad;
    test-coerced-definitions-refuse-a-join-the-child-rejects = byCopyAt "o" c.coercedToEach;
    test-a-split-definition-refuses-a-join-the-child-rejects = byCopyAt "o" c.splitBad;
    test-a-submodule-option-refuses-a-value-its-child-rejects = byCopyAt "o[.]p" c.submoduleBad;
    test-a-coercedTo-element-refuses-a-join-its-child-rejects = byCopyAt "o" c.coercedBad;
    test-a-list-refuses-an-element-its-child-rejects = byCopyAt "o" c.listBad;
    test-a-nullOr-in-a-stock-submodule-refuses-a-join-its-child-rejects = byCopyAt "w[.]y" c.hostedNullOrBad;
    test-a-coercedTo-element-in-a-stock-submodule-refuses-a-join-its-child-rejects = byCopyAt "w[.]y" c.hostedCoercedBad;
    test-an-element-its-child-rejects-is-refused-beside-a-throwing-one = byCopyAt "o" c.badBesidePoison;
    # the child's `verify` is asked, of the join
    test-the-childs-verify-reads-the-join = refuses "ThrownError" "^verify read 1$" c.verifyRuns;
    # ── null: nixpkgs' `nullOr` makes it without its child, and a child's own is still judged
    test-a-null-element-is-not-judged = serves c.nullElement { q = null; };
    test-a-null-is-not-judged = serves c.nullAlone null;
    test-a-null-the-child-made-is-refused =
      refuses "ThrownError" "null rejected by the copy$"
        c.nullFromChild;
    # ── CONTROL 1: the author's `verify` aborts on the join alone
    test-an-authors-abort-on-the-value-demanded-is-the-authors = authorAborts c.abortBad;
    test-an-authors-abort-with-no-coercion-above-it = authorAborts c.abortBare;
    test-an-aborting-verify-serves-the-join-it-admits = serves c.abortGood "ef\nab";
    test-an-aborting-verify-on-a-losing-member-is-not-run = serves c.abortUnselected "cd\nab";
    test-an-aborting-verify-serves-null = serves c.abortNull null;
    test-an-aborting-verify-is-not-run-for-names = serves c.abortKeys [
      "a"
      "b"
    ];
    test-an-aborting-verify-is-not-run-for-an-unread-sibling = serves c.abortUnread "x";
    test-an-authors-abort-beside-a-throwing-sibling = authorAborts c.abortPoison;
    test-an-aborting-verify-serves-its-join-beside-a-throwing-sibling = serves c.abortPoisonGood "ef\nab";
    test-the-throwing-sibling-of-an-aborting-verify-throws-when-read = siblingRead c.abortPoisonRead;
    # ── CONTROL 2: the author's merge returns 5, whose length the author's `verify` takes. The twin whose `verify` cannot
    # fail serves the same 5, so the error is that callback's
    test-an-authors-verify-fails-on-the-value-its-author-returned = lengthOf5 c.partialBad;
    test-an-authored-5-under-a-verify-that-cannot-fail-is-served = serves c.partialTotal 5;
    # with no coercion above it gen re-homes the `nullOr`, and the author's merge is not run
    test-an-authored-5-with-no-coercion-above-it = serves c.partialBare "ab";
    test-an-authored-string-the-verify-admits-is-served = serves c.partialGood "ok";
    test-a-partial-verify-on-a-losing-member-is-not-run = serves c.partialUnselected 5;
    test-an-authored-null-is-not-judged = serves c.partialNull null;
    test-a-partial-verify-is-not-run-for-an-unread-value = serves c.partialUnread true;
    test-a-partial-verify-is-not-run-for-an-unread-sibling = serves c.partialReadOther "ok";
    test-a-partial-verify-fails-beside-a-throwing-sibling = lengthOf5 c.partialPoison;
    test-a-partial-verify-serves-its-string-beside-a-throwing-sibling = serves c.partialPoisonGood "ok";
    test-the-throwing-sibling-of-a-partial-verify-throws-when-read = siblingRead c.partialPoisonRead;
  };
}
