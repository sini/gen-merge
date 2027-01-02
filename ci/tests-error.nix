# The error-plane modules, registered outside the value test tree.
#
# The engine refuses several shapes BY NAME: an undeclared key names the option path it could not
# place, an option-group beneath a leaf whose type admits none names the option and the type. That each refuses is a boolean and
# `builtins.tryEval` can assert it — the suites under ./tests do exactly that in a dozen places.
# WHICH option a refusal named is a claim about the message, and `tryEval` discards the message
# (`{ success = false; value = false; }`). The only assertion available for it is nix-unit's
# `expectedError`.
#
# The batch gate forces expr unconditionally in flake.tests. Error cells live
# in flake.testsError, where nix-unit can compare the refusal message.
#
# ★ AND THE SPLIT IS STRUCTURAL, NOT CONVENTIONAL. This file is NOT under `./tests`, which is the
# whole of `testModules`, so which cells land in which output depends on no filter predicate and
# no ignore convention that a dependency bump could redefine. It reaches the flake through
# `mkCi`'s `extraModules`.
#
# BOTH OUTPUTS NEED RUNNING, so both get a hook — and `gen-harness`'s shared flake module wires
# both, beside each other, off the same read-roots guard. The wrapper its `ci` hook builds bakes
# `./ci#tests` into its own text and cannot be pointed at this one; `ci-error` is its counterpart,
# under a distinct id so the two merge rather than collide, and this file supplies only its cells.
#
#   nix-unit --flake ./ci#tests        # the suites
#   nix-unit --flake ./ci#testsError   # these cells
{
  imports = [
    ./tests-error/unique.nix
    ./tests-error/caller-admits-and-fold.nix
    ./tests-error/cannest-held-shape.nix
    ./tests-error/carriage-and-verify.nix
    ./tests-error/collection-view.nix
    ./tests-error/declaration-merge.nix
    ./tests-error/declared-leaf-merge.nix
    ./tests-error/declaration-misuse-walk.nix
    ./tests-error/declaring-sites-trie.nix
    ./tests-error/default-merge-and-redeclaration.nix
    ./tests-error/definition-values.nix
    ./tests-error/doors.nix
    ./tests-error/eval-and-submodules.nix
    ./tests-error/foreign-checks.nix
    ./tests-error/freeform-and-anything.nix
    ./tests-error/freeform-type-not-a-type.nix
    ./tests-error/hot-path-spellings.nix
    ./tests-error/interface-and-functor-names.nix
    ./tests-error/module-args-not-a-set.nix
    ./tests-error/module-options.nix
    ./tests-error/module-reader.nix
    ./tests-error/nesting-declaration-and-placement.nix
    ./tests-error/nesting-elide.nix
    ./tests-error/nesting-keys-and-closure.nix
    ./tests-error/nta-cursor.nix
    ./tests-error/nesting-threaded.nix
    ./tests-error/open-child-graph.nix
    ./tests-error/one-pass-union.nix
    ./tests-error/priority-over-merge.nix
    ./tests-error/redeclared-type-already-declared.nix
    ./tests-error/refusal-messages.nix
    ./tests-error/staged-nested-pending.nix
    ./tests-error/staged-nested-witness.nix
    ./tests-error/staged-syntax-door.nix
    ./tests-error/step-free-one-pass.nix
    ./tests-error/stock-freeform-check.nix
    ./tests-error/stock-knot-copies.nix
    ./tests-error/stock-surface-union.nix
    ./tests-error/tree-type.nix
    ./tests-error/undeclared-diagnostics.nix
    ./tests-error/union-and-refusing-submodule.nix
    ./tests-error/union-decision.nix
    ./tests-error/union-fold.nix
    ./tests-error/v2-value-guard.nix
    ./tests-error/view-fold-publication.nix
    ./tests-error/verify-debt-discharge.nix
    ./tests-error/vocabulary-and-type-doors.nix
  ];
}
