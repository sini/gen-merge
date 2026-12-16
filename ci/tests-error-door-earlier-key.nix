# A door declared before or after a gen-native type, the error-plane half of `tests/door-earlier-key.nix`: the pairs where
# the fold step still asks the earlier operand's relation (`lib/modules.nix` `bandedLeaves`), and one cell for each
# conjunct of the key agreement that lets the step skip it. Each conjunct's cell is one where dropping that conjunct
# moves the reading: a door stating a payload or `wrapped`, a door before a door, a raw nixpkgs type later, a door renamed
# away from its functor, and a gen-native earlier operand stating no `name`.
#
# Two rows are OPEN gen-only aborts, pinned as they read, not required: a renamed door (`fnR` over the functor `int`)
# whose relation aborts, declared before gen's `int`, aborts here where nixpkgs serves 2. Restoring nixpkgs' value there
# is outside the key agreement, which a renamed door does not meet. So are the other aborts pinned here where nixpkgs
# serves 4: a raw nixpkgs `int` later, a door later, and a door stating `wrapped`.
{ genMerge, nixpkgsLib, ... }:
let
  cells = import ./tests/_fixtures/door-earlier-key.nix {
    gm = genMerge;
    nl = nixpkgsLib;
  };
  gen =
    cell:
    let
      c = cells.${cell};
      r =
        (genMerge.evalModuleTree { } (
          map (t: { options.x = genMerge.mkOption { type = t; }; }) c.gen ++ map (d: { x = d; }) c.defs
        )).config.x;
    in
    builtins.deepSeq r r;
  refuses = cell: msg: {
    expr = gen cell;
    expectedError = {
      type = "ThrownError";
      msg = "^${nixpkgsLib.escapeRegex msg}$";
    };
  };
  aborts = cell: msg: {
    expr = gen cell;
    expectedError = {
      type = "Abort";
      msg = "'${msg}'$";
    };
  };
  # the meet's refusal of a definition one declaration's own check rejects. It names the met type (`signed integer'), not
  # the check, which is a function and states no name; which check refuses is each cell's construction: the value is one
  # only that check rejects
  notInt =
    value:
    "gen-merge: a definition for option `x' is not of type `signed integer'. Definition values:\n- In `<unknown-file>': ${value}";
  undeclaredPair =
    a: b:
    "gen-merge: option `x' is declared with types that do not merge (`${a}' and `${b}'); declared in <unknown-file>, <unknown-file>";
in
{
  flake.testsError.door-earlier-key = {
    # gen's `int` first, a renamed door later: as at the base, refused by name or aborted in the door's relation
    test-gen-int-before-a-renamed-door-answering-null-refuses = refuses "e/null/GP" (
      undeclaredPair "int" "fnR"
    );
    test-gen-int-before-a-renamed-door-that-throws-refuses = refuses "e/throw/GP" (
      undeclaredPair "int" "fnR"
    );
    test-gen-int-before-a-renamed-door-that-aborts-aborts = aborts "e/abort/GP" "tp-abort";
    test-gen-int-before-a-renamed-door-whose-join-aborts-aborts = aborts "e/abortV/GP" "tp-abortv";
    # OPEN: a renamed door first is still asked (the type name `fnR' is not the functor's `int'); nixpkgs serves 2
    test-open-a-renamed-door-that-aborts-before-gen-int-aborts = aborts "e/abort/PG" "tp-abort";
    test-open-a-renamed-door-whose-join-aborts-before-gen-int-aborts = aborts "e/abortV/PG" "tp-abortv";
    # a raw nixpkgs `int` later is no gen-native partner: the door's relation is asked; nixpkgs serves 4
    test-an-aborting-door-before-raw-int-aborts = aborts "x/abort/PG" "tp-abort";
    # gen `attrs` before nixpkgs `attrs`, and gen `either int bool` before nixpkgs `either u8 bool`: no door, no move
    test-gen-attrs-before-nixpkgs-attrs-refuses-differing-definitions = refuses "B/MP-1a" "gen-merge: option `x' has `attrs' definitions that set `a' to different values (<unknown-file>, <unknown-file>)";
    test-gen-either-before-a-nixpkgs-either-refuses = refuses "B/MP-2c/i5" "gen-merge: option `x' is declared with types that do not merge (`either' and `either', whose members do not merge pairwise); declared in <unknown-file>, <unknown-file>";
    # a nullary door named `listOf' before gen's `listOf': the key agrees, gen's container relation decides and refuses
    # in its own words, as nixpkgs refuses (its payload assertion)
    test-a-nullary-listof-door-before-gen-listof-refuses-in-gen-words = refuses "K2/listOf" "gen-merge: option `x' is declared with types that do not merge (`listOf' and a partner that states no element type of its own); declared in <unknown-file>, <unknown-file>";
    # a key-agreeing door stricter than gen's `int' (`x > 10'), its relation aborting: gen's `int' decides and is met with
    # the door's check; 5 is rejected by `x > 10' alone (nixpkgs, never applying the earlier check, serves it)
    test-a-key-agreeing-door-stricter-than-gen-int-refuses-by-its-check = refuses "K1/strict" (
      notInt "5"
    );
    # the door before a met accumulator, at a value only the accumulator's `lt100' rejects: the debt is still owed, and
    # 500 is refused by `lt100' (nixpkgs, dropping `addCheck' at the join, serves it)
    test-a-door-answering-null-before-a-met-int-refuses-what-a-declaration-rejects = refuses "M/null/500" (
      notInt "500"
    );
    test-a-door-that-throws-before-a-met-int-refuses-what-a-declaration-rejects = refuses "M/throw/500" (
      notInt "500"
    );
    test-a-door-that-aborts-before-a-met-int-refuses-what-a-declaration-rejects = refuses "M/abort/500" (
      notInt "500"
    );
    # the key agreement's conjuncts, one cell each: every door's relation aborts, so a dropped conjunct serves
    # `payload == null': nixpkgs refuses (its payload assertion); without the conjunct gen's `int' serves 4
    test-an-aborting-door-stating-a-payload-before-gen-int-aborts = aborts "C/payload" "tp-abort";
    # `wrapped == null': nixpkgs serves 4
    test-an-aborting-door-stating-wrapped-before-gen-int-aborts = aborts "C/wrapped" "tp-abort";
    # `!(later ? retainedRelation)': nixpkgs serves 4, from the later door's relation
    test-an-aborting-door-before-a-door-aborts = aborts "C/door-door" "tp-abort";
    # `earlier ? retainedRelation': a gen-native `str' stating no name is asked as itself, never read as agreeing
    test-a-nameless-gen-str-before-gen-int-refuses-as-str = refuses "C/nameless" (
      undeclaredPair "string" "int"
    );
  };
}
