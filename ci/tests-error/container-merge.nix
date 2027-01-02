# The text of an author's rejecting head where a fold consumes it (`ci/tests/container-merge.nix` holds the values): it
# is the author's, and an evaluator error below it comes out as itself, never as the author's refusal.
{
  genMerge,
  lib,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  at =
    type: value:
    (gm.evalModuleTree { } [
      { options.o = gm.mkOption { inherit type; }; }
      { o = value; }
    ]).config.o;
  v2 =
    f: b:
    b
    // {
      merge = {
        __functor =
          self: loc: defs:
          (self.v2 { inherit loc defs; }).value;
        v2 =
          { loc, defs }:
          {
            headError = null;
            valueMeta = { };
            value = b.merge loc defs;
          }
          // f;
      };
    };
  rejects = v2 { headError.message = "AUTHOR TEXT"; };
  list = t.listOf t.int;
  through = b: b // { merge = loc: defs: b.merge loc defs; };
  error = type: msg: value: {
    expr = builtins.deepSeq value null;
    expectedError = { inherit type msg; };
  };
  author = error "ThrownError" "^gen-merge: a definition for option `o' is not of type `list of signed integer'[.] TypeError: AUTHOR TEXT$";
in
{
  flake.testsError.container-merge = {
    test-uniq-refuses-with-the-authors-text = author (at (t.uniq (rejects list)) [ 1 ]);
    test-uniq-over-null-or-refuses-with-the-authors-text = author (
      at (t.uniq (t.nullOr (rejects list))) [ 1 ]
    );
    test-unique-refuses-with-the-authors-text = author (
      at (t.unique { message = "m"; } (rejects list)) [ 1 ]
    );
    test-uniq-over-nixpkgs-list-refuses-with-the-authors-text = author (
      at (t.uniq (rejects (nixpkgsLib.types.listOf nixpkgsLib.types.int))) [ 1 ]
    );
    test-a-merge-that-calls-its-base-refuses-with-the-authors-text = error "ThrownError" "AUTHOR TEXT" (
      at (through (t.either t.str (rejects list))) [ 1 ]
    );

    # no author's merge: a union that the door completed with a `check` of its own is worded as before where it is rebuilt
    test-a-checked-union-declared-twice-keeps-its-text =
      let
        type = gm.mkOptionType (
          t.either (t.listOf t.str) t.int // { check = v: !(builtins.isList v) || builtins.length v >= 2; }
        );
      in
      error "ThrownError"
        "^gen-merge: a definition for option `o' is not of type `[(]list of string[)] or signed integer', in `<unknown-file>'$"
        (gm.evalModuleTree { } [
          { options.o = gm.mkOption { inherit type; }; }
          { options.o = gm.mkOption { inherit type; }; }
          { o = [ "a" ]; }
        ]).config.o;

    test-a-throw-in-the-data-comes-out-as-itself = error "ThrownError" "^DATA THROW$" (
      at (t.uniq (v2 { } list)) [ (throw "DATA THROW") ]
    );
    test-a-type-error-in-the-data-comes-out-as-itself = error "EvalError" "cannot (add|coerce)" (
      at (t.uniq (v2 { } list)) [ (1 + "y") ]
    );
    test-an-abort-in-the-authors-value-comes-out-as-itself = error "Abort" "VALUE ABORT" (
      at (t.uniq (v2 { value = abort "VALUE ABORT"; } list)) [ 1 ]
    );
    # a head that itself fails is met where it is consumed
    test-a-throw-in-the-head-comes-out-as-itself = error "ThrownError" "^HEAD THROW$" (
      at (t.uniq (v2 { headError = throw "HEAD THROW"; } list)) [ 1 ]
    );
    test-a-type-error-in-the-head-comes-out-as-itself = error "EvalError" "cannot (add|coerce)" (
      at (t.unique { message = "m"; } (v2 { headError = 1 + "x"; } list)) [ 1 ]
    );
  };
}
