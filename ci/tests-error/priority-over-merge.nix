# WHICH REFUSAL each refusing row of `../tests/priority-over-merge.nix` is, on gen's own constructors: the value
# plane reads `REFUSED` under all four arms there, and `tryEval` cannot tell one abort from another. Every row here
# refuses after the push-down, at the reader nixpkgs refuses at too: a priority wrapped around a condition (or a
# second priority) is discharged one layer only, so the inner wrapper reaches the type as a value.
{ genMerge, nixpkgsLib, ... }:
let
  gm = genMerge;
  inherit
    (import ../tests/_fixtures/priority-over-merge.nix {
      try = v: v;
      np = nixpkgsLib;
    })
    gateRows
    archivedRow
    archived
    ;
  ev = gm.evalModuleTree { };
  read = v: builtins.deepSeq v null;
  gate = n: read (gateRows gm ev).${n};
  arch = n: read (archivedRow archived.${n}.row gm ev);
  listCannot = files: {
    type = "ThrownError";
    msg = "^gen-merge: option `x' has definitions `listOf' cannot consume \\(${files}\\)$";
  };
  one = listCannot "<unknown-file>";
  two = listCannot "<unknown-file>, <unknown-file>";
  conflicting = {
    type = "ThrownError";
    msg = "^gen-merge: the option `x' has conflicting definitions:";
  };
in
{
  flake.testsError.priority-over-merge = {
    test-force-around-if-leaves-the-condition-to-the-list = {
      expr = gate "c17-force-around-if";
      expectedError = two;
    };
    test-default-around-force-leaves-the-inner-priority-to-the-list = {
      expr = gate "c26-default-around-force";
      expectedError = two;
    };
    test-force-around-a-conditional-branch-leaves-that-condition-to-the-list = {
      expr = gate "basis-force-around-one-conditional-branch";
      expectedError = one;
    };
    test-force-around-if-false-leaves-the-condition-to-the-list = {
      expr = gate "basis-force-around-if-false";
      expectedError = two;
    };
    test-default-around-an-inner-force-leaves-it-to-the-list = {
      expr = arch "inner-force";
      expectedError = one;
    };
    test-a-forced-overlapping-module-argument-is-defined-twice = {
      expr = gate "d2-module-arg-overlap-force";
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: module argument `l' \\(`_module.args.l'\\) is defined multiple times, and a module argument must be unique; defined in <unknown-file> \\(2 definitions\\)$";
      };
    };
    test-a-submodule-config-key-under-a-wrapper-is-an-undeclared-option = {
      expr = arch "list-sub";
      expectedError = {
        type = "ThrownError";
        msg = "^The option `s.config' does not exist\\. Definition values:";
      };
    };
    test-a-forced-disabled-raw-branch-conflicts = {
      expr = arch "raw";
      expectedError = conflicting;
    };
    test-a-forced-disabled-str-branch-conflicts = {
      expr = arch "str-one-off";
      expectedError = conflicting;
    };
  };
}
