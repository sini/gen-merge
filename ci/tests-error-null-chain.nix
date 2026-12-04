# The message half of `tests/null-chain-witness.nix`'s K-lcyc row, FINITE UNFOLDING EVIDENCE (den-hoag-yt6hx group
# L): the refusal of `5` at `a.b` under `lcyc = lazyAttrsOf (nullOr lcyc)` names the option path and the container
# that cannot consume it. NOT a check oracle: not a (b′)(ii) oracle for lcyc's null serve, which stays an open
# defect (arm β).
{
  genMerge,
  ...
}:
let
  t = genMerge.types;
  lcyc = t.lazyAttrsOf (t.nullOr lcyc);
  s =
    ty: defs:
    (genMerge.evalModuleTree { } (
      [ { options.s = genMerge.mkOption { type = ty; }; } ] ++ map (d: { s = d; }) defs
    )).config.s;
in
{
  flake.testsError.null-chain-witness = {
    test-finite-unfolding-evidence-lcyc-names-the-path-and-the-container = {
      expr = builtins.deepSeq (s lcyc [ { a.b = 5; } ]) null;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `s\\.a\\.b' has definitions `lazyAttrsOf' cannot consume";
      };
    };
  };
}
