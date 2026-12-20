# The refusals a plain-graph walk leaves to base's path (`lib/interface.nix`, `plain` in `homedAt`; `ci/tests/plain-graph.nix`),
# by their text: a member whose read throws, and a disagreeing member sharing a visited member's key or met past an
# identity miss. The walk judges inside its `tryEval` and answers not plain, so base's path raises the refusal base
# raises, with base's text, and nothing the walk forced first replaces it.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  np = nixpkgsLib.types;
  fold =
    ty: def:
    builtins.deepSeq
      (gm.evalModuleTree { } [
        { options.h = gm.mkOption { type = ty; }; }
        { config.h = def; }
      ]).config.h
      null;
  cyc =
    m:
    let
      v = np.nullOr (np.either (np.attrsOf v) m);
    in
    v;
  L = np.listOf np.str;
  Ld = L // {
    functor = L.functor // {
      payload.elemType = np.int;
    };
  };
  vA1 = np.nullOr (np.either (np.attrsOf (np.either L vA1)) Ld);
  freshD = n: np.nullOr (np.either (if n == 5 then Ld else np.str) (np.attrsOf (freshD (n + 1))));
  thrown = msg: {
    type = "ThrownError";
    msg = "^${msg}$";
  };
  disagrees = thrown "gen-merge: `evalModuleTree' at option `h': the option type `listOf' states its element in a carrying spelling and offers a different one to merge on in its functor payload's `elemType'; it would carry one type and merge on another, so no reading of it is the type it states[.] State the same type in both";
in
{
  flake.testsError.plain-graph = {
    test-a-user-s-payload-throw-is-base-s = {
      expr = fold (cyc (np.listOf (throw "plain-graph: a user's payload"))) [ "s" ];
      expectedError = thrown "plain-graph: a user's payload";
    };
    test-a-user-s-member-throw-is-base-s = {
      expr = fold (cyc (np.either np.str (throw "plain-graph: a user's member"))) "s";
      expectedError = thrown "plain-graph: a user's member";
    };
    test-a-user-s-check-throw-is-base-s = {
      expr = fold (cyc (L // { check = throw "plain-graph: a user's check"; })) [ "s" ];
      expectedError = thrown "plain-graph: a user's check";
    };
    test-a-disagreeing-sibling-is-refused-by-name = {
      expr = fold vA1 [ "s" ];
      expectedError = disagrees;
    };
    test-a-disagreement-past-an-identity-miss-is-refused-by-name = {
      expr = fold (freshD 0) null;
      expectedError = disagrees;
    };
  };
}
