# Isolated-process cells for `homedAt.hold` `declaresNestingAt` stock-door elision (`lib/interface.nix`).
#
# Own file (never an arm of `tests-process-cells.nix`, so zero counted cells move). Covers:
#   - the 6 ADR-0033 abort/divergence -> serve parity moves (each with 3 arms: stock serves `"a"`,
#     the unelided walk on the native door aborts/diverges, and the candidate stock door serves `"a"`);
#   - root and depth-1 check/verify preservation alongside `declaresNesting = builtins.abort`;
#   - stated `canNest = builtins.abort` (stock door) and `declaresNesting = builtins.abort` (native door)
#     continuing to abort.
{ seamSrc }:
{
  arm,
  libSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genTypesSrc,
  genAlgebraSrc,
  genMemoSrc,
  genScopeSrc,
  nixpkgsSrc,
  ...
}:
let
  prelude = import "${genPreludeSrc}/lib";
  identity = import "${genIdentitySrc}/lib";
  algebra = import "${genAlgebraSrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  gm = import libSrc {
    inherit prelude;
    types = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
    memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
    scope = import "${genScopeSrc}/lib" {
      inherit
        algebra
        graph
        identity
        prelude
        ;
    };
  };
  nl = import "${nixpkgsSrc}/lib";
  np = nl.types;
  lib = import seamSrc {
    orig = nl;
    inherit
      libSrc
      genPreludeSrc
      genIdentitySrc
      genGraphSrc
      genTypesSrc
      genAlgebraSrc
      genMemoSrc
      genScopeSrc
      ;
  };
  owed = gm.types.int // {
    verify = v: if v == 0 then "no-zero" else null;
  };
  nonBadStr = np.addCheck np.str (s: s != "bad");

  evStk =
    ty: val:
    let
      v =
        (nl.evalModules {
          modules = [
            (
              { lib, ... }:
              {
                options.o = lib.mkOption { type = ty; };
              }
            )
            { config.o = val; }
          ];
        }).config.o;
    in
    builtins.deepSeq v v;

  evCand =
    ty: val:
    let
      v =
        (lib.evalModules {
          modules = [
            (
              { lib, ... }:
              {
                options.o = lib.mkOption { type = ty; };
              }
            )
            { config.o = val; }
          ];
        }).config.o;
    in
    builtins.deepSeq v v;

  # Unelided walk witness: the native door still executes `declaresNestingAt` in `hold` on the exact same type.
  evUnelided =
    ty: val:
    let
      v =
        (gm.evalModuleTree { } [
          { options.o = gm.mkOption { type = ty; }; }
          { config.o = val; }
        ]).config.o;
    in
    builtins.deepSeq v v;

  # The 6 ADR-0033 abort/divergence -> serve parity types
  tChildDnAbort = np.nullOr (
    np.either (np.str // { declaresNesting = builtins.abort "DN-ABORT"; }) np.int
  );
  tRootDnAbort = np.nullOr (np.either np.str np.int) // {
    declaresNesting = builtins.abort "ROOT-DN-ABORT";
  };
  tDepth1DnAbort = np.nullOr (np.str // { declaresNesting = builtins.abort "D1-DN-ABORT"; });
  tChildDnInfrec = np.nullOr (
    np.either (
      np.str
      // {
        declaresNesting =
          let
            x = x;
          in
          x;
      }
    ) np.int
  );
  tChildFunctorAbort = np.nullOr (
    np.either (
      nl.removeAttrs np.str [ "getSubModules" ] // { functor = builtins.abort "FUN-ABORT"; }
    ) np.int
  );
  tChildElemAbort = np.nullOr (
    np.either (
      nl.removeAttrs np.str [ "getSubModules" ]
      // {
        functor = {
          name = "x";
          payload = {
            elemType = builtins.abort "EL-ABORT";
          };
        };
      }
    ) np.int
  );

  tRootCheckAbort = np.nullOr (np.either np.int nonBadStr) // {
    declaresNesting = builtins.abort "ROOT-CHK-ABORT";
  };
  tRootVerifyAbort = np.nullOr (np.either owed np.str) // {
    declaresNesting = builtins.abort "ROOT-VF-ABORT";
  };
  tDepth1CheckAbort = np.nullOr (nonBadStr // { declaresNesting = builtins.abort "D1-CHK-ABORT"; });
  tDepth1VerifyAbort = np.nullOr (owed // { declaresNesting = builtins.abort "D1-VF-ABORT"; });

  arms = {
    # 1. child declaresNesting = abort
    ne-child-dn-abort-stk = evStk tChildDnAbort "a";
    ne-child-dn-abort-unelided = evUnelided tChildDnAbort "a";
    ne-child-dn-abort-cand = evCand tChildDnAbort "a";
    # 2. root declaresNesting = abort
    ne-root-dn-abort-stk = evStk tRootDnAbort "a";
    ne-root-dn-abort-unelided = evUnelided tRootDnAbort "a";
    ne-root-dn-abort-cand = evCand tRootDnAbort "a";
    # 3. depth-1 declaresNesting = abort
    ne-depth1-dn-abort-stk = evStk tDepth1DnAbort "a";
    ne-depth1-dn-abort-unelided = evUnelided tDepth1DnAbort "a";
    ne-depth1-dn-abort-cand = evCand tDepth1DnAbort "a";
    # 4. child declaresNesting = infinite recursion
    ne-child-dn-infrec-stk = evStk tChildDnInfrec "a";
    ne-child-dn-infrec-unelided = evUnelided tChildDnInfrec "a";
    ne-child-dn-infrec-cand = evCand tChildDnInfrec "a";
    # 5. unguarded-leaf functor = abort
    ne-child-functor-abort-stk = evStk tChildFunctorAbort "a";
    ne-child-functor-abort-unelided = evUnelided tChildFunctorAbort "a";
    ne-child-functor-abort-cand = evCand tChildFunctorAbort "a";
    # 6. unguarded-leaf functor.payload.elemType = abort
    ne-child-elem-abort-stk = evStk tChildElemAbort "a";
    ne-child-elem-abort-unelided = evUnelided tChildElemAbort "a";
    ne-child-elem-abort-cand = evCand tChildElemAbort "a";
    # Root and depth-1 real check/verify preservation under declaresNesting = abort
    ne-root-dn-abort-addcheck-bad-stk = evStk tRootCheckAbort "bad";
    ne-root-dn-abort-addcheck-bad-cand = evCand tRootCheckAbort "bad";
    ne-root-dn-abort-verify-bad-cand = evCand tRootVerifyAbort 0;
    ne-depth1-dn-abort-addcheck-bad-stk = evStk tDepth1CheckAbort "bad";
    ne-depth1-dn-abort-addcheck-bad-cand = evCand tDepth1CheckAbort "bad";
    ne-depth1-dn-abort-verify-bad-cand = evCand tDepth1VerifyAbort 0;
    # Abort preservation controls
    ne-cannest-abort-stock = evCand (np.nullOr (
      np.either (np.str // { canNest = builtins.abort "CNA"; }) np.int
    )) "a";
    ne-native-dn-abort = evUnelided (np.nullOr (
      np.either (np.str // { declaresNesting = builtins.abort "DNA"; }) np.int
    )) "a";
  };
in
arms.${arm} or (throw "tests-process-nesting-elide: unknown arm `${arm}'")
