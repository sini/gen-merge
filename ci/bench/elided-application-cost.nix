# WHAT AN ELIDED FUNCTION-MODULE APPLICATION COSTS BEYOND A PLAIN MODULE'S.
#
# A function module whose every formal the evaluation already holds (`{ config, ... }:`) is applied to
# that set as it stands, in both strata: the value stratum's `callM` passes `baseArgs` and the
# declaration stratum's `callD` passes `declArgs`. The set either would serve otherwise is spelled only
# in the branch that builds it, so an elided application allocates nothing for it. Two arms import the
# SAME n modules, each defining one declared option: as a plain set (`attrs`) or as a function of
# `config` that never reads it (`fn`). Both resolve to the same config, so the counter difference is
# what the applications cost.
#
# THE ROW IS `nrThunks`, NAMED; no cpu row is read. MARGINAL, NOT TOTAL: each arm runs at two sizes, so
# a fixed set-up overhead cancels.
#
# RUN (per arm; the sweep, with its bound, is `elided-application-cost.sh`):
#   nix-instantiate --eval --strict --json --argstr arm fn --argstr n 64 ./ci/bench/elided-application-cost.nix
{
  arm ? "fn",
  n ? "64",
}:
let
  fromLock =
    name:
    let
      lock = builtins.fromJSON (builtins.readFile ../../flake.lock);
      node = lock.nodes.${name}.locked;
    in
    builtins.fetchTree {
      inherit (node)
        type
        owner
        repo
        rev
        narHash
        ;
    };
  prelude = import "${fromLock "gen-prelude"}/lib";
  genTypes = import "${fromLock "gen-types"}" { inherit prelude; };
  genMemo = import "${fromLock "gen-memo"}" { inherit prelude; };
  genScope = import "${fromLock "gen-scope"}" { inherit prelude; };
  gm = import ../../lib {
    inherit prelude;
    types = genTypes;
    memo = genMemo;
    scope = genScope;
  };

  idx = builtins.genList (i: i) (builtins.fromJSON n);
  defs =
    if arm == "attrs" then
      map (i: { config."o${toString i}" = i; }) idx
    else if arm == "fn" then
      map (i: { config, ... }: { config."o${toString i}" = i; }) idx
    else
      throw "unknown arm";
in
(gm.evalModuleTree { } (
  [
    {
      options = builtins.listToAttrs (
        map (i: {
          name = "o${toString i}";
          value = gm.mkOption {
            type = gm.types.int;
            default = 0;
          };
        }) idx
      );
    }
  ]
  ++ defs
)).config
