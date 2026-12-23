# WHAT DISTRIBUTING A CONFIG-LEVEL PROPERTY ONTO EACH BRANCH COSTS (lib/priority.nix, `pushDownProperties`).
#
# Arms, each a whole evaluation through `evalModuleTree` over the `lib/` at `libDir`, its config forced:
#
#   keys n         n declared int options, one property-free config defining each
#   branches n     one list option defined by an unwrapped config-level `mkMerge` of n branches
#   wrapped n      one list option defined by `mkIf true` (n-1 deep) around `mkForce` around a merge of FAN branches:
#                  the corrected path, n wrapper layers over each branch
#   distributed n  the same definitions written already distributed: `x = mkMerge [ <the n layers> [ "b<i>" ] … ]`
#   mapped n       no evaluation: the FAN branch records with the n layers mapped on, one `mapAttrs` per layer
#   identity n     no evaluation: the FAN branch records as they stand
#
# `wrapped` and `distributed` serve the same list; `mapped − identity` is one map over each branch record per
# wrapper layer, the work distribution adds and nothing else. THE ROWS ARE `nrThunks` AND BYTES (values + envs +
# sets + list); no cpu row is read. The sweep, its bound and the base it compares against are
# `priority-pushdown-cost.sh`.
#
#   nix-instantiate --eval --strict --json --argstr libDir "$PWD/lib" --argstr arm wrapped --argstr n 4 ./ci/bench/priority-pushdown-cost.nix
{
  libDir,
  arm,
  n,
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
  gm = import (/. + libDir) {
    inherit prelude;
    types = genTypes;
    memo = genMemo;
    scope = genScope;
  };

  size = builtins.fromJSON n;
  fan = 4;
  idx = builtins.genList (i: i) size;
  branchIdx = builtins.genList (i: i) fan;
  lst = gm.mkOption {
    type = gm.types.listOf gm.types.str;
    default = [ ];
  };
  # innermost first: `mkForce`, then n-1 `mkIf true`
  layers = [ gm.mkForce ] ++ builtins.genList (_: gm.mkIf true) (size - 1);
  wrapAll = v: builtins.foldl' (acc: w: w acc) v layers;
  records = map (i: { x = [ "b${toString i}" ]; }) branchIdx;
  eval = modules: (gm.evalModuleTree { } modules).config;
in
if arm == "keys" then
  eval [
    {
      options = builtins.listToAttrs (
        map (i: {
          name = "k${toString i}";
          value = gm.mkOption { type = gm.types.int; };
        }) idx
      );
    }
    {
      config = builtins.listToAttrs (
        map (i: {
          name = "k${toString i}";
          value = i;
        }) idx
      );
    }
  ]
else if arm == "branches" then
  (eval [
    { options.x = lst; }
    { config = gm.mkMerge (map (i: { x = [ "b${toString i}" ]; }) idx); }
  ]).x
else if arm == "wrapped" then
  (eval [
    { options.x = lst; }
    { config = wrapAll (gm.mkMerge records); }
  ]).x
else if arm == "distributed" then
  (eval [
    { options.x = lst; }
    { config.x = gm.mkMerge (map (r: wrapAll r.x) records); }
  ]).x
else if arm == "mapped" then
  builtins.length (
    builtins.deepSeq (map (
      r: builtins.foldl' (acc: w: builtins.mapAttrs (_: w) acc) r layers
    ) records) records
  )
else if arm == "identity" then
  builtins.length (builtins.deepSeq records records)
else
  throw "priority-pushdown-cost: unknown arm '${arm}'"
