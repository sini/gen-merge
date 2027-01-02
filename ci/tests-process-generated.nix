# Per-row subprocess evaluator for `tests-process.nix` block `generated-differential-rows`.
# Evaluates a single generated row (`rowKey` = index or "uncatchable-control") on `arm`
# ("candidate" | "reference") so uncatchable aborts are classified per-row without taking down the batch.
{
  genDifferentialSrc,
  generatedFixtureSrc,
}:
{
  libSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genAlgebraSrc,
  genTypesSrc,
  genMemoSrc,
  genScopeSrc,
  nixpkgsSrc,
  arm,
  label,
  chainK,
  ...
}:
let
  rowKey = label;
  rowArm = chainK;
  prelude = import "${genPreludeSrc}/lib";
  identity =
    let
      i = import "${genIdentitySrc}/lib";
    in
    if builtins.isFunction i then i { } else i;
  algebra =
    let
      a = import "${genAlgebraSrc}/lib";
    in
    if builtins.isFunction a then a { } else a;
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  genTypes = import "${genTypesSrc}/lib" { inherit prelude identity algebra; };
  genMemo = import "${genMemoSrc}/lib" { inherit prelude graph; };
  genScope = import "${genScopeSrc}/lib" {
    inherit
      prelude
      graph
      identity
      algebra
      ;
  };
  genMerge = import libSrc {
    inherit prelude;
    types = genTypes;
    memo = genMemo;
    scope = genScope;
  };
  evalRequest = r: genMerge.evalModuleTree (removeAttrs r [ "modules" ]) r.modules;
  nixpkgsLib = import "${nixpkgsSrc}/lib";

  # Minimal `observables.at` projection for single-row subprocess evaluation
  atPath = path: v: builtins.foldl' (acc: k: acc.${k}) v path;

  vocabOf = isGen: s: {
    inherit (s)
      mkOption
      mkMerge
      mkIf
      mkForce
      mkDefault
      mkOverride
      mkBefore
      mkAfter
      mkOrder
      ;
    types = if isGen then s.types // { enum = vals: s.types.enum "g29-enum" vals; } else s.types;
  };

  evalRow =
    sp:
    let
      isGen = rowArm == "candidate";
      vocab = vocabOf isGen (if isGen then genMerge else nixpkgsLib);
      mods = l: [ (sp.declMod l) ] ++ map (v: v l) sp.defVs;
      res = builtins.tryEval (
        let
          raw =
            if isGen then
              evalRequest { modules = mods vocab; }
            else
              nixpkgsLib.evalModules { modules = mods vocab; };
          val = atPath sp.obsPath { config = builtins.removeAttrs raw.config [ "_module" ]; };
        in
        builtins.deepSeq val val
      );
    in
    if res.success then "value" else "refusal";

  uncatchableSpec = {
    obsPath = [
      "config"
      "o"
    ];
    declMod = l: { options.o = l.mkOption { type = l.types.int; }; };
    defVs = [ (l: { o = builtins.abort "g29-uncatchable-control"; }) ];
  };
in
if rowKey == "uncatchable-control" then
  evalRow uncatchableSpec
else
  # Evaluate single row `rowKey` via `_fixtures/generated.nix` (`face1Specs` is lazy)
  let
    i = builtins.fromJSON rowKey;
    fx = import generatedFixtureSrc {
      lib = nixpkgsLib;
      inherit genMerge evalRequest;
      differential = import "${genDifferentialSrc}/lib";
      seed0 = i;
      count = 1;
      foreignCount = 0;
    };
  in
  evalRow (builtins.head fx.face1Specs)
