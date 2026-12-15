{
  evalRequest,
  genMerge,
  nixpkgsLib,
}:
let
  gmT = genMerge.types;
  # Mount a gen-merge-typed option in a REAL nixpkgs `lib.evalModules` (the exact corpus path: a nixpkgs
  # option whose `type` is a gen-merge type), read back the resolved config value.
  mount =
    type: def:
    (nixpkgsLib.evalModules {
      modules = [
        { options.x = nixpkgsLib.mkOption { inherit type; }; }
        { config.x = def; }
      ];
    }).config.x;
  # The 14-field nixpkgs `mkOptionType` protocol (lib/types.nix at the corpus pin).
  protocolFields = [
    "_type"
    "name"
    "description"
    "descriptionClass"
    "deprecationMessage"
    "check"
    "merge"
    "emptyValue"
    "getSubOptions"
    "getSubModules"
    "substSubModules"
    "typeMerge"
    "nestedTypes"
    "functor"
  ];
  strMod = {
    options.y = nixpkgsLib.mkOption { type = gmT.str; };
  };
  resolves = e: (builtins.tryEval (builtins.deepSeq e e)).success;
  # A NESTING TYPE'S `name`. One construction
  # of a KIND read on a SIDE: the kind `tree` is nixpkgs' `(lib.evalModules …).type` against gen's
  # tree type, the kind `submodule` nixpkgs' `submodule` (`submoduleWith`, its caller's `specialArgs`)
  # against gen's (`withArgs`). `ref` is nixpkgs' type in nixpkgs' eval, `own` gen's type in gen's
  # eval, `foreign` gen's type in nixpkgs' eval; `voc` is the container vocabulary. A cell is
  # `e: { mods; specialArgs; types; defs; root; rootSpecialArgs; docs; }`, read over `e`, the side's
  # vocabulary, and defaults to a name-reading module under `attrsOf` with `{ x = { }; }`. The answer
  # is `{ v; }` or `{ refused = true; }`, so a refusal compares beside a value.
  nameCellOf =
    kind: side: voc: cell:
    let
      isRef = side == "ref";
      e = {
        L = if isRef then nixpkgsLib else genMerge;
        leaf = if isRef then nixpkgsLib.types else gmT;
        ty = if voc == "np" then nixpkgsLib.types else gmT;
        R = if side == "own" then genMerge else nixpkgsLib;
        plain =
          { name, ... }:
          {
            options.a = e.L.mkOption {
              type = e.leaf.str;
              default = name;
            };
          };
        treeOf =
          mods: specialArgs:
          (if isRef then nixpkgsLib.evalModules else evalRequest) {
            modules = mods;
            inherit specialArgs;
          };
        T =
          if kind == "tree" then
            (e.treeOf c.mods c.specialArgs).type
          else if isRef then
            nixpkgsLib.types.submoduleWith {
              modules = c.mods;
              inherit (c) specialArgs;
              shorthandOnlyDefinesConfig = true;
            }
          else
            (gmT.submodule c.mods).withArgs c.specialArgs;
      };
      c = {
        mods = [ e.plain ];
        specialArgs = { };
        types = [ (e.ty.attrsOf e.T) ];
        defs = [ { x = { }; } ];
        root = [ ];
        docs = false;
      }
      // cell e;
      engine = if side == "own" then evalRequest else nixpkgsLib.evalModules;
      r =
        if c.docs then
          (e.T.getSubOptions [ "s" ]).a.default
        else
          (engine (
            {
              modules =
                map (type: { options.s = e.R.mkOption { inherit type; }; }) c.types
                ++ map (d: { s = d; }) c.defs
                ++ c.root;
            }
            // (if c ? rootSpecialArgs then { specialArgs = c.rootSpecialArgs; } else { })
          )).config.s;
      t = builtins.tryEval (builtins.deepSeq r r);
    in
    if t.success then { v = t.value; } else { refused = true; };
  # A container cell: nixpkgs, and gen's type in both engines under both container vocabularies.
  nameClassOf = kind: cell: answer: {
    expr = {
      ref = nameCellOf kind "ref" "np" cell;
      own = nameCellOf kind "own" "gen" cell;
      ownNp = nameCellOf kind "own" "np" cell;
      foreign = nameCellOf kind "foreign" "gen" cell;
      foreignNp = nameCellOf kind "foreign" "np" cell;
    };
    expected = {
      ref = answer;
      own = answer;
      ownNp = answer;
      foreign = answer;
      foreignNp = answer;
    };
  };
  # An edge cell: each engine under its own container vocabulary.
  nameEdgeOf = kind: cell: answer: {
    expr = {
      ref = nameCellOf kind "ref" "np" cell;
      own = nameCellOf kind "own" "gen" cell;
      foreign = nameCellOf kind "foreign" "np" cell;
    };
    expected = {
      ref = answer;
      own = answer;
      foreign = answer;
    };
  };
in
{
  inherit
    gmT
    mount
    nameCellOf
    nameClassOf
    nameEdgeOf
    protocolFields
    resolves
    strMod
    ;
}
