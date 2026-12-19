# `homedAt` returns a wrapper over plain leaves as it is after one presence pass (`lib/interface.nix`, `homedAt`), where
# its walks reach the same record by walking each child to its `false`. This cell compares the two live, root by root,
# over containers on plain leaves, on stock and gen submodules, on an owed copy, on nested containers and on
# `cannest-shapes.nix`'s records, at depths 0..2 below nixpkgs' `listOf`, `attrsOf` and `nullOr`.
#
# The walks are read through `homedAt` itself, over the record stating its own `canNest` answer as the live walk gives
# it (`interface.canNest`, unforced until read): the pass leaves a record stating an answer to the walks, `canNest`
# reads the stated bool as the walk's answer, and of the other walks only the held height reads the field at that
# record (which changes a held height, never whether the record is returned as it is). A reading is whether `homedAt`
# returned its input as it is (by its `name`, `check` and `merge` slots and its attribute names, never whole: a
# self-referential record's `==` does not end), read through `tryEval`, so a refusal on one side and a record on the
# other disagree.
{
  genMerge,
  interface,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  nl = nixpkgsLib;
  np = nl.types;
  inherit (import ./_fixtures/cannest-shapes.nix { inherit genMerge nixpkgsLib; }) shapes sub;
  npSub = np.submodule { options.x = nl.mkOption { type = np.int; }; };
  # a `//` copy of a gen leaf whose `verify` no completion vouches for: owed below a foreign container
  copied = t.int // {
    verify = v: if v == 0 then "zero" else null;
  };
  roots = shapes // {
    listOfInt = np.listOf np.int;
    attrsOfStr = np.attrsOf np.str;
    lazyAttrsOfInt = np.lazyAttrsOf np.int;
    nullOrInt = np.nullOr np.int;
    eitherIntStr = np.either np.int np.str;
    oneOfLeaves = np.oneOf [
      np.int
      np.str
      np.bool
    ];
    uniqInt = np.uniq np.int;
    functionToStr = np.functionTo np.str;
    coercedTo = np.coercedTo np.int toString np.str;
    listOfEnum = np.listOf (
      np.enum [
        "a"
        "b"
      ]
    );
    listOfDeferred = np.listOf np.deferredModule;
    listOfNpSub = np.listOf npSub;
    attrsOfNpSub = np.attrsOf npSub;
    attrsOfGenSub = np.attrsOf sub;
    listOfCopy = np.listOf copied;
    nullOrListOfInt = np.nullOr (np.listOf np.int);
    listOfListOfStr = np.listOf (np.listOf np.str);
    eitherIntListOf = np.either np.int (np.listOf np.str);
    # a stock submodule past the first wrapped type, where only `plainLeaf` reads it
    eitherIntNpSub = np.either np.int npSub;
    attrTag = np.attrTag { a = nl.mkOption { type = np.int; }; };
    # a stock container whose payload offers one element and whose `nestedTypes` states another: the re-homing
    # disagreement refusal, over a plain leaf
    disagreeing = np.listOf np.str // {
      nestedTypes.elemType = np.int;
    };
  };
  contexts = s: {
    root = s;
    listOf1 = np.listOf s;
    attrsOf1 = np.attrsOf s;
    nullOr1 = np.nullOr s;
    listOf2 = np.listOf (np.listOf s);
  };
  slots = builtins.intersectAttrs {
    name = null;
    check = null;
    merge = null;
  };
  # whether `homedAt` returned `s` as it is, and the walk's answer it holds there
  reading =
    s: r:
    if !(builtins.isAttrs r) then
      { notARecord = true; }
    else
      {
        identical = builtins.attrNames r == builtins.attrNames s && slots r == slots s;
        held = r.importedTypeWalkFuel or "none";
      };
  read =
    s:
    let
      x = builtins.tryEval (
        let
          o = reading s (interface.homedAt "evalModuleTree" [ "h" ] s);
        in
        builtins.deepSeq o o
      );
    in
    if x.success then x.value else "throws";
  identity = x: if builtins.isAttrs x then x.identical or x else x;
  readings = builtins.concatLists (
    builtins.attrValues (
      builtins.mapAttrs (
        name: s:
        builtins.attrValues (
          builtins.mapAttrs (ctx: x: {
            at = "${name}.${ctx}";
            homed = read x;
            walked = read (x // { canNest = interface.canNest x; });
          }) (contexts s)
        )
      ) roots
    )
  );
  at = n: (builtins.head (builtins.filter (r: r.at == n) readings)).homed;
in
{
  flake.tests.homed-leaf-pass = {
    test-the-presence-pass-returns-what-the-walks-return = {
      expr = map (r: r.at) (builtins.filter (r: identity r.homed != identity r.walked) readings);
      expected = [ ];
    };
    # the comparison is not vacuous: it meets records returned as they are, records the walks rebuild, complete or
    # hold an answer on, and refusals, and it reads each class where the presence pass's predicate decides it
    test-the-comparison-meets-each-outcome = {
      expr = {
        readings = builtins.length readings;
        overLeaves = map at [
          "listOfInt.root"
          "attrsOfStr.root"
          "lazyAttrsOfInt.root"
          "nullOrInt.root"
          "eitherIntStr.root"
          "uniqInt.root"
          "functionToStr.root"
          "listOfEnum.root"
          "listOfDeferred.root"
        ];
        overSubmodules = map (n: (at n).identical) [
          "listOfNpSub.root"
          "attrsOfNpSub.root"
          "attrsOfGenSub.root"
          "eitherIntNpSub.root"
        ];
        overCopy = (at "listOfCopy.root").identical;
        nested = map (n: (at n).held) [
          "nullOrListOfInt.root"
          "listOfListOfStr.root"
          "listOfInt.listOf1"
          "oneOfLeaves.root"
        ];
        refused = map at [ "disagreeing.root" ];
      };
      expected =
        let
          same = _: {
            identical = true;
            held = "none";
          };
        in
        {
          readings = (builtins.length (builtins.attrNames roots)) * 5;
          overLeaves = map same [
            (np.listOf np.int)
            (np.attrsOf np.str)
            (np.lazyAttrsOf np.int)
            (np.nullOr np.int)
            (np.either np.int np.str)
            (np.uniq np.int)
            (np.functionTo np.str)
            (np.listOf (
              np.enum [
                "a"
                "b"
              ]
            ))
            (np.listOf np.deferredModule)
          ];
          overSubmodules = [
            false
            false
            false
            false
          ];
          overCopy = false;
          # `oneOf` is `either`s nested to the left
          nested = [
            { fuel = 2; }
            { fuel = 2; }
            { fuel = 2; }
            { fuel = 2; }
          ];
          refused = [ "throws" ];
        };
    };
  };
}
