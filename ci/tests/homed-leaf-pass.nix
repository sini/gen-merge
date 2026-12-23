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
  roots =
    shapes
    // {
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
      # a plain container over a child stating each field `plainLeaf` reads as "not a plain leaf", or an option record
      # over an owed copy: each is walked, and each walk returns something other than the record as it is, or refuses
      childDeclaresNesting = np.listOf (np.str // { declaresNesting = true; });
      childCanNest = np.listOf (np.str // { canNest = true; });
      childThreadedForeign = np.listOf (np.str // { __threadedForeign = true; });
      childHeldTrue = np.listOf (np.str // { importedTypeWalkFuel = { }; });
      childHeldBadShape = np.listOf (np.str // { importedTypeWalkFuel.bad = 1; });
      attrTagOverCopy = np.attrTag { a = nl.mkOption { type = copied; }; };
      # the record itself stating an answer of its own, which the pass leaves to the walks; the reference arm below
      # reads through that same guard, so these are pinned by their outcome alone
      ownCanNest = np.listOf np.int // {
        canNest = true;
      };
      ownHeldBadShape = np.listOf np.int // {
        importedTypeWalkFuel.bad = 1;
      };
    }
    # a stock submodule whose `nestedTypes` throws, below each wrapper the pass meets it under: nixpkgs' guard
    # (`getSubModules`) keeps every read of a module-set record's roles off it, so each returns
    // builtins.mapAttrs (_: w: w poisoned) {
      poisonListOf = np.listOf;
      poisonAttrsOf = np.attrsOf;
      poisonEither = np.either np.int;
      poisonUniq = np.uniq;
    };
  poisoned = npSub // {
    nestedTypes = throw "homed-leaf-pass: a module-set record's nestedTypes was read";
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
  # `homedLeaf`'s records: what `modules.mergeOptionWith` takes as declared, ahead of `threadedIn` over `homedRootAt`
  leafRoots = roots // {
    int = np.int;
    str = np.str;
    bool = np.bool;
    float = np.float;
    path = np.path;
    port = np.port;
    anything = np.anything;
    raw = np.raw;
    unspecified = np.unspecified;
    package = np.package;
    nonEmptyStr = np.nonEmptyStr;
    between = np.ints.between 0 9;
    strMatching = np.strMatching "a.*";
    separated = np.separatedString ":";
    enum = np.enum [ "a" ];
    deferred = np.deferredModule;
    optionType = nl.mkOptionType { name = "plain"; };
    npSubmodule = npSub;
    genInt = t.int;
    genStr = t.str;
    leafCanNest = np.str // {
      canNest = false;
    };
    leafElemType = np.str // {
      elemType = np.int;
    };
    leafSubstructure = np.str // {
      substructure = { };
    };
    leafNestedTypes = np.str // {
      nestedTypes.elemType = np.int;
    };
    leafSubmoduleName = np.str // {
      name = "submodule";
    };
  };
  # a record whose roles throw throws here as at `homedRootAt`'s first test, which reads the same field
  homedLeaves = builtins.filter (
    n:
    let
      r = builtins.tryEval (interface.homedLeaf leafRoots.${n});
    in
    r.success && r.value
  ) (builtins.attrNames leafRoots);
  asItIs =
    s:
    let
      x = builtins.tryEval (
        let
          o = reading s (interface.homedRootAt "evalModuleTree" [ "h" ] { } s);
        in
        builtins.deepSeq o o
      );
      c = builtins.tryEval (interface.canNest s);
    in
    x.success && x.value.identical or false && x.value.held == "none" && c.success && !c.value;
in
{
  flake.tests.homed-leaf-pass = {
    # `homedLeaf t` implies `homedRootAt` returns `t` as it is and `canNest t` is `false`: the arm the declared-option
    # site takes in their place answers what they answer (`lib/interface.nix`, `homedLeaf`, change the two together).
    # It reds where `homedLeaf` widens past them (a leaf stating `elemType` taken as plain). Narrowing `homedRootAt`'s
    # plain-leaf test, alone or with `homedAt`'s twin, moves no value: the later arms return a plain leaf as it is, so
    # that direction is a cost the process plane's counts guard, not a value any cell can see
    test-homed-leaf-is-the-root-as-it-is = {
      expr = builtins.filter (n: !(asItIs leafRoots.${n})) homedLeaves;
      expected = [ ];
    };
    # the implication is not vacuous: the plain leaves hold `homedLeaf`, and the containers, gen leaves, a stock
    # submodule, `deferredModule` (a module set) and a leaf stating each field `homedLeaf` reads as "not a plain leaf"
    # do not
    test-homed-leaf-meets-the-plain-leaves = {
      expr = homedLeaves;
      expected = [
        "anything"
        "between"
        "bool"
        "enum"
        "float"
        "int"
        "nonEmptyStr"
        "npLeaf"
        "optionType"
        "package"
        "path"
        "port"
        "raw"
        "separated"
        "str"
        "strMatching"
        "unspecified"
      ];
    };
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
        walkedChild = map identity (
          map at [
            "childDeclaresNesting.root"
            "childCanNest.root"
            "childThreadedForeign.root"
            "childHeldTrue.root"
            "childHeldBadShape.root"
            "attrTagOverCopy.root"
          ]
        );
        ownAnswer = map identity (
          map at [
            "ownCanNest.root"
            "ownHeldBadShape.root"
          ]
        );
        poisoned = map (n: at n != "throws") [
          "poisonListOf.root"
          "poisonAttrsOf.root"
          "poisonEither.root"
          "poisonUniq.root"
        ];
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
          walkedChild = [
            "throws"
            false
            false
            false
            "throws"
            false
          ];
          ownAnswer = [
            false
            "throws"
          ];
          poisoned = [
            true
            true
            true
            true
          ];
        };
    };
  };
}
