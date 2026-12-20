# `canNest`'s answer, held on a record `homedAt` returns as it is, under the engine's own name `importedTypeWalkFuel`
# (`lib/interface.nix`, `homedAt`'s last arms, and `canNest`'s held read). The walk is monotone in its fuel, so a held `true` is its answer at any fuel, and a `false` is
# held as the fuel it needs (the record's height): a walk meeting the record with less answers its exhaustion `true`,
# as it does walking the record.
#
# What the cells hold, over representative shapes, nixpkgs' and gen's:
#   - a held answer IS the walk's, at every fuel a walk can meet the record with (below foreign and gen containers);
#   - which records hold, and what: a recognised container whose element is not a leaf holds its height, a container
#     over leaves and an unrecognised record answering `false` hold nothing, an unrecognised `true` holds `true`;
#   - the homed record is the engine's own fold type and nothing a reader enumerates: the option record, its `type`,
#     `getSubOptions` and nixpkgs' docs list (`optionAttrSetToDocList`) are those of the declared type;
#   - holding the answer forces nothing earlier, and the merged values are unchanged.
# SCOPE: the agreement cells compare answers; the pins of WHICH records hold and in what shape (`held`, `heldHeight`,
# `which-records-hold`) are mechanism pins inside them, and a correct change of the holding predicate or shape reds them
# though every answer still agrees. The forcing guard at the whole fuel is an answer-neutral cost guard: no cell here
# reds if it is dropped (the process plane's counts are its oracle).
{
  genMerge,
  genTypes,
  interface,
  nixpkgsLib,
  prelude,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  nl = nixpkgsLib;
  np = nl.types;

  sub = t.submodule { options.x = gm.mkOption { type = t.int; }; };
  npSub = np.submodule { options.x = nl.mkOption { type = np.int; }; };
  # the shape nixpkgs' `pkgs.formats.json` states: a self-referential value type
  json =
    let
      v =
        np.nullOr (
          np.oneOf [
            np.bool
            np.int
            np.str
            (np.attrsOf v)
            (np.listOf v)
          ]
        )
        // {
          description = "JSON value";
        };
    in
    v;
  # an unrecognised record that may nest and states the opt-out (`declaresNesting = false`): returned as it is
  optedOut = np.coercedTo np.int (x: { inherit x; }) (np.either sub np.str) // {
    declaresNesting = false;
  };

  shapes = {
    npSubmodule = npSub;
    npAttrsOfSubmodule = np.attrsOf npSub;
    npAttrsOfStr = np.attrsOf np.str;
    npListOfListOfStr = np.listOf (np.listOf np.str);
    npEither = np.either np.str np.int;
    npOneOf = np.oneOf [
      np.str
      np.int
      (np.listOf np.str)
    ];
    npNullOr = np.nullOr (np.listOf np.str);
    npCoercedTo = np.coercedTo np.str (x: [ x ]) (np.listOf np.str);
    npFunctionTo = np.functionTo (np.listOf np.str);
    jsonSettings = np.attrsOf json;
    optedOut = optedOut;
    genAttrsOfStr = t.attrsOf t.str;
    genAttrsOfSubmodule = t.attrsOf sub;
  };

  homed = s: interface.homedAt "evalModuleTree" [ "h" ] s;
  ev = s: gm.evalModuleTree { } [ { options.h = gm.mkOption { type = s; }; } ];
  # `x` `k` levels below a chain of nixpkgs' `listOf`, and of gen's
  npDeep = k: x: if k == 0 then x else npDeep (k - 1) (np.listOf x);
  genDeep = k: x: if k == 0 then x else genDeep (k - 1) (t.listOf x);
  # the depths about the walk's fuel (32): the held record met with its whole fuel, with more than its height left,
  # with exactly its height, with less, and past the walk's exhaustion
  depths = [
    0
    1
    29
    30
    31
    32
    33
  ];
  heldOf = s: (homed s).importedTypeWalkFuel or "none";

  # ── THE CACHED AGAINST THE UNCACHED WALK ──
  # Every comparison below builds one structure twice: over the record `homedAt` returned (cached) and over that
  # same record with its held answer removed (uncached: the walk there is the walk without the cache, over exactly the
  # record homing returned, so any difference is the cache's and none is homing's). An answer is read
  # through `tryEval`, so a throw is an outcome compared like a value. Nothing is assumed of the fuel: the grids sweep
  # every depth the walk can meet a held record at, from its whole fuel (depth 0) past its exhaustion (depth 33, 34).
  uncached =
    r:
    if builtins.isAttrs r && r ? importedTypeWalkFuel then
      removeAttrs r [ "importedTypeWalkFuel" ]
    else
      r;
  outcome =
    x:
    let
      r = builtins.tryEval (interface.canNest x);
    in
    if r.success then r.value else "throws";
  allDepths = builtins.genList (k: k) 35;
  npListN = n: x: if n == 0 then x else npListN (n - 1) (np.listOf x);
  # held `false` records of height 2, 3 and 5; held `true` records, one decided by a nesting member (`optedOut`),
  # one by the walk's exhaustion (an unrecognised record over a self-referential type, stating the opt-out so homing
  # returns it as it is)
  heldFalse = {
    h2 = npListN 2 np.str;
    h3 = npListN 3 np.str;
    h5 = npListN 5 np.str;
  };
  heldTrue = {
    inherit optedOut;
    exhausted = np.functionTo json // {
      declaresNesting = false;
    };
  };
  heldAll = heldFalse // heldTrue;
  # a sibling the walk reaches only if the held branch answers `false`: a nesting type, a leaf, and a record whose walk
  # throws (its declared element), so a sibling's forcing is observed as an outcome
  throwing = {
    name = "throwing";
    description = "throwing";
    getSubModules = null;
    nestedTypes.elemType = throw "SIBLING-WALKED";
  };
  siblings = {
    nesting = sub;
    leaf = np.str;
    inherit throwing;
  };
  sibDepths = [
    0
    1
    26
    27
    28
    29
    30
    31
    32
  ];
  # (cached outcome, uncached outcome) over a grid
  pairsOver =
    f: g:
    map (x: [
      (outcome (f x))
      (outcome (g x))
    ]);
  agreeing = ps: builtins.all (p: builtins.elemAt p 0 == builtins.elemAt p 1) ps;
  counts =
    ps:
    let
      us = map (p: builtins.elemAt p 1) ps;
    in
    {
      true = builtins.length (builtins.filter (u: u == true) us);
      false = builtins.length (builtins.filter (u: u == false) us);
      throws = builtins.length (builtins.filter (u: u == "throws") us);
    };
in
{
  flake.tests.cannest-held = {
    # a held height answers as the walk does at every depth it is met at: `false` with its height left, `true` below
    test-a-held-height-is-the-walk-s-answer-at-every-fuel =
      let
        s = shapes.npListOfListOfStr;
        held = homed s;
      in
      {
        expr = {
          held = held.importedTypeWalkFuel or "none";
          np = map (k: interface.canNest (npDeep k held)) depths;
          npAgrees = map (k: interface.canNest (npDeep k held) == interface.canNest (npDeep k s)) depths;
          gen = map (k: interface.canNest (genDeep k held)) depths;
          genAgrees = map (k: interface.canNest (genDeep k held) == interface.canNest (genDeep k s)) depths;
        };
        expected = {
          held.fuel = 2;
          np = [
            false
            false
            false
            false
            true
            true
            true
          ];
          npAgrees = map (_: true) depths;
          gen = [
            false
            false
            false
            false
            true
            true
            true
          ];
          genAgrees = map (_: true) depths;
        };
      };
    # every held record, at every depth below nixpkgs' and gen's `listOf` (fuel 32 down to 0, then past exhaustion):
    # the cached walk's outcome is the uncached one's. The absolute answers pin the boundary of each held `false`:
    # `false` with at least its height left (depth <= 32 - h), `true` from the exhaustion below it, with depth
    # 32 - h + 1 the first, and depth 32 the walk meeting the record with exactly no fuel
    test-cached-and-uncached-agree-at-every-fuel =
      let
        grid =
          deep:
          builtins.mapAttrs (
            _: s:
            let
              r = homed s;
            in
            map (k: [
              (outcome (deep k r))
              (outcome (deep k (uncached r)))
            ]) allDepths
          ) heldAll;
        np' = grid npDeep;
        gen' = grid genDeep;
        firstTrue = ps: builtins.length (builtins.filter (p: builtins.elemAt p 1 == false) ps);
      in
      {
        expr = {
          npAgree = builtins.mapAttrs (_: agreeing) np';
          genAgree = builtins.mapAttrs (_: agreeing) gen';
          # how many depths answer `false` uncached: 33 - h for a held `false`, none for a held `true`
          npFalseDepths = builtins.mapAttrs (_: firstTrue) np';
          held = builtins.mapAttrs (
            _: s:
            let
              h = heldOf s;
            in
            if builtins.isAttrs h then h.fuel or "true" else h
          ) heldAll;
        };
        expected = {
          npAgree = builtins.mapAttrs (_: _: true) heldAll;
          genAgree = builtins.mapAttrs (_: _: true) heldAll;
          npFalseDepths = {
            h2 = 31;
            h3 = 30;
            h5 = 28;
            optedOut = 0;
            exhausted = 0;
          };
          held = {
            h2 = 2;
            h3 = 3;
            h5 = 5;
            optedOut = "true";
            exhausted = "true";
          };
        };
      };
    # sibling branches: a held record beside a sibling under a stock `either`, each at its own depth, in both orders.
    # Where the held branch answers by exhaustion the sibling is not walked; where it answers `false` the sibling is,
    # and a throwing sibling throws. The cached outcome is the uncached one's in every cell, throws included, and the
    # grid holds all three outcomes
    test-cached-and-uncached-agree-beside-a-sibling =
      let
        cells = builtins.concatMap (
          hn:
          builtins.concatMap (
            sn:
            builtins.concatMap (
              i:
              map (j: {
                inherit
                  hn
                  sn
                  i
                  j
                  ;
              }) sibDepths
            ) sibDepths
          ) (builtins.attrNames siblings)
        ) (builtins.attrNames heldAll);
        at =
          first: c: h:
          let
            a = npDeep c.i h;
            b = npDeep c.j siblings.${c.sn};
          in
          if first then np.either a b else np.either b a;
        grid =
          first:
          map (c: [
            (outcome (at first c (homed heldAll.${c.hn})))
            (outcome (at first c (uncached (homed heldAll.${c.hn}))))
          ]) cells;
        heldFirst = grid true;
        siblingFirst = grid false;
      in
      {
        expr = {
          heldFirst = agreeing heldFirst;
          siblingFirst = agreeing siblingFirst;
          heldFirstOutcomes = counts heldFirst;
          siblingFirstOutcomes = counts siblingFirst;
        };
        expected = {
          heldFirst = true;
          siblingFirst = true;
          heldFirstOutcomes = {
            true = 991;
            false = 112;
            throws = 112;
          };
          siblingFirstOutcomes = {
            true = 743;
            false = 112;
            throws = 360;
          };
        };
      };
    # cycles: a self-referential stock type holding a held record as a member (`either held (listOf self)`), and a
    # held record at every depth below the recursive JSON type's own list chain; the cached outcome is the uncached
    # one's at every depth
    test-cached-and-uncached-agree-in-a-cycle =
      let
        cyc =
          h:
          let
            v = np.either h (np.listOf v);
          in
          v;
        grid = builtins.mapAttrs (
          _: s:
          map (k: [
            (outcome (npDeep k (cyc (homed s))))
            (outcome (npDeep k (cyc (uncached (homed s)))))
          ]) allDepths
        ) heldAll;
      in
      {
        expr = builtins.mapAttrs (_: agreeing) grid;
        expected = builtins.mapAttrs (_: _: true) heldAll;
      };
    # errors and forcing: a record whose walk throws below a fuel boundary, held nowhere (homing walks it whole and
    # throws, as it does without the cache) and walked declared: it throws where the walk reaches its throwing element
    # and answers `true` where exhaustion stops the walk first. A held record whose unread parts throw is read without
    # forcing them, at every depth, cached and uncached alike
    test-errors-surface-as-the-walk-s =
      let
        bad = np.listOf (np.listOf throwing);
        unread = npListN 3 np.str // {
          description = throw "UNREAD";
          getSubOptions = throw "UNREAD";
          emptyValue = throw "UNREAD";
        };
        ks = [
          0
          29
          30
          31
          32
          33
        ];
        both =
          r:
          map (k: [
            (outcome (npDeep k r))
            (outcome (npDeep k (uncached r)))
          ]) ks;
      in
      {
        expr = {
          declared = map (k: outcome (npDeep k bad)) ks;
          homedBad = both (homed bad);
          unread = both (homed unread);
        };
        expected = {
          declared = [
            "throws"
            "throws"
            "throws"
            true
            true
            true
          ];
          homedBad = map (_: [
            "throws"
            "throws"
          ]) ks;
          unread = [
            [
              false
              false
            ]
            [
              false
              false
            ]
            [
              true
              true
            ]
            [
              true
              true
            ]
            [
              true
              true
            ]
            [
              true
              true
            ]
          ];
        };
      };
    # ── THE KEYED WALK (the stated-step chains' FACTS, `walk` in `threadedForeignWith`) ──
    # The keyed walk is not exported: it is reached through a copy of `lib/interface.nix` read off the source, with
    # its relative imports made absolute and ONE access hook (`threadedForeignWith "keyed-walk"` answers `walk`), each
    # rewrite required to match exactly once. Its FACTS (answer `v`, `cut`, and the children by key `at`, all the way
    # down) over a held record equal its facts over the same record without the held field, with the held record met
    # at fuel above, AT and BELOW its height and at exactly 0: the keyed walk reads no answer `homedAt` holds
    test-the-keyed-walk-s-facts-are-the-uncached-walk-s =
      let
        src = builtins.readFile ../../lib/interface.nix;
        once = needle: builtins.length (nl.splitString needle src) == 2;
        rewrites = [
          {
            from = "    in\n    threads: door: loc0: t:\n";
            to = "    in\n    threads: if threads == \"keyed-walk\" then walk else door: loc0: t:\n";
          }
          {
            from = "{\n  inherit\n    importedHeadJudge\n";
            to = "{\n  inherit\n    threadedForeignWith\n    importedHeadJudge\n";
          }
        ];
        patched =
          if builtins.all (r: once r.from) rewrites then
            builtins.replaceStrings ([ "import ./" ] ++ map (r: r.from) rewrites) (
              [ "import ${../../lib}/" ] ++ map (r: r.to) rewrites
            ) src
          else
            throw "cannest-held: the keyed walk's access hooks no longer match lib/interface.nix";
        unused = throw "cannest-held: the keyed walk reads no engine argument";
        copy = import (builtins.toFile "interface-keyed-walk.nix" patched) {
          inherit prelude;
          types = genTypes;
          showOption = nl.showOption;
          showConflict = unused;
          mergeDescriptorDefault = unused;
          nestedTreeAt = unused;
          emptyTreeAt = unused;
          mergeDefsThreaded = unused;
          constructors = unused;
        };
        walk = copy.threadedForeignWith "keyed-walk" copy.importedTypeWalkFuel;
        facts = f: {
          inherit (f) v cut;
          at = builtins.mapAttrs (_: x: if builtins.isList x then map facts x else facts x) f.at;
        };
        h3 = homed heldFalse.h3;
        tr = homed optedOut;
        # depth 29 meets the height-3 record with fuel 3 (= its height), 30 with 2, 31 with 1, 32 with exactly 0
        ks = [
          0
          28
          29
          30
          31
          32
        ];
        both = r: map (k: facts (walk (npDeep k r)) == facts (walk (npDeep k (uncached r)))) ks;
        # the facts at the held record itself, k levels down the chain's single key
        at' = k: f: if k == 0 then f else at' (k - 1) f.at.elemType;
        here = r: k: {
          inherit (at' k (walk (npDeep k r))) v cut;
          keys = builtins.attrNames (at' k (walk (npDeep k r))).at;
        };
      in
      {
        expr = {
          copyIsTheEngine = copy.canNest h3 == interface.canNest h3 && walk h3 != null;
          heldHeight = h3.importedTypeWalkFuel.fuel;
          heldFalse = both h3;
          heldTrue = both tr;
          atHeight = here h3 29;
          belowHeight = here h3 30;
          atZero = here h3 32;
        };
        expected = {
          copyIsTheEngine = true;
          heldHeight = 3;
          heldFalse = map (_: true) ks;
          heldTrue = map (_: true) ks;
          atHeight = {
            v = false;
            cut = false;
            keys = [ "elemType" ];
          };
          belowHeight = {
            v = true;
            cut = true;
            keys = [ "elemType" ];
          };
          atZero = {
            v = true;
            cut = true;
            keys = [ "elemType" ];
          };
        };
      };
    # ── THE HELD ANSWER IS THE ENGINE'S ──
    # `homedAt` alone writes it, under the engine's own name (`importedTypeWalkFuel`, `{ }` or `{ fuel = h; }`), never
    # under `canNest`; it is held on the engine's own fold type and on nothing a reader is handed: the option
    # record's `type` and every attribute name of it, the docs list and `getSubOptions` are the declared type's (the
    # cells above), and so is the element a gen container built over a foreign type states. A `canNest` an author
    # writes on their own type, or a foreign (nixpkgs) type carrying one, is read exactly as the base lib reads it:
    # a bool at any fuel as written (these vectors, homed and declared, are the base lib's), and an attrset refused
    # as base refuses it (`ci/tests-error/cannest-held-shape.nix`). Homing a record that already holds the engine's
    # answer holds the same answer
    test-the-held-answer-is-the-engine-s =
      let
        npLL = heldFalse.h3;
        authoredFalse = npLL // {
          canNest = false;
        };
        authoredTrue = np.either np.str np.int // {
          canNest = true;
        };
        foreignField = np.attrsOf (np.listOf np.str) // {
          canNest = false;
        };
        authoredTrueDeep = npLL // {
          canNest = true;
        };
        genAuthored = t.attrsOf (t.listOf t.str) // {
          canNest = true;
        };
        at = map (k: k * 4) (builtins.genList (i: i) 9);
        readAsWritten = x: map (k: outcome (npDeep k x)) at;
      in
      {
        expr = {
          optionType = builtins.mapAttrs (
            _: s: (ev s).options.h.type ? importedTypeWalkFuel || (ev s).options.h.type ? canNest
          ) shapes;
          genElement = {
            carries = (t.listOf npLL).carries.element ? importedTypeWalkFuel;
            nestedTypes = (t.listOf npLL).nestedTypes.elemType ? importedTypeWalkFuel;
          };
          authoredFalse = {
            declared = readAsWritten authoredFalse;
            homed = readAsWritten (homed authoredFalse);
          };
          authoredTrue = {
            declared = readAsWritten authoredTrue;
            homed = readAsWritten (homed authoredTrue);
          };
          foreignField = {
            declared = readAsWritten foreignField;
            homed = readAsWritten (homed foreignField);
          };
          authoredTrueDeep = {
            declared = readAsWritten authoredTrueDeep;
            homed = readAsWritten (homed authoredTrueDeep);
          };
          genAuthored = {
            declared = readAsWritten genAuthored;
            homed = readAsWritten (homed genAuthored);
          };
          rehomed = builtins.mapAttrs (_: s: heldOf (homed s) == heldOf s) heldAll;
        };
        expected = {
          optionType = builtins.mapAttrs (_: _: false) shapes;
          genElement = {
            carries = false;
            nestedTypes = false;
          };
          # an authored `false` answers `false` wherever the walk reaches it, depth 32 included (its held read
          # precedes the fuel test, as it did before this cache)
          authoredFalse = {
            declared = [
              false
              false
              false
              false
              false
              false
              false
              false
              false
            ];
            homed = [
              false
              false
              false
              false
              false
              false
              false
              false
              false
            ];
          };
          # homing re-homes a recognised `either` stating `true` as gen's `either` over its (leaf) members, which states
          # no field: it answers `false` until the walk's exhaustion. That is homing's answer without this cache too
          # (the same cell on the base lib reads the same vectors, every `declared` and `homed` above and below)
          authoredTrue = {
            declared = map (_: true) at;
            homed = [
              false
              false
              false
              false
              false
              false
              false
              false
              true
            ];
          };
          foreignField = {
            declared = map (_: false) at;
            homed = map (_: false) at;
          };
          # an authored `true` on a recognised container: homing re-homes it as gen's container over its leaves, which
          # states no field, as the base lib does
          authoredTrueDeep = {
            declared = map (_: true) at;
            homed = [
              false
              false
              false
              false
              false
              false
              false
              false
              true
            ];
          };
          # gen's own container stating `true`: its own home, read as written
          genAuthored = {
            declared = map (_: true) at;
            homed = map (_: true) at;
          };
          rehomed = builtins.mapAttrs (_: _: true) heldAll;
        };
      };
    # FORCING: the held height read below the whole fuel, beside a sibling whose forcing throws (caught here by
    # `tryEval`, as a poison a caller catches). Where the height answers the exhaustion `true` the sibling is never
    # forced; at the height and above it is, and the poison surfaces. The cached and uncached walks agree at each
    # fuel, held first and sibling first, below nixpkgs' `either` and through gen's `listOf`
    test-forcing-beside-a-caught-poison-is-the-walk-s =
      let
        h = homed heldFalse.h3;
        # the held record k levels down the left branch; the poison one level down the right
        pair =
          first: k: r:
          if first then
            np.either (npDeep k r) (np.listOf throwing)
          else
            np.either (np.listOf throwing) (npDeep k r);
        # depths 28, 29 meet the height-3 record with 3 or more fuel; 30, 31 with less (the either adds one level)
        ks = [
          27
          28
          29
          30
          31
        ];
        row = first: r: map (k: outcome (pair first k r)) ks;
        genRow = r: map (k: outcome (t.listOf (pair true k r))) ks;
      in
      {
        expr = {
          heldFirst = {
            cached = row true h;
            uncached = row true (uncached h);
          };
          poisonFirst = {
            cached = row false h;
            uncached = row false (uncached h);
          };
          throughGen = {
            cached = genRow h;
            uncached = genRow (uncached h);
          };
        };
        expected = {
          heldFirst = {
            cached = [
              "throws"
              "throws"
              true
              true
              true
            ];
            uncached = [
              "throws"
              "throws"
              true
              true
              true
            ];
          };
          poisonFirst = {
            cached = map (_: "throws") ks;
            uncached = map (_: "throws") ks;
          };
          throughGen = {
            cached = [
              "throws"
              true
              true
              true
              true
            ];
            uncached = [
              "throws"
              true
              true
              true
              true
            ];
          };
        };
      };
    # THE HEIGHT FOLD meets no held `true`: it runs only on a record the walk answered `false` at the whole fuel, and a
    # held `true` anywhere the walk reaches answers `true`. A held `true` below recognised containers makes them may-nest
    # (re-homed, holding no height), at every depth where the walk reaches it; below the walk's reach it is never
    # walked. A held `false` below a held `false` is folded: the parent's height is the child's plus its own levels
    test-the-height-fold-meets-no-held-true-child =
      let
        tr = homed optedOut;
        f3 = homed heldFalse.h3;
        overTrue = k: npListN k tr;
        overFalse = k: npListN k f3;
      in
      {
        expr = {
          trueChild =
            map
              (k: {
                held = heldOf (overTrue k);
                answer = outcome (homed (overTrue k));
                uncached = outcome (overTrue k);
              })
              [
                1
                2
                5
                30
                31
                32
                33
              ];
          falseChild = map (k: heldOf (overFalse k)) [
            1
            2
            5
          ];
          falseChildAgrees = map (
            k: outcome (npDeep k (homed (overFalse 2))) == outcome (npDeep k (uncached (homed (overFalse 2))))
          ) allDepths;
        };
        expected = {
          trueChild =
            map
              (_: {
                held = "none";
                answer = true;
                uncached = true;
              })
              [
                1
                2
                5
                30
                31
                32
                33
              ];
          # one level adds one to the height; one level over the held record is a container over a non-leaf, so held
          falseChild = [
            { fuel = 4; }
            { fuel = 5; }
            { fuel = 8; }
          ];
          falseChildAgrees = map (_: true) allDepths;
        };
      };
    # a held `true` answers as the walk does at every depth
    test-a-held-true-is-the-walk-s-answer-at-every-fuel =
      let
        held = homed optedOut;
      in
      {
        expr = {
          held = held.importedTypeWalkFuel or "none";
          agrees = map (k: interface.canNest (npDeep k held) == interface.canNest (npDeep k optedOut)) depths;
          at = map (k: interface.canNest (npDeep k held)) depths;
        };
        expected = {
          held = { };
          agrees = map (_: true) depths;
          at = map (_: true) depths;
        };
      };
    # which records hold an answer, and which: the height of a recognised container whose element is not a leaf;
    # nothing for one over leaves, for an unrecognised `false`, or for a record re-homed, threaded or gen's own; `true`
    # for a recognised closed graph of plain members, returned as it is (`plain` in `homedAt`, `ci/tests/plain-graph.nix`)
    test-which-records-hold-an-answer = {
      expr = builtins.mapAttrs (
        _: s:
        let
          h = heldOf s;
        in
        if builtins.isAttrs h then h.fuel or "true" else h
      ) shapes;
      expected = {
        npSubmodule = "none";
        npAttrsOfSubmodule = "none";
        npAttrsOfStr = "none";
        npListOfListOfStr = 2;
        npEither = "none";
        npOneOf = 2;
        npNullOr = 2;
        npCoercedTo = "none";
        npFunctionTo = "none";
        jsonSettings = "true";
        optedOut = "true";
        genAttrsOfStr = "none";
        genAttrsOfSubmodule = "none";
      };
    };
    # every shape: the homed record answers as the declared one, and a held answer is the walk's on the record
    # without it, at the whole fuel
    test-a-homed-record-answers-as-the-declared-one = {
      expr = builtins.mapAttrs (
        _: s:
        let
          r = homed s;
        in
        interface.canNest r == interface.canNest s
        && (
          !(builtins.isAttrs r && r ? importedTypeWalkFuel)
          || interface.canNest r == interface.canNest (removeAttrs r [ "importedTypeWalkFuel" ])
        )
      ) shapes;
      expected = builtins.mapAttrs (_: _: true) shapes;
    };
    # nixpkgs' recursive value type: the homed type terminates, and answers as the declared one at every depth
    test-a-recursive-value-type-answers-at-every-depth =
      let
        r = homed json;
      in
      {
        expr = {
          homed = interface.canNest r;
          at = map (k: interface.canNest (npDeep k r) == interface.canNest (npDeep k json)) depths;
        };
        expected = {
          homed = true;
          at = map (_: true) depths;
        };
      };
    # the option record and its `type` are the declared ones: the same names, and `type` the declared value itself
    # wherever nixpkgs' record states it (a module-set type is restated by nixpkgs' fix-up, on both engines)
    test-the-option-record-states-the-declared-type = {
      expr = builtins.mapAttrs (
        _: s:
        let
          o = (ev s).options.h;
        in
        {
          type = [ o.type ] == [ s ];
          typeNames = builtins.attrNames o.type == builtins.attrNames s;
        }
      ) shapes;
      expected = builtins.mapAttrs (_: s: {
        type =
          [ (nl.evalModules { modules = [ { options.h = nl.mkOption { type = s; }; } ]; }).options.h.type ]
          == [ s ];
        typeNames = true;
      }) shapes;
    };
    # what nixpkgs' manual reads: the docs list over the evaluation's options, and a submodule's sub-options
    test-the-docs-read-the-declared-type = {
      expr = builtins.mapAttrs (
        _: s:
        let
          docs = nl.optionAttrSetToDocList (ev s).options;
        in
        {
          names = map (d: d.name) docs;
          types = map (d: d.type or null) docs;
          subOptions = builtins.attrNames ((ev s).options.h.type.getSubOptions [ "h" ]);
        }
      ) shapes;
      expected = builtins.mapAttrs (
        _: s:
        let
          docs =
            nl.optionAttrSetToDocList
              (nl.evalModules { modules = [ { options.h = nl.mkOption { type = s; }; } ]; }).options;
        in
        {
          names = map (d: d.name) docs;
          types = map (d: d.type or null) docs;
          subOptions = builtins.attrNames (s.getSubOptions [ "h" ]);
        }
      ) shapes;
    };
    # a type whose unread parts throw folds: nothing the held answer reads is read earlier than the fold reads it
    test-holding-the-answer-forces-nothing-earlier =
      let
        poisoned = np.listOf (np.listOf np.str) // {
          description = throw "POISON-DESCRIPTION";
          getSubOptions = throw "POISON-SUBOPTIONS";
          emptyValue = throw "POISON-EMPTY";
        };
        r = homed poisoned;
      in
      {
        expr = {
          value =
            (gm.evalModuleTree { } [
              { options.h = gm.mkOption { type = poisoned; }; }
              { config.h = [ [ "x" ] ]; }
            ]).config.h;
          held = r.importedTypeWalkFuel.fuel or "none";
          walked = interface.canNest r;
        };
        expected = {
          value = [ [ "x" ] ];
          held = 2;
          walked = false;
        };
      };
    # the folds over the held records serve nixpkgs' values
    test-the-folds-serve-the-same-values = {
      expr = {
        json =
          (gm.evalModuleTree { } [
            { options.h = gm.mkOption { type = shapes.jsonSettings; }; }
            {
              config.h.a = {
                b = [
                  1
                  null
                  "x"
                ];
              };
            }
            { config.h.c = true; }
          ]).config.h;
        nested =
          (gm.evalModuleTree { } [
            { options.h = gm.mkOption { type = shapes.npListOfListOfStr; }; }
            { config.h = [ [ "x" ] ]; }
            { config.h = [ [ "y" ] ]; }
          ]).config.h;
        oneOf =
          (gm.evalModuleTree { } [
            { options.h = gm.mkOption { type = shapes.npOneOf; }; }
            { config.h = [ "z" ]; }
          ]).config.h;
      };
      expected = {
        json = {
          a.b = [
            1
            null
            "x"
          ];
          c = true;
        };
        # nixpkgs' own order (its evaluation of the same modules)
        nested = [
          [ "y" ]
          [ "x" ]
        ];
        oneOf = [ "z" ];
      };
    };
  };
}
