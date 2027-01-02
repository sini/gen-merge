# A STEP-FREE CONTAINER'S ELEMENT FOLDS THE DEFINITIONS AS THE OPTION'S PASSES RESOLVED THEM: one property pass per
# position. `nullOr` and `either` add no step, so their element's position is the option's own, which the option-level
# fold has already discharged, filtered and sorted. nixpkgs hands the element those definitions
# (`nullOr`'s merge is `elemType.merge loc defs`); gen's element fold ran the passes a second time, so the content
# left inside a winning override was discharged again:
#
#   - `nullOr deferredModule` / `either deferredModule str` holding `mkForce (mkIf false m)` were REFUSED ("no
#     definitions after priority resolution"), where nixpkgs serves the inert module `mkIf false m`, whose inner
#     evaluation reads the default; the forced definition still drops a live sibling.
#   - `nullOr (nullOr deferredModule)` served `null` for it, silently: the inner `nullOr`'s second pass emptied the set.
#   - a leaf's leftover property (`nullOr str` holding `mkForce (mkIf true "x")`, a doubled override) was SERVED
#     (or dropped a value), where nixpkgs reaches the leaf with the property as a value and refuses it by type.
#
# Every cell reads gen's value beside nixpkgs' `lib.evalModules` over the same spelling in the same run, against one
# literal expected value, so an abort on both sides is never read as parity. A module value is read through an inner
# nixpkgs evaluation of `o` (default `[ "cd" ]`); `ABSENT` is a null class value, `REFUSED` a failed `tryEval`. Which
# refusal each refusing row is lives on the error plane (`../tests-error/step-free-one-pass.nix`).
#
# Scope: elements that do not nest. `nullOr` over a NESTING element (`submodule`) folds through the threaded twin,
# which keeps its own passes; that arm is not this file's (`nullOr (nullOr (submodule …))` is a separate defect).
{
  genMerge,
  lib,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  np = nixpkgsLib;
  try =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  # A module value read by an inner evaluation, as a class key is imported.
  inner =
    v:
    if v == null then
      "ABSENT"
    else
      (np.evalModules {
        modules = [
          {
            options.o = np.mkOption {
              type = np.types.listOf np.types.str;
              default = [ "cd" ];
            };
          }
          v
        ];
      }).config.o;
  m = v: { o = [ v ]; };
  # One option of `type` (default null unless `noDefault`), one definition module per entry of `defs`.
  options = L: type: extra: [
    {
      options.x = L.mkOption ({ inherit type; } // extra);
    }
  ];
  genAt =
    type: defs: extra:
    (gm.evalModuleTree { } (options gm type extra ++ map (d: { x = d; }) defs)).config.x;
  npAt =
    type: defs: extra:
    (np.evalModules { modules = options np type extra ++ map (d: { x = d; }) defs; }).config.x;
  # gen's and nixpkgs' answers for one spelling. `t` and `ds` take the library (constructors and types).
  both = read: t: ds: extra: {
    gen = try (read (genAt (t gm.types) (ds gm) extra));
    nixpkgs = try (read (npAt (t np.types) (ds np) extra));
  };
  modRow = t: ds: both inner t ds { default = null; };
  valRow = t: ds: both (v: v) t ds { default = null; };
  bothAre = v: {
    gen = v;
    nixpkgs = v;
  };
  rows = f: cases: builtins.mapAttrs (_: f) cases;
  allAre = v: cases: builtins.mapAttrs (_: _: bothAre v) cases;

  # The module definitions: an override (or order marker) around `mkIf false m`, which nixpkgs serves as the inert
  # module, and the controls, whose answers the construction leaves where they were.
  inertCases = {
    forceIfFalse = L: [ (L.mkForce (L.mkIf false (m "l"))) ];
    forceIfFalseBesideLive = L: [
      (L.mkForce (L.mkIf false (m "l")))
      (m "p")
    ];
    defaultIfFalse = L: [ (L.mkDefault (L.mkIf false (m "l"))) ];
    beforeIfFalse = L: [ (L.mkBefore (L.mkIf false (m "l"))) ];
  };
  nullOrDM = T: T.nullOr T.deferredModule;
  eitherDM = T: T.either T.deferredModule T.str;
  nullOrNullOrDM = T: T.nullOr (T.nullOr T.deferredModule);

  # The serve-beyond population: a leaf's leftover property after the override strip, which nixpkgs refuses by type.
  leafShapes = {
    nullOrStr = {
      t = T: T.nullOr T.str;
      v = "x";
    };
    nullOrAttrsInt = {
      t = T: T.nullOr (T.attrsOf T.int);
      v = {
        a = 1;
      };
    };
    nullOrListStr = {
      t = T: T.nullOr (T.listOf T.str);
      v = [ "x" ];
    };
    nullOrNullOrStr = {
      t = T: T.nullOr (T.nullOr T.str);
      v = "x";
    };
    eitherStrInt = {
      t = T: T.either T.str T.int;
      v = "x";
    };
  };
  leftovers = v: {
    forceIfTrue = L: [ (L.mkForce (L.mkIf true v)) ];
    forceIfFalse = L: [ (L.mkForce (L.mkIf false v)) ];
    defaultIfTrue = L: [ (L.mkDefault (L.mkIf true v)) ];
    beforeIfTrue = L: [ (L.mkBefore (L.mkIf true v)) ];
    forceMergeIfTrue = L: [ (L.mkForce (L.mkMerge [ (L.mkIf true v) ])) ];
  };
  leafGrid = builtins.mapAttrs (_: s: rows (valRow s.t) (leftovers s.v)) leafShapes;

  # A doubled override and an override around a merge (G18): the outer one is stripped, the inner one reaches
  # the element as a value.
  listStr = T: T.nullOr (T.listOf T.str);
  doubled = {
    forceAroundMerge = L: [
      (L.mkForce (
        L.mkMerge [
          [ "a" ]
          [ "b" ]
        ]
      ))
    ];
    forceAroundDefault = L: [ (L.mkForce (L.mkDefault [ "a" ])) ];
    forceAroundForceBesideForce = L: [
      (L.mkForce (L.mkForce [ "a" ]))
      (L.mkForce [ "b" ])
    ];
    forceAroundDefaultBesideForce = L: [
      (L.mkForce (L.mkDefault [ "a" ]))
      (L.mkForce [ "b" ])
    ];
  };
in
{
  flake.tests.step-free-one-pass = {
    # C1, C2, C3 and `mkBefore`: the inert module is served, non-null, and drops the live sibling.
    test-nullOr-module-serves-the-inert-module = {
      expr = rows (modRow nullOrDM) inertCases;
      expected = allAre [ "cd" ] inertCases;
    };
    # C4: `either`'s chosen member folds the resolved definitions too.
    test-either-module-serves-the-inert-module = {
      expr = rows (modRow eitherDM) inertCases;
      expected = allAre [ "cd" ] inertCases;
    };
    # C5: the silent nested cell; gen served `null` for every row.
    test-nested-nullOr-module-serves-the-inert-module-not-null = {
      expr = rows (modRow nullOrNullOrDM) inertCases;
      expected = allAre [ "cd" ] inertCases;
    };
    # C6: the controls, unchanged. A condition alone is discharged at the option (null, or the live sibling); a
    # priority over a live module serves it; a merge marker left inside an override is refused on both engines.
    test-controls-keep-their-answers =
      let
        controls = {
          ifFalse = L: [ (L.mkIf false (m "l")) ];
          ifFalseBesideLive = L: [
            (L.mkIf false (m "l"))
            (m "p")
          ];
          force = L: [ (L.mkForce (m "f")) ];
          forceIfTrue = L: [ (L.mkForce (L.mkIf true (m "t"))) ];
          defaultIfTrueBesideLive = L: [
            (L.mkDefault (L.mkIf true (m "d")))
            (m "p")
          ];
          forceMergeIfFalse = L: [ (L.mkForce (L.mkMerge [ (L.mkIf false (m "l")) ])) ];
          none = _: [ ];
        };
        expect = {
          ifFalse = "ABSENT";
          ifFalseBesideLive = [ "p" ];
          force = [ "f" ];
          forceIfTrue = [ "t" ];
          defaultIfTrueBesideLive = [ "p" ];
          forceMergeIfFalse = "REFUSED";
          none = "ABSENT";
        };
      in
      {
        expr = {
          nullOr = rows (modRow nullOrDM) controls;
          either = rows (modRow eitherDM) (removeAttrs controls [ "none" ]);
          nested = rows (modRow nullOrNullOrDM) controls;
        };
        expected = {
          nullOr = builtins.mapAttrs (_: bothAre) expect;
          # `either deferredModule str` has no empty value, so a condition alone is refused on both engines
          either = builtins.mapAttrs (_: bothAre) (removeAttrs expect [ "none" ] // { ifFalse = "REFUSED"; });
          nested = builtins.mapAttrs (_: bothAre) expect;
        };
      };
    # The class value's own shape: the property reaches the element as content, as in nixpkgs, and is discharged by
    # the evaluation that imports it, not by the fold.
    test-the-class-value-keeps-the-leftover-property-as-content = {
      expr = both (v: builtins.attrNames (builtins.head (builtins.head v.imports).imports)) nullOrDM (L: [
        (L.mkForce (L.mkIf true (m "t")))
      ]) { default = null; };
      expected = bothAre [
        "_type"
        "condition"
        "content"
      ];
    };
    # Both doors and repeated declarations (the declaration's hazards): the same answers through `mkOptionType` and
    # `defineType`, and with the option declared two to four times.
    test-doors-and-redeclaration-serve-the-inert-module =
      let
        T = gm.types;
        declared =
          ts: defs:
          try (
            inner
              (gm.evalModuleTree { } (
                builtins.genList (i: {
                  options.x = gm.mkOption (
                    { type = builtins.elemAt ts i; } // (if i == 0 then { default = null; } else { })
                  );
                }) (builtins.length ts)
                ++ map (d: { x = d; }) defs
              )).config.x
          );
        variants = {
          doorMkOptionType = [ (gm.mkOptionType (T.nullOr T.deferredModule)) ];
          doorDefineType = [ (T.defineType (T.nullOr T.deferredModule)) ];
          declaredTwice = builtins.genList (_: T.nullOr T.deferredModule) 2;
          declaredFourTimes = builtins.genList (_: T.nullOr T.deferredModule) 4;
          eitherDoorDefineType = [ (T.defineType (T.either T.deferredModule T.str)) ];
        };
        defs = {
          forceIfFalse = [ (gm.mkForce (gm.mkIf false (m "l"))) ];
          forceIfFalseBesideLive = [
            (gm.mkForce (gm.mkIf false (m "l")))
            (m "p")
          ];
        };
      in
      {
        expr = builtins.mapAttrs (_: ts: builtins.mapAttrs (_: declared ts) defs) variants;
        expected = builtins.mapAttrs (_: _: builtins.mapAttrs (_: _: [ "cd" ]) defs) variants;
      };
    # The serve-beyond population moves to nixpkgs' refusal: a leaf meets the leftover property as a value.
    test-a-leaf-refuses-the-leftover-property = {
      expr = leafGrid;
      expected = builtins.mapAttrs (_: s: allAre "REFUSED" (leftovers s.v)) leafShapes;
    };
    test-a-leaf-under-attrsOf-refuses-the-leftover-property = {
      expr = both (v: v) (T: T.attrsOf (T.nullOr T.str)) (L: [ { k = L.mkForce (L.mkIf true "x"); } ]) {
        default = { };
      };
      expected = bothAre "REFUSED";
    };
    # A doubled override, and an override around a merge: the inner wrapper is the element's value, refused by type,
    # where gen served `[ "a" "b" ]`, `[ "a" ]` or `[ "b" ]`.
    test-a-doubled-override-is-refused-not-resolved-again = {
      expr = {
        nullOr = rows (valRow listStr) doubled;
        either = rows (valRow (T: T.either T.str (T.listOf T.str))) doubled;
      };
      expected = {
        nullOr = allAre "REFUSED" doubled;
        either = allAre "REFUSED" doubled;
      };
    };
    # What one pass leaves alone: order markers sort once at the option and reach the element in order, and two
    # live forced definitions both survive.
    test-order-and-ties-are-unchanged = {
      expr = {
        order = valRow listStr (L: [
          (L.mkAfter [ "z" ])
          [ "y" ]
          (L.mkBefore [ "x" ])
        ]);
        orderUnderAttrs = valRow (T: T.nullOr (T.attrsOf (T.listOf T.str))) (L: [
          (L.mkBefore { k = [ "x" ]; })
          { k = [ "y" ]; }
        ]);
        forcedTie = valRow listStr (L: [
          (L.mkForce [ "a" ])
          (L.mkForce [ "b" ])
        ]);
        forcedMergeBranches = valRow listStr (L: [
          (L.mkMerge [
            (L.mkForce [ "a" ])
            [ "b" ]
          ])
        ]);
      };
      expected = {
        order = bothAre [
          "x"
          "y"
          "z"
        ];
        orderUnderAttrs = bothAre {
          k = [
            "x"
            "y"
          ];
        };
        forcedTie = bothAre [
          "b"
          "a"
        ];
        forcedMergeBranches = bothAre [ "a" ];
      };
    };
    # Each site folds through the resolved fold: the `nullOr` and `either` element calls, read from the source with
    # comments stripped. Reverting either site to `homedFold`/`mergeDefs` (the second property pass) drops its line;
    # the value cells above go red with it (`nullOr`: the module, nested and doubled-override rows; `either`: its own).
    test-step-free-sites-call-the-resolved-fold = {
      expr = builtins.filter (l: lib.hasInfix "Resolved" l) (
        map (l: lib.trim (builtins.head (lib.splitString "#" l))) (
          lib.splitString "\n" (builtins.readFile ../../lib/types.nix)
        )
      );
      expected = [
        "mergeDefsResolved"
        "homedFoldResolved = loc: type: mergeDefsResolved loc (interface.homedAt \"evalModuleTree\" loc type);"
        "foldNull split homedFoldResolved"
        "mergeDefsResolved loc element defs"
        "foldNull split mergeDefsResolved loc defs"
        "interface.checkedFold element (loc: homedFoldResolved loc element) loc defs"
        "homedFoldResolved loc element defs"
        "interface.checkedFold element (loc: mergeDefsResolved loc element) loc defs"
        "mergeDefsResolved loc element defs"
        "homedFoldResolved"
        "mergeDefsResolved;"
      ];
    };
  };
}
