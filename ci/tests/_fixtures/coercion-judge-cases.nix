# The cases of `../coercion-judge.nix` (values) and `../../tests-error/coercion-judge.nix` (refusals, aborts and the
# twins of the aborts): a `//` copy stating `verify` below a nixpkgs `coercedTo`, on the replacement bar's bridge
# (`modules-sh-lib.nix`) unless the case says otherwise. Each case is the option's value, unforced.
{ genMerge, modulesShLib }:
let
  L = modulesShLib;
  t = L.types;
  gm = genMerge;
  # `defs`, one module each, at one option of `type`
  evalDefs =
    type: defs:
    (L.evalModules {
      modules = [ { options.o = L.mkOption { inherit type; }; } ] ++ map (d: { config.o = d; }) defs;
    }).config.o;
  one = type: def: evalDefs type [ def ];
  # the same option inside a nixpkgs submodule at gen's own door: the judge's other entry
  hosted =
    type: defs:
    (gm.evalModuleTree { } (
      [
        {
          options.w = gm.mkOption {
            type = t.submodule { options.y = L.mkOption { inherit type; }; };
          };
        }
      ]
      ++ map (d: { config.w.y = d; }) defs
    )).config.w.y;
  # a coercion that converts nothing: its source admits none of the definitions here
  under = t.coercedTo t.path (_: { });
  isJoin =
    v:
    builtins.elem v [
      "ab\ncd"
      "cd\nab"
    ];
  rejecting =
    bad: base:
    base
    // {
      verify = v: if bad v then "rejected by the copy" else null;
    };
  no7 = rejecting (v: v == 7);
  noStr7 = rejecting (v: v == "7");
  # each definition is short; the join of two is not, so the type's own `check` does not admit it
  short = t.addCheck t.lines (v: builtins.stringLength v < 4);
  shortCopy = rejecting isJoin short;
  strict = t.str // {
    verify = v: if builtins.stringLength v > 3 then "too long" else null;
  };
  # an authored merge over `base`, which the merged value is handed through: `merge.v2` where `base` states one (nixpkgs'
  # own answer for a type varies by release), and a `merge` alone where it does not
  mapped =
    f: base:
    base
    // {
      merge =
        if base.merge ? v2 then
          {
            __functor =
              self: loc: defs:
              (self.v2 { inherit loc defs; }).value;
            v2 =
              args:
              let
                r = base.merge.v2 args;
              in
              r // { value = f r.value; };
          }
        else
          loc: defs: f (base.merge loc defs);
    };
  returning = v: mapped (_: v);
  finalSide = t.either t.str (t.coercedTo t.int toString (noStr7 t.str));
  coercionSide = t.either t.str (t.coercedTo (no7 t.int) toString t.str);
  # past a false check: the union's right member made "7", which its left member rejects
  unionPastCheck = t.addCheck (t.either (noStr7 t.str) (
    t.coercedTo t.int toString t.str
  )) builtins.isInt;
  # one definition, 7, converted to "7", which the type's own `check` (an int) does not admit
  converted =
    bad: t.addCheck (t.coercedTo t.int toString (rejecting (v: v == bad) t.str)) builtins.isInt;
  shortList = t.addCheck (t.listOf (no7 t.int)) (v: builtins.length v < 2);
  poisoned = second: [
    {
      a = "ab";
      b = throw "the sibling is read";
    }
    { a = second; }
  ];
  keyed = second: [
    {
      a = "ab";
      b = "x";
    }
    { a = second; }
  ];
  # `verify` aborts on the join alone
  aborting = short // {
    verify = v: if isJoin v then abort "the author's check aborts" else null;
  };
  authored5 = returning 5 (t.nullOr strict);
  int9 = v: v < 10;
in
{
  # ── one child makes the value: refused where that child's `verify` rejects it, served where it admits it
  nullOrBad = evalDefs (under (t.nullOr shortCopy)) [
    "ab"
    "cd"
  ];
  nullOrGood = evalDefs (under (t.nullOr shortCopy)) [
    "ab"
    "ef"
  ];
  attrsNullOrBad = evalDefs (under (t.attrsOf (t.nullOr shortCopy))) [
    { q = "ab"; }
    { q = "cd"; }
  ];
  attrsNullOrGood = evalDefs (under (t.attrsOf (t.nullOr shortCopy))) [
    { q = "ab"; }
    { q = "ef"; }
  ];
  coercedToEach =
    evalDefs (t.coercedTo t.int (n: if n == 1 then "ab" else "cd") (t.nullOr shortCopy))
      [
        1
        2
      ];
  coercedToEachGood =
    evalDefs (t.coercedTo t.int (n: if n == 1 then "ab" else "ef") (t.nullOr shortCopy))
      [
        1
        2
      ];
  splitBad = one (under (t.nullOr shortCopy)) (
    L.mkMerge [
      "ab"
      "cd"
    ]
  );
  splitGood = one (under (t.nullOr shortCopy)) (
    L.mkMerge [
      "ab"
      "ef"
    ]
  );
  submoduleBad =
    (one (t.submodule { options.p = L.mkOption { type = under (t.nullOr (converted "7")); }; }) {
      p = 7;
    }).p;
  submoduleGood =
    (one (t.submodule { options.p = L.mkOption { type = under (t.nullOr (converted "z")); }; }) {
      p = 7;
    }).p;
  coercedBad = evalDefs (under (t.attrsOf (t.coercedTo t.int toString shortCopy))) [
    { q = "ab"; }
    { q = "cd"; }
  ];
  coercedGood = evalDefs (under (t.attrsOf (t.coercedTo t.int toString shortCopy))) [
    { q = "ab"; }
    { q = "ef"; }
  ];
  listBad = evalDefs (under (t.nullOr shortList)) [
    [ 7 ]
    [ 2 ]
  ];
  listGood = evalDefs (under (t.nullOr shortList)) [
    [ 1 ]
    [ 2 ]
  ];
  hostedNullOrBad = hosted (under (t.nullOr shortCopy)) [
    "ab"
    "cd"
  ];
  hostedNullOrGood = hosted (under (t.nullOr shortCopy)) [
    "ab"
    "ef"
  ];
  hostedCoercedBad = hosted (under (t.attrsOf (t.coercedTo t.int toString shortCopy))) [
    { q = "ab"; }
    { q = "cd"; }
  ];
  hostedCoercedGood = hosted (under (t.attrsOf (t.coercedTo t.int toString shortCopy))) [
    { q = "ab"; }
    { q = "ef"; }
  ];
  # the `verify` is asked of an accepted join: it throws what it is handed
  verifyRuns =
    evalDefs
      (under (
        t.nullOr (
          short
          // {
            verify = v: throw "verify read ${toString (isJoin v)}";
          }
        )
      ))
      [
        "ab"
        "cd"
      ];

  # ── a value past a false check: no union asked, no definition read, null left alone
  unionBelow = one (under (t.nullOr unionPastCheck)) 7;
  unionBelowList = one (under (
    t.nullOr (
      t.addCheck (t.listOf (t.either (noStr7 t.str) (t.coercedTo t.int toString t.str))) (
        builtins.all builtins.isInt
      )
    )
  )) [ 7 ];
  unionBelowCoerced = one (under (under unionPastCheck)) 7;
  unionBelowHosted = hosted (under (t.nullOr unionPastCheck)) [ 7 ];
  # the union's left member admits the join and did not make it
  unionAbove =
    evalDefs
      (under (
        t.either (t.addCheck (t.attrsOf (t.nullOr shortCopy)) (v: v ? a && v ? b)) (t.attrsOf t.lines)
      ))
      [
        { a = "ab"; }
        { a = "cd"; }
        { b = "x"; }
      ];
  # 7 is the outer coercion's definition, converted to 8 before the inner one reads it
  rawDefinition = one (t.coercedTo t.int (_: 8) (
    t.nullOr (t.addCheck (t.coercedTo (no7 t.int) toString t.str) builtins.isInt)
  )) 7;
  nullElement = one (under (t.attrsOf (t.nullOr strict))) { q = null; };
  nullAlone = one (under (t.nullOr strict)) null;
  nullFromChild = one (under (
    t.nullOr (
      t.coercedTo t.str (_: null) (
        t.nullOr t.str
        // {
          verify = v: if v == null then "null rejected by the copy" else null;
        }
      )
    )
  )) "a";

  # ── a good value a rule by member, by definition or by rebuild would refuse or lose
  convertedAbove = one (t.coercedTo t.int toString coercionSide) 7;
  convertedAboveTo8 = one (t.coercedTo t.int (_: 8) coercionSide) 7;
  authoredCoercionSide = one (under (returning "7" coercionSide)) 7;
  authoredFinalSide = one (under (returning "7" finalSide)) 7;
  noMemberAdmits =
    evalDefs (under (t.either (rejecting isJoin (t.addCheck t.lines (v: v == "zz"))) short))
      [
        "ab"
        "cd"
      ];
  authoredSwap =
    evalDefs
      (under (
        mapped (v: {
          a = v.b;
          b = v.a;
        }) (t.attrsOf (t.nullOr (rejecting (v: v == "zz") short)))
      ))
      [
        {
          a = "ab";
          b = "x";
        }
        { a = "cd"; }
      ];
  # `str` widened by its author to admit ints: 5 is in its domain, whatever its name says
  widened =
    evalDefs
      (under (
        t.nullOr (
          t.addCheck (
            t.str
            // {
              check = v: builtins.isString v || builtins.isInt v;
              merge = _: builtins.foldl' (n: d: n + builtins.stringLength d.value) 0;
            }
          ) builtins.isString
          // {
            verify = v: if v == 99 then "rejected by the copy" else null;
          }
        )
      ))
      [
        "ab"
        "cde"
      ];
  namesake =
    evalDefs
      (under (
        t.nullOr (
          t.addCheck (L.mkOptionType {
            name = "str";
            check = builtins.isInt;
            merge = _: builtins.foldl' (n: d: n + d.value) 0;
          }) int9
          // {
            verify = _: null;
          }
        )
      ))
      [
        7
        5
      ];

  # ── laziness
  keysPoisoned = builtins.attrNames (
    evalDefs (under (t.lazyAttrsOf (t.nullOr shortCopy))) (poisoned "cd")
  );
  goodBesidePoison = (evalDefs (under (t.lazyAttrsOf (t.nullOr shortCopy))) (poisoned "ef")).a;
  badBesidePoison = (evalDefs (under (t.lazyAttrsOf (t.nullOr shortCopy))) (poisoned "cd")).a;

  # ── OPEN DEFECTS: a union, or an author's merge, made the value, and nothing its result states says from which child
  openFinalSide = one (under finalSide) 7;
  openCoercionSide = one (under coercionSide) 7;
  openList = evalDefs (under (t.either shortList (t.listOf t.int))) [
    [ 7 ]
    [ 2 ]
  ];
  openConverted = one (t.coercedTo t.int (_: 7) coercionSide) 8;
  openMemberCopy = evalDefs (under (t.either shortCopy (t.attrsOf t.str))) [
    "ab"
    "cd"
  ];
  openMemberNullOr = evalDefs (under (t.either (t.nullOr shortCopy) (t.attrsOf t.str))) [
    "ab"
    "cd"
  ];
  openMasked =
    (one
      (under (
        mapped (v: {
          a = if v.a == "x" then "y" else v.a;
          inherit (v) b;
        }) (t.attrsOf (rejecting (v: v == "x") t.str))
      ))
      {
        a = "x";
        b = "y";
      }
    ).a;

  # ── CONTROL 1: the author's `verify` aborts, on the join alone
  abortBad = evalDefs (under (t.nullOr aborting)) [
    "ab"
    "cd"
  ];
  abortBare = evalDefs (t.nullOr aborting) [
    "ab"
    "cd"
  ];
  abortGood = evalDefs (under (t.nullOr aborting)) [
    "ab"
    "ef"
  ];
  abortUnselected = evalDefs (under (t.either (t.addCheck aborting (_: false)) (t.nullOr short))) [
    "ab"
    "cd"
  ];
  abortNull = one (under (t.nullOr aborting)) null;
  abortKeys = builtins.attrNames (evalDefs (under (t.lazyAttrsOf (t.nullOr aborting))) (keyed "cd"));
  abortUnread = (evalDefs (under (t.lazyAttrsOf (t.nullOr aborting))) (keyed "cd")).b;
  abortPoison = (evalDefs (under (t.lazyAttrsOf (t.nullOr aborting))) (poisoned "cd")).a;
  abortPoisonGood = (evalDefs (under (t.lazyAttrsOf (t.nullOr aborting))) (poisoned "ef")).a;
  abortPoisonRead = (evalDefs (under (t.lazyAttrsOf (t.nullOr aborting))) (poisoned "ef")).b;

  # ── CONTROL 2: the author's merge returns 5, and the author's `verify` takes a string's length
  partialBad = one (under authored5) "ab";
  partialBare = one authored5 "ab";
  partialGood = one (under (returning "ok" (t.nullOr strict))) "ab";
  partialTotal = one (under (returning 5 (t.nullOr (t.str // { verify = _: null; })))) "ab";
  partialUnselected = one (under (
    t.either (t.addCheck strict (_: false)) (returning 5 (t.nullOr t.str))
  )) "ab";
  partialNull = one (under (returning null (t.nullOr strict))) "ab";
  partialUnread =
    (one (under (t.lazyAttrsOf authored5)) {
      a = "ab";
      b = "x";
    })
      ? b;
  partialReadOther =
    (one (under (mapped (v: v // { b = "ok"; }) (t.lazyAttrsOf authored5))) {
      a = "ab";
      b = "x";
    }).b;
  partialPoison =
    (one (under (t.lazyAttrsOf authored5)) {
      a = "ab";
      b = throw "the sibling is read";
    }).a;
  partialPoisonGood =
    (one (under (t.lazyAttrsOf (returning "ok" (t.nullOr strict)))) {
      a = "ab";
      b = throw "the sibling is read";
    }).a;
  partialPoisonRead =
    (one (under (t.lazyAttrsOf (t.nullOr strict))) {
      a = "ab";
      b = throw "the sibling is read";
    }).b;
}
