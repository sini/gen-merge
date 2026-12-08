# A DERIVATION KEEPS ITS BASE'S LAID CHECK ON EVERY REBUILD IT MAKES, AND THE CARRIAGE IS CLOSED UNDER NIXPKGS' JOIN.
#
# `t = deriveType { } "d" (L (gt.nullOr npSub // { verify }))`, L laying a check q by `np.addCheck` (npAdd) or by
# `// { check }` (npOvr), taken raw and through both doors, declared N = 1..5 times in gen's engine and in nixpkgs'
# `lib.evalModules`. Each reading is a string over N: R refused, S served as defined, V served another value.
#
# - `derived` (gen engine, G-2; nixpkgs engine, NP-D): the value q rejects is refused at every N. RED: the lift drops
#   the laid pair and the re-carriage drops it (gen `RSSSS`).
# - `plain` (NP-U, arm (a)): the underived `defineType` and `mkOptionType` rows in nixpkgs' engine. RED: a carried
#   record's own `typeMerge` answers for the uncarried record (`defineType` x npAdd `RRSSS`). The rows read as base
#   elsewhere: every `ok` S, and raw np SSSSS (nixpkgs' own fixup drops the check; ADR-0039 Not covered).
# - `twin`: the all-nixpkgs records, nixpkgs' own answer, the reference every row is read beside.
# - `widen` (W-1 nixpkgs engine, W-3 gen engine): two derivations of one id over laid `listOf (enum [x])` bases. Each
#   value served at its own declaration's parameters is served at every order (W-3: a named refusal moved to nixpkgs'
#   value, R->V at ABA, BAB and ABAB). The CHECK ORACLE is `aa` / `bb`: inside one declaration's own parameters and
#   rejected by its check, refused at every order in both engines. `ab` is outside both declarations' parameters, so
#   no declaration owes it; it is pinned as unchanged from base, not as a check oracle.
# - `meet-join`: a derivation over a met base does not state its base's meet (`__meetJoin`); the base it was lifted
#   from does, the control that the field is there to cut.
# - `widened-door` (gate C-1's population): a `defineType` return over a laid `nullOr` of a keyed nixpkgs submodule,
#   met by a partner whose module set states one more option. `out` (outside A's parameters, admitted by the join) is
#   served where base serves it; `inA` (inside A's parameters, rejected by A's check) is refused at ABA and BAA, where
#   base served it.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  gt = gm.types;
  nl = nixpkgsLib;
  np = nl.types;
  inherit (builtins)
    isAttrs
    tryEval
    deepSeq
    genList
    mapAttrs
    concatStringsSep
    length
    ;
  rd =
    v: x:
    let
      o = tryEval (deepSeq x x);
    in
    if o.success then (if o.value == v then "S" else "V") else "R";
  served =
    x:
    let
      o = tryEval (deepSeq x x);
    in
    if o.success then "S" else "R";
  npE =
    ts: v:
    (nl.evalModules {
      modules = map (t: { options.x = nl.mkOption { type = t; }; }) ts ++ [ { x = v; } ];
    }).config.x;
  genE =
    ts: v:
    (gm.evalModuleTree { } (map (t: { options.x = gm.mkOption { type = t; }; }) ts ++ [ { x = v; } ]))
    .config.x;
  ns =
    f:
    concatStringsSep "" (
      map f [
        1
        2
        3
        4
        5
      ]
    );
  both =
    ts: v: f:
    "${f (npE ts v)}/${f (genE ts v)}";

  # the laid rows
  npSub = np.submodule {
    key = "derive-type-laid-check-carriage-np";
    options.a = nl.mkOption {
      type = np.int;
      default = 0;
    };
  };
  gSub = gt.submodule {
    key = "derive-type-laid-check-carriage-g";
    options.a = gm.mkOption {
      type = gt.int;
      default = 0;
    };
  };
  notThree = v: !(isAttrs v) || (v.a or null) != 3;
  verified =
    S:
    gt.nullOr S
    // {
      verify = v: if isAttrs v && (v.a or null) == 4 then "a = 4 rejected by verify" else null;
    };
  rows = {
    npAdd = np.addCheck (verified npSub) notThree;
    npOvr =
      let
        V = verified npSub;
      in
      V // { check = v: V.check v && notThree v; };
    genAdd = np.addCheck (verified gSub) notThree;
    npNone = verified npSub;
  };
  doors = {
    raw = c: c;
    defineType = gt.defineType;
    mkOptionType = gm.mkOptionType;
  };
  vals = {
    qbad = {
      a = 3;
    };
    ok = {
      a = 1;
    };
  };
  over = t: v: {
    np = ns (n: rd v (npE (genList (_: t) n) v));
    gen = ns (n: rd v (genE (genList (_: t) n) v));
  };
  d = gt.deriveType { } "d";
  twins = {
    twinAdd = np.addCheck (np.nullOr npSub) notThree;
    twinOvr =
      let
        V = np.nullOr npSub;
      in
      V // { check = v: V.check v && notThree v; };
  };

  # the widening pair
  q = v: length v < 2;
  base = x: np.addCheck (gt.listOf (np.enum [ x ])) q;
  dA = gt.deriveType { } "w" (base "a");
  dB = gt.deriveType { } "w" (base "b");
  tw = x: np.addCheck (np.listOf (np.enum [ x ])) q;
  ordersOf = A: B: {
    A = [ A ];
    AA = [
      A
      A
    ];
    AB = [
      A
      B
    ];
    BA = [
      B
      A
    ];
    ABA = [
      A
      B
      A
    ];
    BAB = [
      B
      A
      B
    ];
    ABAB = [
      A
      B
      A
      B
    ];
  };
  wvals = {
    a = [ "a" ];
    b = [ "b" ];
    aa = [
      "a"
      "a"
    ];
    bb = [
      "b"
      "b"
    ];
    ab = [
      "a"
      "b"
    ];
  };

  # the widened door return
  qa = v: isAttrs v && v ? a && v.a != 3;
  subA = np.submodule {
    key = "derive-type-laid-check-carriage-a";
    options.a = nl.mkOption {
      type = np.int;
      default = 0;
    };
  };
  subB = np.submodule {
    key = "derive-type-laid-check-carriage-b";
    options.b = nl.mkOption {
      type = np.int;
      default = 0;
    };
  };
  wA = gt.defineType (np.addCheck (gt.nullOr subA) qa);
  wB = gt.defineType (gt.nullOr subB);
  qOrders = {
    A = [ wA ];
    AB = [
      wA
      wB
    ];
    BA = [
      wB
      wA
    ];
    AAB = [
      wA
      wA
      wB
    ];
    ABA = [
      wA
      wB
      wA
    ];
    BAA = [
      wB
      wA
      wA
    ];
    ABB = [
      wA
      wB
      wB
    ];
    AABB = [
      wA
      wA
      wB
      wB
    ];
  };
  qvals = {
    out = {
      b = 1;
    };
    inA = {
      a = 3;
    };
    ok = {
      a = 1;
    };
  };
in
{
  flake.tests.derive-type-laid-check-carriage = {
    test-a-derivation-refuses-what-its-laid-check-rejects-at-every-declaration-count-in-both-engines = {
      expr = mapAttrs (_: door: mapAttrs (_: c: mapAttrs (_: v: over (d (door c)) v) vals) rows) doors;
      expected = {
        defineType = {
          genAdd = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
          npAdd = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
          npNone = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "SSSSS";
              np = "SSSSS";
            };
          };
          npOvr = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
        };
        mkOptionType = {
          genAdd = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
          npAdd = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
          npNone = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "SSSSS";
              np = "SSSSS";
            };
          };
          npOvr = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
        };
        raw = {
          genAdd = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
          npAdd = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
          npNone = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "SSSSS";
              np = "SSSSS";
            };
          };
          npOvr = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
        };
      };
    };
    test-an-underived-door-return-refuses-what-its-laid-check-rejects-in-nixpkgs-engine = {
      expr = mapAttrs (_: door: mapAttrs (_: c: mapAttrs (_: v: over (door c) v) vals) rows) doors;
      expected = {
        defineType = {
          genAdd = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
          npAdd = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
          npNone = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "SSSSS";
              np = "SSSSS";
            };
          };
          npOvr = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
        };
        mkOptionType = {
          genAdd = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
          npAdd = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
          npNone = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "SSSSS";
              np = "SSSSS";
            };
          };
          npOvr = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "RRRRR";
            };
          };
        };
        raw = {
          genAdd = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "SSSSS";
            };
          };
          npAdd = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "SSSSS";
            };
          };
          npNone = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "SSSSS";
              np = "SSSSS";
            };
          };
          npOvr = {
            ok = {
              gen = "SSSSS";
              np = "SSSSS";
            };
            qbad = {
              gen = "RRRRR";
              np = "SSSSS";
            };
          };
        };
      };
    };
    test-control-the-all-nixpkgs-twins = {
      expr = mapAttrs (_: t: mapAttrs (_: v: ns (n: rd v (npE (genList (_: t) n) v))) vals) twins;
      expected = {
        twinAdd = {
          ok = "SSSSS";
          qbad = "SSSSS";
        };
        twinOvr = {
          ok = "SSSSS";
          qbad = "SSSSS";
        };
      };
    };
    test-two-derivations-over-widening-laid-bases-serve-each-declarations-value-and-refuse-each-owed-check = {
      expr = mapAttrs (_: ts: mapAttrs (_: v: both ts v (rd v)) wvals) (ordersOf dA dB);
      expected = {
        A = {
          a = "S/S";
          aa = "R/R";
          ab = "R/R";
          b = "R/R";
          bb = "R/R";
        };
        AA = {
          a = "S/S";
          aa = "R/R";
          ab = "R/R";
          b = "R/R";
          bb = "R/R";
        };
        AB = {
          a = "S/S";
          aa = "R/R";
          ab = "R/R";
          b = "S/S";
          bb = "R/R";
        };
        ABA = {
          a = "S/S";
          aa = "R/R";
          ab = "R/R";
          b = "S/S";
          bb = "R/R";
        };
        ABAB = {
          a = "S/S";
          aa = "R/R";
          ab = "R/R";
          b = "S/S";
          bb = "R/R";
        };
        BA = {
          a = "S/S";
          aa = "R/R";
          ab = "R/R";
          b = "S/S";
          bb = "R/R";
        };
        BAB = {
          a = "S/S";
          aa = "R/R";
          ab = "R/R";
          b = "S/S";
          bb = "R/R";
        };
      };
    };
    test-control-the-widening-pair-all-nixpkgs = {
      expr = mapAttrs (_: ts: mapAttrs (_: v: rd v (npE ts v)) wvals) (ordersOf (tw "a") (tw "b"));
      expected = {
        A = {
          a = "S";
          aa = "R";
          ab = "R";
          b = "R";
          bb = "R";
        };
        AA = {
          a = "S";
          aa = "S";
          ab = "R";
          b = "R";
          bb = "R";
        };
        AB = {
          a = "S";
          aa = "S";
          ab = "S";
          b = "S";
          bb = "S";
        };
        ABA = {
          a = "S";
          aa = "S";
          ab = "S";
          b = "S";
          bb = "S";
        };
        ABAB = {
          a = "S";
          aa = "S";
          ab = "S";
          b = "S";
          bb = "S";
        };
        BA = {
          a = "S";
          aa = "S";
          ab = "S";
          b = "S";
          bb = "S";
        };
        BAB = {
          a = "S";
          aa = "S";
          ab = "S";
          b = "S";
          bb = "S";
        };
      };
    };
    test-a-derivation-over-a-met-base-does-not-state-the-bases-meet =
      let
        m = (dA.typeMergeRel dB).merged;
      in
      {
        expr = {
          derivation = m ? __meetJoin;
          liftedFrom = m.__derivation.base ? __meetJoin;
        };
        expected = {
          derivation = false;
          liftedFrom = true;
        };
      };
    test-a-door-return-met-by-a-widening-partner-owes-its-check-inside-its-own-parameters = {
      expr = mapAttrs (_: ts: mapAttrs (_: v: both ts v served) qvals) qOrders;
      expected = {
        A = {
          inA = "R/R";
          ok = "S/S";
          out = "R/R";
        };
        AAB = {
          inA = "S/R";
          ok = "S/S";
          out = "S/R";
        };
        AABB = {
          inA = "S/R";
          ok = "S/S";
          out = "S/R";
        };
        AB = {
          inA = "S/R";
          ok = "S/S";
          out = "S/R";
        };
        ABA = {
          inA = "R/R";
          ok = "S/S";
          out = "S/R";
        };
        ABB = {
          inA = "S/R";
          ok = "S/S";
          out = "S/R";
        };
        BA = {
          inA = "R/R";
          ok = "S/S";
          out = "R/R";
        };
        BAA = {
          inA = "R/R";
          ok = "S/S";
          out = "S/R";
        };
      };
    };
  };
}
