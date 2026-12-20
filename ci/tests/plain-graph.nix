# A recognised record whose `canNest` `true` is only the walk's exhaustion over a CLOSED GRAPH OF PLAIN MEMBERS
# (`lib/interface.nix`, `plain` in `homedAt`) is returned as it is, holding `true`, as a finite plain container is: nixpkgs'
# `serializableValueWith` (`types.json`, `types.toml`, `pkgs.formats.yaml`) and every self-referential type built the
# same way. Its members are stock containers re-homing recognises, whose payload agrees, over plain leaves, identified
# by their `check` and `merge` closures and their stated members'. Any other record is re-homed as before.
#
# What the cells hold:
#   - which records are returned as they are: closed plain graphs, cyclic or finite past the fuel, within the bound;
#     re-homed as before: a nesting member, an owed copy, a disagreeing member, a stated bool or a forged member below;
#   - the held answer is the walk's, and the walk over the declared record answers the same;
#   - refusals are base's: a disagreeing member (OQ2 (b)) keeps the record re-homed and refuses where base refuses, in
#     both member orders;
#   - values are unchanged.
#   - every occurrence is classified, and identity only ends the descent: a member sharing a visited member's key is
#     still judged (a disagreeing sibling, an unrecognised record keyed as a leaf), so a refusal does not depend on
#     member order; where identity misses (no two members share closures), the walk runs to the bound and the record
#     is re-homed with base's values and refusals;
#   - a member whose read throws (a user's `throw` in a payload, a member or a `check`) takes base's path: base's values,
#     and base's refusal, still catchable (its text is pinned in `ci/tests-error/plain-graph.nix`).
# Red: with the agreement test dropped, the disagreeing records are returned as they are and `refusals-are-base-s` reds
# (served where base refuses); with a member identified by its own closures alone, the forged row is returned as it is
# and `which-records-are-returned` reds.
{
  genMerge,
  interface,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  np = nixpkgsLib.types;
  nl = nixpkgsLib;

  # a gen nesting type: a stock container over it is re-homed for it (a stock submodule is not one, and is guarded)
  sub = t.submodule { options.x = gm.mkOption { type = t.int; }; };
  # nixpkgs' `serializableValueWith` shape (`types.json`, `types.toml`, `pkgs.formats.yaml`): self-referential
  valueWith =
    nullable:
    let
      base = np.oneOf [
        np.bool
        np.int
        np.str
        (np.attrsOf v)
        (np.listOf v)
      ];
      v = (if nullable then np.nullOr base else base) // {
        description = "JSON value";
      };
    in
    v;
  json = valueWith true;
  toml = valueWith false;
  # a cycle with a nesting member
  cycSub =
    let
      v = np.nullOr (np.either sub (np.attrsOf v));
    in
    v;
  npListN = n: x: if n == 0 then x else npListN (n - 1) (np.listOf x);
  deepV = n: if n == 0 then "x" else [ (deepV (n - 1)) ];
  genListN = n: x: if n == 0 then x else genListN (n - 1) (t.listOf x);
  # a `//` copy whose `verify` the foreign fold cannot read: a container over it is re-homed for it alone
  owed = t.int // {
    verify = v: if v == 2 then "cannest-rehomed: verify rejects 2" else null;
  };

  # a stock `listOf str' whose functor payload offers `int': the re-homing disagreement (OQ2 (b))
  disagree = np.listOf np.str // {
    functor = (np.listOf np.str).functor // {
      payload.elemType = np.int;
    };
  };
  vtD = np.nullOr (np.either disagree (np.attrsOf vtD));
  vtR = np.nullOr (np.either (np.attrsOf vtR) disagree);
  # a `//` copy keeping `listOf str`'s closures over a nesting element, beside the record it copies
  plainList = np.listOf np.str;
  forged = plainList // {
    nestedTypes.elemType = sub;
    functor = plainList.functor // {
      payload.elemType = sub;
    };
  };
  stated = np.either np.str np.int // {
    canNest = true;
  };

  # a sibling sharing a visited member's key (`L`'s closures, another payload), first or last on the walk
  L = np.listOf np.str;
  Ld = L // {
    functor = L.functor // {
      payload.elemType = np.int;
    };
  };
  vA1 = np.nullOr (np.either (np.attrsOf (np.either L vA1)) Ld);
  vA1s = np.nullOr (np.either Ld (np.attrsOf (np.either L vA1s)));
  # a `//` copy keeping `listOf str`'s closures, whose member keeps `str`'s closures and states a `verify`: its key is
  # `listOf str`'s, so only judging the members of every occurrence reaches the `verify`
  strV = np.str // {
    verify = v: if v == "bad" then "plain-graph: verify rejects bad" else null;
  };
  forgedStated = plainList // {
    nestedTypes.elemType = strV;
    functor = plainList.functor // {
      payload.elemType = strV;
    };
  };
  # an unrecognised record keyed as a leaf (`str`'s closures, no members) that declares a gen nesting element
  strF = np.str // {
    nestedTypes.elemType = sub;
  };
  # identity misses: every level a fresh construction, so no two members share closures; plain, with a disagreeing
  # member, and with a nesting member, each within the bound
  fresh = n: np.nullOr (np.either (np.attrsOf (fresh (n + 1))) np.str);
  freshD =
    n: np.nullOr (np.either (if n == 5 then disagree else np.str) (np.attrsOf (freshD (n + 1))));
  freshSub =
    n: np.nullOr (np.either (np.attrsOf (freshSub (n + 1))) (if n == 5 then sub else np.str));
  # a member whose read throws, where `canNest`'s walk never reaches it (`thrLast`) and where it does (`thrFirst`)
  cyc =
    m:
    let
      v = np.nullOr (np.either (np.attrsOf v) m);
    in
    v;
  cycF =
    m:
    let
      v = np.nullOr (np.either m (np.attrsOf v));
    in
    v;
  thrPayload = np.listOf (throw "plain-graph: a user's payload");
  thrMember = np.either np.str (throw "plain-graph: a user's member");
  thrCheck = np.listOf np.str // {
    check = throw "plain-graph: a user's check";
  };
  shape =
    s:
    let
      h = homed s;
    in
    {
      rebuilt = h ? carries;
      held =
        if h ? importedTypeWalkFuel then
          (if h.importedTypeWalkFuel == { } then "true" else "height")
        else
          "none";
    };

  returned = {
    inherit json toml;
    jsonSettings = np.attrsOf json;
    # finite, past the fuel at the root, within the bound
    deep33 = npListN 33 np.str;
    deep40 = npListN 40 np.str;
  };
  rehomed = {
    inherit cycSub vtD vtR;
    attrsOfSubmodule = np.attrsOf sub;
    nullOrListOfSubmodule = np.nullOr (np.listOf sub);
    eitherSubmodule = np.either sub np.str;
    listOfOwed = np.listOf owed;
    attrsOfListOfOwed = np.attrsOf (np.listOf owed);
    forged = np.either plainList forged;
    statedBelow = np.listOf stated;
    # past the bound (71 members)
    deep70 = npListN 70 np.str;
  };
  all = returned // rehomed;

  homed = s: interface.homedAt "evalModuleTree" [ "h" ] s;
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
  depths = [
    0
    1
    15
    29
    30
    31
    32
    33
  ];
  ev =
    s: defs:
    let
      r = builtins.tryEval (
        let
          v =
            (gm.evalModuleTree { } (
              [ { options.h = gm.mkOption { type = s; }; } ] ++ map (d: { config.h = d; }) defs
            )).config.h;
        in
        builtins.deepSeq v v
      );
    in
    if r.success then { ok = r.value; } else "refused";
  # stock's reading: the same declaration through nixpkgs' own `evalModules`
  evS =
    s: defs:
    let
      r = builtins.tryEval (
        let
          v =
            (nl.evalModules {
              modules = [ { options.h = nl.mkOption { type = s; }; } ] ++ map (d: { config.h = d; }) defs;
            }).config.h;
        in
        builtins.deepSeq v v
      );
    in
    if r.success then { ok = r.value; } else "refused";
  # the witness's twins: the members agreeing (foreign), and the same shape in gen's own types (native)
  vtA = np.nullOr (np.either (np.listOf np.str) (np.attrsOf vtA));
  vtN = t.nullOr (t.either (t.listOf t.str) (t.attrsOf vtN));
  witnessValues = {
    null = null;
    empty = { };
    deep = {
      a.b = null;
    };
    demandsMember = [ "x" ];
  };
in
{
  flake.tests.plain-graph = {
    test-which-records-are-returned = {
      expr = builtins.mapAttrs (
        _: s:
        let
          h = homed s;
        in
        {
          rebuilt = h ? carries;
          held =
            if h ? importedTypeWalkFuel then
              (if h.importedTypeWalkFuel == { } then "true" else "height")
            else
              "none";
        }
      ) all;
      expected =
        builtins.mapAttrs (_: _: {
          rebuilt = false;
          held = "true";
        }) returned
        // builtins.mapAttrs (_: _: {
          rebuilt = true;
          held = "none";
        }) rehomed;
    };
    # homing what homing returned returns the same: a plain graph holding the engine's answer is read by its structure
    test-homing-is-idempotent = {
      expr = builtins.mapAttrs (
        _: s:
        let
          h = homed s;
          hh = homed h;
        in
        [
          (h ? carries)
          (hh ? carries)
          (h.importedTypeWalkFuel or "none")
          (hh.importedTypeWalkFuel or "none")
        ]
      ) all;
      expected =
        builtins.mapAttrs (_: _: [
          false
          false
          { }
          { }
        ]) returned
        // builtins.mapAttrs (_: _: [
          true
          true
          "none"
          "none"
        ]) rehomed;
    };
    # the held read against the walk over the same record with its hold removed, at every depth below nixpkgs' `listOf`
    # and gen's, and against the walk over the declared record at the whole fuel
    test-the-held-answer-is-the-walk-s =
      let
        grid =
          deep:
          builtins.mapAttrs (
            _: s:
            let
              h = homed s;
            in
            map (k: [
              (outcome (deep k h))
              (outcome (deep k (uncached h)))
              (outcome (deep k s))
            ]) depths
          ) returned;
        agree = ps: builtins.all (p: builtins.elemAt p 0 == builtins.elemAt p 1) ps;
        declaredAgrees = ps: builtins.elemAt (builtins.head ps) 0 == builtins.elemAt (builtins.head ps) 2;
        np' = grid npListN;
        gen' = grid genListN;
      in
      {
        expr = {
          np = builtins.mapAttrs (_: agree) np';
          gen = builtins.mapAttrs (_: agree) gen';
          declared = builtins.mapAttrs (_: declaredAgrees) np';
        };
        expected = {
          np = builtins.mapAttrs (_: _: true) returned;
          gen = builtins.mapAttrs (_: _: true) returned;
          declared = builtins.mapAttrs (_: _: true) returned;
        };
      };
    # base's refusals: the disagreeing member keeps the record re-homed, so base's refusal fires where base fires it,
    # with the member first on the walk (`vtD`) or last (`vtR`); nixpkgs serves every one of these
    test-refusals-are-base-s = {
      expr = {
        vtDNull = ev vtD [ null ];
        vtDAttrs = ev vtD [ { } ];
        vtDDeep = ev vtD [ { a.b = null; } ];
        vtRNull = ev vtR [ null ];
        vtRAttrs = ev vtR [ { a = null; } ];
      };
      expected = {
        vtDNull = "refused";
        vtDAttrs = "refused";
        vtDDeep = "refused";
        vtRNull.ok = null;
        vtRAttrs.ok.a = null;
      };
    };
    # a bool a record states, at it or below it, keeps the record re-homed, and the walk reads as the base lib reads it
    # THE DISAGREEMENT WITNESS, gen beside stock, in both member orders (`vtD` disagreeing member first, `vtR` last),
    # over a value that never reaches the member (`null`), values demanding the recursion (`empty`, `deep`), and one
    # demanding the member itself (`demandsMember`); with its agreeing foreign twin (`vtA`) and its native twin (`vtN`,
    # gen's own types, which no payload can disagree in, so stock has no reading). The red control is the witness
    # itself: gen refuses where stock serves on the `vtD` rows, and the twins agree with stock.
    test-the-disagreement-witness-against-stock = {
      expr = {
        vtD = builtins.mapAttrs (_: v: {
          gen = ev vtD [ v ];
          stock = evS vtD [ v ];
        }) witnessValues;
        vtR = builtins.mapAttrs (_: v: {
          gen = ev vtR [ v ];
          stock = evS vtR [ v ];
        }) witnessValues;
        vtA = builtins.mapAttrs (_: v: {
          gen = ev vtA [ v ];
          stock = evS vtA [ v ];
        }) witnessValues;
        vtN = builtins.mapAttrs (_: v: ev vtN [ v ]) witnessValues;
      };
      expected = {
        vtA = {
          deep = {
            gen = {
              ok = {
                a = {
                  b = null;
                };
              };
            };
            stock = {
              ok = {
                a = {
                  b = null;
                };
              };
            };
          };
          demandsMember = {
            gen = {
              ok = [ "x" ];
            };
            stock = {
              ok = [ "x" ];
            };
          };
          empty = {
            gen = {
              ok = { };
            };
            stock = {
              ok = { };
            };
          };
          null = {
            gen = {
              ok = null;
            };
            stock = {
              ok = null;
            };
          };
        };
        vtD = {
          deep = {
            gen = "refused";
            stock = {
              ok = {
                a = {
                  b = null;
                };
              };
            };
          };
          demandsMember = {
            gen = "refused";
            stock = {
              ok = [ "x" ];
            };
          };
          empty = {
            gen = "refused";
            stock = {
              ok = { };
            };
          };
          null = {
            gen = "refused";
            stock = {
              ok = null;
            };
          };
        };
        vtN = {
          deep = {
            ok = {
              a = {
                b = null;
              };
            };
          };
          demandsMember = {
            ok = [ "x" ];
          };
          empty = {
            ok = { };
          };
          null = {
            ok = null;
          };
        };
        vtR = {
          deep = {
            gen = {
              ok = {
                a = {
                  b = null;
                };
              };
            };
            stock = {
              ok = {
                a = {
                  b = null;
                };
              };
            };
          };
          demandsMember = {
            gen = "refused";
            stock = {
              ok = [ "x" ];
            };
          };
          empty = {
            gen = {
              ok = { };
            };
            stock = {
              ok = { };
            };
          };
          null = {
            gen = {
              ok = null;
            };
            stock = {
              ok = null;
            };
          };
        };
      };
    };
    # a member sharing a visited member's key is still judged: the disagreeing sibling keeps the record re-homed, and so
    # do an unrecognised record declaring a nesting element, keyed as `str` is, in either member order, and a copy keyed
    # as `listOf str` is whose member states a `verify`
    test-a-duplicate-key-is-still-judged = {
      expr = {
        sibling = shape vA1;
        siblingFirst = shape vA1s;
        leafTwin = shape (np.either np.str strF);
        leafTwinFirst = shape (np.either strF np.str);
        statedBelowTwin = shape (np.either plainList forgedStated);
      };
      expected = {
        sibling = {
          rebuilt = true;
          held = "none";
        };
        siblingFirst = {
          rebuilt = true;
          held = "none";
        };
        leafTwin = {
          rebuilt = true;
          held = "none";
        };
        leafTwinFirst = {
          rebuilt = true;
          held = "none";
        };
        statedBelowTwin = {
          rebuilt = true;
          held = "none";
        };
      };
    };
    # base refuses the disagreeing sibling's definition in both member orders, and so does this lib
    test-refusal-independent-of-member-order = {
      expr = {
        a = ev vA1 [ [ "s" ] ];
        s = ev vA1s [ [ "s" ] ];
        aNull = ev vA1 [ null ];
        sNull = ev vA1s [ null ];
      };
      expected = {
        a = "refused";
        s = "refused";
        aNull.ok = null;
        sNull = "refused";
      };
    };
    # identity misses (no two members share closures): the walk runs to the bound, the record is re-homed, and its
    # values and refusals are base's
    test-an-identity-miss-is-base-s = {
      expr = {
        shape = {
          fresh = shape (fresh 0);
          freshD = shape (freshD 0);
          freshSub = shape (freshSub 0);
        };
        fresh = [
          (ev (fresh 0) [ null ])
          (ev (fresh 0) [ { a.b.c = null; } ])
          (ev (fresh 0) [ "s" ])
          (ev (fresh 0) [ { a = 1; } ])
        ];
        freshD = [
          (ev (freshD 0) [ null ])
          (ev (freshD 0) [ { a.b.c.d.e.f = [ "x" ]; } ])
        ];
        freshSub = [
          (ev (freshSub 0) [ null ])
          (ev (freshSub 0) [ { a.b = null; } ])
          (ev (freshSub 0) [ "s" ])
        ];
      };
      expected = {
        shape = {
          fresh = {
            rebuilt = true;
            held = "none";
          };
          freshD = {
            rebuilt = true;
            held = "none";
          };
          freshSub = {
            rebuilt = true;
            held = "none";
          };
        };
        fresh = [
          { ok = null; }
          { ok.a.b.c = null; }
          { ok = "s"; }
          "refused"
        ];
        freshD = [
          "refused"
          "refused"
        ];
        freshSub = [
          { ok = null; }
          { ok.a.b = null; }
          { ok = "s"; }
        ];
      };
    };
    # a member whose read throws takes base's path: the record re-homed, a definition that never reaches the member
    # served, and one that reaches it refused, catchably
    test-a-member-throw-is-base-s = {
      expr = {
        shape = {
          payloadLast = shape (cyc thrPayload);
          member = shape (cyc thrMember);
          check = shape (cyc thrCheck);
          payloadUnderAttrs = shape (np.attrsOf (cyc thrPayload));
        };
        payloadLast = [
          (ev (cyc thrPayload) [ { a = null; } ])
          (ev (cyc thrPayload) [ null ])
          (ev (cyc thrPayload) [ [ "s" ] ])
        ];
        payloadFirst = [
          (ev (cycF thrPayload) [ { a = null; } ])
          (ev (cycF thrPayload) [ null ])
        ];
        member = [
          (ev (cyc thrMember) [ { a = null; } ])
          (ev (cyc thrMember) [ 1 ])
          (ev (cyc thrMember) [ "s" ])
        ];
        check = [
          (ev (cyc thrCheck) [ { a = null; } ])
          (ev (cyc thrCheck) [ [ "s" ] ])
        ];
        payloadUnderAttrs = [
          (ev (np.attrsOf (cyc thrPayload)) [ { x.a = null; } ])
          (ev (np.attrsOf (cyc thrPayload)) [ { x = [ "s" ]; } ])
        ];
      };
      expected = {
        shape = {
          payloadLast = {
            rebuilt = true;
            held = "none";
          };
          member = {
            rebuilt = true;
            held = "none";
          };
          check = {
            rebuilt = true;
            held = "none";
          };
          payloadUnderAttrs = {
            rebuilt = true;
            held = "none";
          };
        };
        payloadLast = [
          { ok.a = null; }
          { ok = null; }
          "refused"
        ];
        payloadFirst = [
          "refused"
          "refused"
        ];
        member = [
          { ok.a = null; }
          "refused"
          "refused"
        ];
        check = [
          "refused"
          "refused"
        ];
        payloadUnderAttrs = [
          { ok.x.a = null; }
          "refused"
        ];
      };
    };
    test-a-stated-bool-is-read-as-written = {
      expr = {
        declared = outcome stated;
        homed = outcome (homed stated);
        below = outcome (homed rehomed.statedBelow);
      };
      expected = {
        declared = true;
        homed = false;
        below = false;
      };
    };
    test-values-unchanged = {
      expr = {
        jsonDeep = ev json [
          {
            a = {
              b = [
                1
                { c = null; }
              ];
            };
            d = "s";
          }
        ];
        jsonNull = ev json [ null ];
        jsonMerged = ev (np.attrsOf json) [
          { a.x = 1; }
          { a.y = [ 2 ]; }
          { b = "s"; }
        ];
        jsonConflict = ev json [
          { a = 1; }
          { a = 2; }
        ];
        jsonTypeError = ev json [ { a.b = x: x; } ];
        tomlDeep = ev toml [
          {
            a = {
              b = [
                1
                2
              ];
              c = true;
            };
          }
        ];
        deep33 = ev returned.deep33 [ (deepV 33) ];
        forgedServed = ev rehomed.forged [ [ "s" ] ];
        owedServed = ev rehomed.listOfOwed [ [ 1 ] ];
        owedRefused = ev rehomed.listOfOwed [ [ 2 ] ];
      };
      expected = {
        jsonDeep.ok = {
          a.b = [
            1
            { c = null; }
          ];
          d = "s";
        };
        jsonNull.ok = null;
        jsonMerged.ok = {
          a = {
            x = 1;
            y = [ 2 ];
          };
          b = "s";
        };
        jsonConflict = "refused";
        jsonTypeError = "refused";
        tomlDeep.ok.a = {
          b = [
            1
            2
          ];
          c = true;
        };
        deep33.ok = deepV 33;
        forgedServed.ok = [ "s" ];
        owedServed.ok = [ 1 ];
        owedRefused = "refused";
      };
    };
  };
}
