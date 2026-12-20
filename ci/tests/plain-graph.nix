# A recognised record whose `canNest` `true` is only the walk's exhaustion over a CLOSED GRAPH OF PLAIN MEMBERS
# (`lib/interface.nix`, `plainGraph`) is returned as it is, holding `true`, as a finite plain container is: nixpkgs'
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
