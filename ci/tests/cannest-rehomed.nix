# `canNest`'s answer, held on a record `homedAt` RE-HOMES (`lib/interface.nix`, `rehomed`): a recognised container
# re-homed because `canNest` answered `true` holds that answer (`importedTypeWalkFuel = { }`), so a walk over the rebuild
# answers at once and homes none of its elements to ask. Over a self-referential type (nixpkgs' `pkgs.formats` value
# types) that walk otherwise homes element after element to the walk's exhaustion, at every level a fold re-homes.
#
# What the cells hold:
#   - which rebuilds hold: one re-homed for a nesting element or for the walk's exhaustion holds `true`; one re-homed only
#     for an owed copy below (`canNest` answered `false`) holds nothing, nor does one whose walk read a bool a record
#     states, at it or below it (`statedUnread`): that rebuild is walked as the base lib walks it;
#   - the held answer IS the walk's: the walk over the rebuild with its hold removed answers as the held read does, at
#     every depth below nixpkgs' and gen's `listOf`, and the walk over the declared record answers the same;
#   - the merged values and refusals over those types are unchanged.
#   - the refusal moves, against stock: a re-homing disagreement (OQ2 (b)) on a member no definition reaches, which only
#     the walk over the rebuild homed, is no longer raised; every one is a value nixpkgs serves (both member orders);
#   - a stated bool: the walk over the rebuild answers as the base lib's does.
# SCOPE: `which-rebuilds-hold` pins the mechanism (a correct change of the holding predicate reds it though every answer
# agrees). The agreement cells are the answer cells. Red: with the hold written on every rebuild (owed copies included),
# `which-rebuilds-hold` and `held-is-the-walk-s-answer` red on the owed-copy rows (held `true`, walk `false`); with the
# hold tested on the record's own bool alone, `which-rebuilds-hold` and `a-stated-bool-is-read-as-written` red on the
# rows stating one below (held `true`, the base lib's walk `false`).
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

  # a bool a record states (`canNest`, read as written), and one stating `false`
  stated = np.either np.str np.int // {
    canNest = true;
  };
  statedFalse = np.str // {
    canNest = false;
  };

  heldTrue = {
    inherit json toml cycSub;
    jsonSettings = np.attrsOf json;
    attrsOfSubmodule = np.attrsOf sub;
    nullOrListOfSubmodule = np.nullOr (np.listOf sub);
    eitherSubmodule = np.either sub np.str;
    # finite, past the fuel at the root: re-homed for the walk's exhaustion
    deep33 = npListN 33 np.str;
    deep40 = npListN 40 np.str;
    # a stated bool the walk never reads: it answers on the member before it
    statedUnreached = np.either (np.attrsOf json) stated;
  };
  heldNone = {
    listOfOwed = np.listOf owed;
    attrsOfListOfOwed = np.attrsOf (np.listOf owed);
  };
  # re-homed, holding nothing: the walk read a bool a record states, at the record or below it
  statedRead = {
    inherit stated;
    statedBelow = np.listOf stated;
    statedDeeper = np.attrsOf (np.nullOr (np.listOf stated));
    statedFirst = np.either stated (np.attrsOf json);
    statedFalseFirst = np.either statedFalse (np.attrsOf json);
  };
  walked = heldTrue // heldNone;
  all = walked // statedRead;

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
  # a stock `listOf str' whose functor payload offers `int': the re-homing disagreement (OQ2 (b))
  disagree = np.listOf np.str // {
    functor = (np.listOf np.str).functor // {
      payload.elemType = np.int;
    };
  };
  vtD = np.nullOr (np.either disagree (np.attrsOf vtD));
  vtR = np.nullOr (np.either (np.attrsOf vtR) disagree);
  vtDA = np.attrsOf vtD;
  vtDS = np.nullOr (np.either disagree (np.either sub (np.attrsOf vtDS)));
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
  flake.tests.cannest-rehomed = {
    test-which-rebuilds-hold = {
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
          rebuilt = true;
          held = "true";
        }) heldTrue
        // builtins.mapAttrs (_: _: {
          rebuilt = true;
          held = "none";
        }) (heldNone // statedRead);
    };
    # the held read against the walk over the same rebuild with its hold removed, and against the walk over the declared
    # record, at every depth below nixpkgs' `listOf` and gen's
    test-held-is-the-walk-s-answer =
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
          ) walked;
        agree = ps: builtins.all (p: builtins.elemAt p 0 == builtins.elemAt p 1) ps;
        # at the whole fuel, where `homedAt` asked it: the walk over the declared record answers as the rebuild does
        declaredAgrees = ps: builtins.elemAt (builtins.head ps) 0 == builtins.elemAt (builtins.head ps) 2;
        np' = grid npListN;
        gen' = grid genListN;
      in
      {
        expr = {
          np = builtins.mapAttrs (_: agree) np';
          gen = builtins.mapAttrs (_: agree) gen';
          declared = builtins.mapAttrs (_: declaredAgrees) np';
          # the absolute answers: `true` at every depth for a held rebuild, `false` with fuel left over an owed copy
          npAnswers = builtins.mapAttrs (_: map (p: builtins.elemAt p 0)) np';
        };
        expected = {
          np = builtins.mapAttrs (_: _: true) walked;
          gen = builtins.mapAttrs (_: _: true) walked;
          declared = builtins.mapAttrs (_: _: true) walked;
          npAnswers = builtins.mapAttrs (_: _: map (_: true) depths) heldTrue // {
            listOfOwed = [
              false
              false
              false
              false
              false
              false
              true
              true
            ];
            attrsOfListOfOwed = [
              false
              false
              false
              false
              false
              true
              true
              true
            ];
            # below a stock `listOf`, nixpkgs' own `getSubModules` read of a gen chain past the fuel is refused by name
            # (`listOf`'s stated price), cached and uncached alike
            deep40 = [ true ] ++ map (_: "throws") (builtins.tail depths);
          };
        };
      };
    # THE REFUSAL MOVES (`homedAt`'s hold, against the base lib and stock). A re-homing disagreement (OQ2 (b)) on a member
    # of a self-referential rebuild refuses where a fold or the key walk homes that member, its own `r` forced first as
    # before. The walk over the rebuild no longer homes it: on a value that never reaches the member (`null`, one or two
    # definitions) the type is served, as nixpkgs serves it, as the same type with its members swapped is served, and as
    # the base lib serves a FINITE record over that member (`nullOrDisagree`, below). Those `null` rows on `vtD`, `vtDA`
    # and `vtDS` are the only cells the hold moves, each from refused to stock's value; every other cell is the base
    # lib's. The witness in both member orders (`vtD` disagreeing member first on the walk, `vtR` last), one level down
    # (`vtDA`) and beside a gen nesting member (`vtDS`), over a value never reaching the member (`null`), values
    # demanding the recursion (`empty`, `deep`) and one demanding the member (`demandsMember`); with its agreeing foreign
    # twin (`vtA`) and its native twin (`vtN`, gen's own types: no payload disagrees there, and stock has no reading).
    # The red control is the witness itself: gen refuses where stock serves on the rows demanding the member.
    test-the-disagreement-witness-against-stock =
      let
        both = ty: v: {
          gen = ev ty [ v ];
          stock = evS ty [ v ];
        };
        grid = ty: builtins.mapAttrs (_: both ty) witnessValues;
        served = v: {
          gen.ok = v;
          stock.ok = v;
        };
        refusedServed = v: {
          gen = "refused";
          stock.ok = v;
        };
      in
      {
        expr = {
          vtD = grid vtD;
          vtR = grid vtR;
          vtA = grid vtA;
          vtDS = grid vtDS;
          vtDA = builtins.mapAttrs (_: v: both vtDA { k = v; }) witnessValues;
          vtN = builtins.mapAttrs (_: v: ev vtN [ v ]) witnessValues;
          vtDTwoNull = {
            gen = ev vtD [
              null
              null
            ];
            stock = evS vtD [
              null
              null
            ];
          };
        };
        expected = {
          vtD = {
            null = served null;
            empty = refusedServed { };
            deep = refusedServed { a.b = null; };
            demandsMember = refusedServed [ "x" ];
          };
          vtR = {
            null = served null;
            empty = served { };
            deep = served { a.b = null; };
            demandsMember = refusedServed [ "x" ];
          };
          vtA = builtins.mapAttrs (_: served) witnessValues;
          vtDS = {
            null = served null;
            # stock refuses these too: the gen submodule member takes them first
            empty = {
              gen = "refused";
              stock = "refused";
            };
            deep = {
              gen = "refused";
              stock = "refused";
            };
            demandsMember = refusedServed [ "x" ];
          };
          vtDA = {
            null = served { k = null; };
            empty = refusedServed { k = { }; };
            deep = refusedServed { k.a.b = null; };
            demandsMember = refusedServed { k = [ "x" ]; };
          };
          vtN = builtins.mapAttrs (_: v: { ok = v; }) witnessValues;
          vtDTwoNull = served null;
        };
      };
    # THE COMPATIBILITY CORRECTION, NARROWLY WITNESSED: its domain is a value that reaches no member of the disagreeing
    # `either` (null under a `nullOr`, an empty container, or a container of such values). Each shape on which the hold
    # moves that gen-only refusal to stock's value runs in both member orders (`D`: the disagreeing member first on the
    # walk; `R`: last), over a value that reaches no member and its demanded non-null twin, which does. Only `D`'s
    # unreaching cell moved (base refused it); `R`'s twin was already served; every demanded twin stays refused in both
    # orders, where stock serves it (the reachable disagreement, unchanged). Stock's column is nixpkgs' own
    # `evalModules` over the same declaration.
    test-the-correction-in-both-orders =
      let
        vtRS = np.nullOr (np.either (np.either sub (np.attrsOf vtRS)) disagree);
        examples = {
          witness = {
            D = vtD;
            R = vtR;
            nullable = [ null ];
            demanded = [ [ "x" ] ];
          };
          nested = {
            D = np.attrsOf vtD;
            R = np.attrsOf vtR;
            nullable = [ { k = null; } ];
            demanded = [ { k = [ "x" ]; } ];
          };
          submoduleMember = {
            D = vtDS;
            R = vtRS;
            nullable = [ null ];
            demanded = [ [ "x" ] ];
          };
          twoDefinitions = {
            D = vtD;
            R = vtR;
            nullable = [
              null
              null
            ];
            demanded = [
              [ "x" ]
              [ "y" ]
            ];
          };
          # the domain is a value that reaches no member, not null alone: an empty container over the witness
          emptyAttrs = {
            D = np.attrsOf vtD;
            R = np.attrsOf vtR;
            nullable = [ { } ];
            demanded = [ { k = [ "x" ]; } ];
          };
          emptyList = {
            D = np.listOf vtD;
            R = np.listOf vtR;
            nullable = [ [ ] ];
            demanded = [ [ [ "x" ] ] ];
          };
          listOfNull = {
            D = np.listOf vtD;
            R = np.listOf vtR;
            nullable = [ [ null ] ];
            demanded = [ [ [ "x" ] ] ];
          };
          jsonSibling = {
            D = np.nullOr (np.either disagree (np.attrsOf json));
            R = np.nullOr (np.either (np.attrsOf json) disagree);
            nullable = [ null ];
            demanded = [ [ "x" ] ];
          };
        };
        cell =
          e: o:
          let
            ty = e.${o};
          in
          {
            nullable = {
              gen = ev ty e.nullable;
              stock = evS ty e.nullable;
            };
            demanded = {
              gen = ev ty e.demanded;
              stock = evS ty e.demanded;
            };
          };
        expect = nullV: demandedV: {
          nullable = {
            gen.ok = nullV;
            stock.ok = nullV;
          };
          demanded = {
            gen = "refused";
            stock.ok = demandedV;
          };
        };
        both = nullV: demandedV: {
          D = expect nullV demandedV;
          R = expect nullV demandedV;
        };
      in
      {
        expr = builtins.mapAttrs (_: e: {
          D = cell e "D";
          R = cell e "R";
        }) examples;
        expected = {
          witness = both null [ "x" ];
          nested = both { k = null; } { k = [ "x" ]; };
          submoduleMember = both null [ "x" ];
          # nixpkgs' `listOf` merge concatenates definitions in its own order
          twoDefinitions = both null [
            "y"
            "x"
          ];
          jsonSibling = both null [ "x" ];
          emptyAttrs = both { } { k = [ "x" ]; };
          emptyList = both [ ] [ [ "x" ] ];
          listOfNull = both [ null ] [ [ "x" ] ];
        };
      };
    # A BOOL A RECORD STATES (`canNest`, read as written), at it or below it, read by the walk `homedAt` asked: the
    # rebuild drops it, so it holds nothing and is walked over its homed elements, as the base lib walks it, and its
    # answer is the base lib's (`false` where the stated `true` was the walk's only witness). One the walk never reads
    # (`statedUnreached`) holds, and the walk over the rebuild answers as the held read does
    test-a-stated-bool-is-read-as-written = {
      expr = builtins.mapAttrs (
        _: s:
        let
          h = homed s;
        in
        {
          held = h ? importedTypeWalkFuel;
          declared = outcome s;
          homed = outcome h;
          uncached = outcome (uncached h);
        }
      ) (statedRead // { inherit (heldTrue) statedUnreached; });
      expected = {
        stated = {
          held = false;
          declared = true;
          homed = false;
          uncached = false;
        };
        statedBelow = {
          held = false;
          declared = true;
          homed = false;
          uncached = false;
        };
        statedDeeper = {
          held = false;
          declared = true;
          homed = false;
          uncached = false;
        };
        statedFirst = {
          held = false;
          declared = true;
          homed = true;
          uncached = true;
        };
        statedFalseFirst = {
          held = false;
          declared = true;
          homed = true;
          uncached = true;
        };
        statedUnreached = {
          held = true;
          declared = true;
          homed = true;
          uncached = true;
        };
      };
    };
    # values and refusals over the re-homed types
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
        deep33 = ev heldTrue.deep33 [ (deepV 33) ];
        owedServed = ev heldNone.listOfOwed [ [ 1 ] ];
        owedRefused = ev heldNone.listOfOwed [ [ 2 ] ];
        # the base lib's other disagreement readings, which the hold does not move: refused where a definition reaches
        # the member or the record is the member, served where none does on a finite record
        disagreeTop = ev disagree [ [ "s" ] ];
        nullOrDisagree = ev (np.nullOr disagree) [ null ];
        eitherDisagreeNull = ev (np.nullOr (np.either disagree np.str)) [ null ];
        eitherDisagreeStr = ev (np.nullOr (np.either disagree np.str)) [ "s" ];
        listOfDisagree = ev (np.listOf disagree) [ [ [ "s" ] ] ];
        jsonDisagreeFirstAttrs = ev (np.nullOr (np.either disagree (np.attrsOf json))) [ { a = 1; } ];
        jsonDisagreeLastNull = ev (np.nullOr (np.either (np.attrsOf json) disagree)) [ null ];
        vtDNullAttrs = ev vtD [
          null
          { }
        ];
        owedInJson = ev (np.nullOr (np.either owed (np.attrsOf json))) [ 2 ];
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
        owedServed.ok = [ 1 ];
        owedRefused = "refused";
        disagreeTop = "refused";
        nullOrDisagree.ok = null;
        eitherDisagreeNull.ok = null;
        eitherDisagreeStr.ok = "s";
        listOfDisagree.ok = [ [ "s" ] ];
        jsonDisagreeFirstAttrs = "refused";
        jsonDisagreeLastNull.ok = null;
        vtDNullAttrs = "refused";
        owedInJson = "refused";
      };
    };
  };
}
