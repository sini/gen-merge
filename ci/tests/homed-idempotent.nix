# `homedAt` IS IDEMPOTENT ON ITS OWN OUTPUT (`lib/interface.nix`, `homedAt`'s first arm): a record carrying
# `importedTypeWalkFuel`, which `homedAt` alone writes, is returned as it is. Such a record passed every test homing
# applies (`importedRehomeAt`'s agreement, `declaresNestingAt`, the owed-copy arms) when `homedAt` returned it, and those
# tests read the type alone (the door and position name a refusal, never decide one), so homing it again answers the same
# record and refuses nothing. The engine re-homes such records: `throughNullOr` homes the element of a homed `nullOr`,
# and a foreign record returned as it is reaches the fold and the key walk from more than one site.
#
# What the cells hold:
#   - a record stating the field is returned as it is, never re-homed: a stock `attrsOf` over a gen submodule, re-homed
#     as declared, is returned bare once it states the field. This is the engine's field read as the engine's own, as
#     `canNest` already reads it (a forged answer is trusted, under "errors, not forgery"); the held-height rows show
#     that homing writes the field on records it returns as they are;
#   - the merged values and refusals over a type folded as declared and folded as already homed are the same.
#   - ORDINARY COMPOSITION over a genuinely marked record (homedAt's own output): every supported constructor path
#     (`//` that leaves the payload, nixpkgs `addCheck`, `coercedTo`, `nullOr` and `listOf` wrapping, `typeMerge`,
#     `mkOptionType`) is homed as the base lib homes it. A raw `//` that rewrites the payload of a marked record keeps
#     the field and is returned as it is, where the base lib re-homes, threads or refuses: pinned as the disclosed
#     residue (`a-payload-rewriting-copy-keeps-the-field`). No author surface hands out a marked record (an option's
#     `type` is the declared one), and the base lib already returns a `//` copy of a re-homed record (`carries`) as it is.
# SCOPE: `a-held-record-is-its-own-home` pins the mechanism. Red: without the arm, `stated.holdingRebuilt` reads `true`.
# Red: with the arm extended to a record whose element holds the field (idempotence read through wrapping), the
# `nullOr` and `listOf` rows of `ordinary-copies-are-homed-as-the-base-homes-them` read `as-is`.
# `==` is no witness here: a `//` copy shares its function values, so a re-homed copy compares equal to the record.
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

  sub = t.submodule { options.x = gm.mkOption { type = t.int; }; };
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

  homed = s: interface.homedAt "evalModuleTree" [ "h" ] s;

  # genuinely marked records (homedAt's output) and the copies ordinary composition makes of them
  owed = t.int // {
    verify = v: if v == 2 then "homed-idempotent: verify rejects 2" else null;
  };
  marked = {
    nullOrDeep = homed (np.nullOr (np.listOf (np.listOf np.str)));
    attrsOfDeep = homed (np.attrsOf (np.listOf (np.listOf np.str)));
    optedOut = homed (np.functionTo json // { declaresNesting = false; });
    statedTrue = homed (np.functionTo np.str // { canNest = true; });
  };
  withElem =
    r: e:
    r
    // {
      nestedTypes = (r.nestedTypes or { }) // {
        elemType = e;
      };
      functor = r.functor // {
        payload = (r.functor.payload or { }) // {
          elemType = e;
        };
      };
    };
  supported = r: {
    description = r // {
      description = "copied";
    };
    addCheck = np.addCheck r (_: true);
    coercedTo = np.coercedTo np.str (s: [ [ s ] ]) r;
    nullOr = np.nullOr r;
    listOf = np.listOf r;
    mkOptionType = np.mkOptionType {
      name = "copy";
      inherit (r) check merge;
    };
  };
  rewriting = r: {
    elemNest = withElem r (np.listOf sub);
    elemOwed = withElem r (np.listOf owed);
    offerDisagree = r // {
      functor = r.functor // {
        payload = (r.functor.payload or { }) // {
          elemType = np.int;
        };
      };
    };
    dropOptOut = removeAttrs r [ "declaresNesting" ];
    # renamed to a recognised container over a nesting element
    renameNest = r // {
      name = "listOf";
      nestedTypes = {
        elemType = sub;
      };
      functor = r.functor // {
        name = "listOf";
        payload = {
          elemType = sub;
        };
      };
    };
  };
  # how homedAt treats a copy: refused, threaded, re-homed, marked now (returned holding an answer it did not hold),
  # or returned as it is
  homedClass =
    c:
    let
      x = builtins.tryEval (homed c);
    in
    if !x.success then
      "refused"
    else if x.value ? __threadedForeign then
      "threaded"
    else if x.value ? carries && !(c ? carries) then
      "rebuilt"
    else if x.value ? importedTypeWalkFuel && !(c ? importedTypeWalkFuel) then
      "marked-now"
    else
      "as-is";

  # returned as it is, holding `false` as a height: a recognised container over leaves and a deep element
  heldHeight = {
    eitherDeep = np.either np.str (np.listOf np.str);
    nullOrDeep = np.nullOr (np.listOf (np.listOf np.str));
    attrsOfDeep = np.attrsOf (np.listOf np.int);
  };
  # re-homed or gen's own: already their own home before the arm (`carries`)
  control = {
    jsonRebuilt = homed json;
    attrsOfSubmodule = homed (np.attrsOf sub);
    genList = t.listOf t.int;
  };

  ev =
    s: defs:
    let
      r = builtins.tryEval (
        let
          v =
            (gm.evalModuleTree { } (
              [ { options.g = gm.mkOption { type = s; }; } ] ++ map (d: { config.g = d; }) defs
            )).config.g;
        in
        builtins.deepSeq v v
      );
    in
    if r.success then { ok = r.value; } else "refused";
  cases = {
    eitherDeep = [
      [ "a" ]
      [
        [
          "a"
          "b"
        ]
      ]
      [ 1 ]
    ];
    nullOrDeep = [
      [ null ]
      [ [ [ "a" ] ] ]
      [ [ "a" ] ]
    ];
    attrsOfDeep = [
      [ { a = [ 1 ]; } ]
      [
        { a = [ 1 ]; }
        {
          a = [ 2 ];
          b = [ ];
        }
      ]
      [ { a = 1; } ]
    ];
    json = [
      [
        {
          a.b = [
            1
            null
            "x"
          ];
        }
      ]
      [
        { a.b = 1; }
        { a.c = true; }
      ]
      [
        { a = 1; }
        { a = 2; }
      ]
    ];
  };
  types' = heldHeight // {
    inherit json;
  };
in
{
  flake.tests.homed-idempotent = {
    test-a-held-record-is-its-own-home = {
      expr = {
        held = builtins.mapAttrs (
          _: s:
          let
            h = homed s;
          in
          h ? importedTypeWalkFuel.fuel && !(h ? carries)
        ) heldHeight;
        control = builtins.mapAttrs (
          _: h: (interface.homedAt "evalModuleTree" [ "elsewhere" ] h) ? carries
        ) control;
        stated.declaredRebuilt = (homed (np.attrsOf sub)) ? carries;
        stated.holdingRebuilt = (homed (np.attrsOf sub // { importedTypeWalkFuel = { }; })) ? carries;
      };
      expected = {
        held = builtins.mapAttrs (_: _: true) heldHeight;
        control = builtins.mapAttrs (_: _: true) control;
        stated.declaredRebuilt = true;
        stated.holdingRebuilt = false;
      };
    };
    # the base lib's classes, measured on 5c9a3d4 and 2ca1eab alike (`typeMerge` of a record over a function aborts in
    # both libs, uncatchably, and is not a row); `marked` reads whether the copy still states the field
    test-ordinary-copies-are-homed-as-the-base-homes-them = {
      expr = builtins.mapAttrs (
        _: r:
        builtins.mapAttrs (_: c: homedClass c) (supported r)
        // {
          typeMerge = if r.functor.name != "functionTo" then homedClass (r.typeMerge r.functor) else "n/a";
          marked = builtins.mapAttrs (_: c: c ? importedTypeWalkFuel) (supported r);
        }
      ) marked;
      expected =
        let
          markedCols = {
            description = true;
            addCheck = true;
            coercedTo = false;
            nullOr = false;
            listOf = false;
            mkOptionType = false;
          };
          container = {
            description = "as-is";
            addCheck = "as-is";
            coercedTo = "as-is";
            nullOr = "marked-now";
            listOf = "marked-now";
            typeMerge = "marked-now";
            mkOptionType = "as-is";
            marked = markedCols;
          };
          function = {
            description = "as-is";
            addCheck = "as-is";
            coercedTo = "marked-now";
            nullOr = "rebuilt";
            listOf = "rebuilt";
            typeMerge = "n/a";
            mkOptionType = "as-is";
            marked = markedCols;
          };
        in
        {
          nullOrDeep = container;
          attrsOfDeep = container;
          optedOut = function;
          statedTrue = function;
        };
    };
    # THE DISCLOSED RESIDUE: a raw `//` that rewrites a marked record's payload keeps the field, and homing returns it
    # as it is. The base lib's class is beside each row: it threads (`threaded`), re-homes for the owed copy
    # (`rebuilt`) or refuses. The field is engine-private and no author surface hands one out; a `//` copy of a re-homed
    # record (`carries`) is likewise returned as it is by the base lib
    test-a-payload-rewriting-copy-keeps-the-field = {
      expr = builtins.mapAttrs (_: r: builtins.mapAttrs (_: homedClass) (rewriting r)) marked;
      expected =
        let
          asIs = {
            elemNest = "as-is"; # base: threaded (containers, statedTrue), as-is (optedOut)
            elemOwed = "as-is"; # base: rebuilt (containers)
            offerDisagree = "as-is"; # base: refused (containers)
            dropOptOut = "as-is"; # base: refused (optedOut)
            renameNest = "as-is"; # base: threaded (containers), rebuilt (optedOut, statedTrue)
          };
        in
        {
          nullOrDeep = asIs;
          attrsOfDeep = asIs;
          optedOut = asIs;
          statedTrue = asIs;
        };
    };
    # THE PUBLIC-TYPE ABSENCE: no record a public accessor reaches holds the answer. An evaluated option's `type`, and what
    # it states it wraps, is the declared record; the import door (`mkOptionType` over a stock container it re-homes)
    # writes no answer on its path, so neither its rebuild nor any record below it holds one, swept through `nestedTypes`,
    # `carries` and `functor.payload` to `depth`. The positive controls: `homedAt`'s own output over the same declarations
    # holds it (`homed`), and the same sweep over it counts it (`sweepSeesHomed`). Red: with the door writing the answer,
    # `door.*.holds` and the sweep's counts read non-zero
    test-which-public-types-hold-the-mark =
      let
        decl = {
          nullOrDeep = np.nullOr (np.listOf (np.listOf np.str));
          attrsOfDeep = np.attrsOf (np.listOf (np.listOf np.str));
          optedOut = np.functionTo json // {
            declaresNesting = false;
          };
          inherit json;
        };
        ev = gm.evalModuleTree { } [
          { options = builtins.mapAttrs (_: ty: gm.mkOption { type = ty; }) decl; }
        ];
        holds = x: builtins.isAttrs x && x ? importedTypeWalkFuel;
        depth = 4;
        below =
          g:
          builtins.attrValues (g.nestedTypes or { })
          ++ (
            if builtins.isAttrs (g.carries or null) then
              (if g.carries ? element then [ g.carries.element ] else [ ]) ++ (g.carries.alternatives or [ ])
            else
              [ ]
          )
          ++ (
            if builtins.isAttrs ((g.functor or { }).payload or null) then
              [ (g.functor.payload.elemType or null) ]
            else
              [ ]
          );
        # the records holding the answer within `n` steps of `g`
        marked =
          n: g:
          if !(builtins.isAttrs g) then
            0
          else
            (if holds g then 1 else 0)
            + (if n == 0 then 0 else builtins.foldl' (k: e: k + marked (n - 1) e) 0 (below g));
        importable = {
          inherit json;
          attrsOfSubmodule = np.attrsOf sub;
        };
      in
      {
        expr = {
          options = builtins.mapAttrs (n: ty: {
            optionType = holds ev.options.${n}.type;
            optionElement = holds (ev.options.${n}.type.nestedTypes.elemType or null);
            homed = holds (homed ty);
          }) decl;
          sweepSeesHomed = marked depth (homed json) > 0;
          door = builtins.mapAttrs (
            _: ty:
            let
              d = gm.mkOptionType ty;
            in
            {
              holds = holds d;
              marked = marked depth d;
              carries = d ? carries && (d.nestedTypes.elemType or { }) ? carries;
            }
          ) importable;
        };
        expected = {
          options = builtins.mapAttrs (_: _: {
            optionType = false;
            optionElement = false;
            homed = true;
          }) decl;
          sweepSeesHomed = true;
          door = builtins.mapAttrs (_: _: {
            holds = false;
            marked = 0;
            carries = true;
          }) importable;
        };
      };
    test-folded-as-homed-folds-the-same = {
      expr = builtins.mapAttrs (n: s: map (defs: ev (homed s) defs) cases.${n}) types';
      expected = builtins.mapAttrs (n: s: map (defs: ev s defs) cases.${n}) types';
    };
  };
}
