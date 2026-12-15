{
  evalRequest,
  genMerge,
  genMergeCore,
  interface,
  nixpkgsLib,
  ...
}:
let
  H = import ./_fixtures/warm-helpers.nix { inherit genMerge nixpkgsLib; };
  inherit (H)
    anchor
    anchored
    byteOracle
    coldOf
    deferredStatic
    evalModuleTree
    f5
    flatBase
    gm
    hostSub
    idOf
    jsonEq
    mkChain
    mkForce
    mkOption
    npIdMod
    npSub
    overMod
    overSub
    placeOther
    plantLive
    regBase
    regMoves
    satin
    silk
    stash
    strip
    t
    warmOf
    wrapped
    wrappedMoves
    ;
  plantInert = [
    {
      _file = "plant";
      options.grommet = mkOption {
        type = t.str;
        default = "plain";
        internal = true;
      };
    }
  ];
  regHolds = [
    {
      _file = "reg-edit";
      config.hosts.pewter.tally = mkForce 7;
    }
  ];
  # ══ region 2 fixtures — WHERE THE FACT'S DOMAIN ENDS ══════════════════════════════════════════
  #
  # The bound reads the map at positions the DECLARATION stratum names, so the boundary of what the
  # engine calls a minted identity is the boundary of that stratum — and these three fixtures put the
  # same identity SHAPE on either side of it. `crateOf` is `idOf`'s digest as a VALUE rather than a
  # module: reflected off the tree's declared `str` options, so `plantLive` moves it exactly the way
  # it moves the flat arm's — a new declared `str` joins the reflected key set and the digest changes.
  crateOf =
    config: options:
    let
      keys = builtins.filter (
        k:
        builtins.elem (options.${k}.type.name or "") [
          "str"
          "string"
        ]
        && !(options.${k}.internal or false)
      ) (builtins.attrNames options);
    in
    "crate:" + builtins.hashString "sha256" (builtins.toJSON (map (k: config.${k}) keys));
  # OUT — AT an untyped slot. `raw` carries no identity, so the value sitting here is not an instance
  # this tree minted, whatever keys it has: membership is decided by the declaration, never by the
  # value (owner-ruled 2026-09-25, reversing the earlier value-first rule, under which
  # this position was IN and refused).
  rawAtBase = [
    (
      { config, options, ... }:
      {
        options.name = mkOption { type = t.str; };
        options.stow = mkOption { type = t.raw; };
        config.stow.id_hash = crateOf config options;
      }
    )
    {
      _file = "raw-base";
      config.name = "igloo";
    }
  ];
  # OUT — one level further down, and that level has no declaration. `raw` names nothing below
  # itself, so `stow.inner` is not a coordinate this option tree can produce.
  rawBelowBase = [
    (
      { config, options, ... }:
      {
        options.name = mkOption { type = t.str; };
        options.stow = mkOption { type = t.raw; };
        config.stow.inner.id_hash = crateOf config options;
      }
    )
    {
      _file = "raw-base";
      config.name = "igloo";
    }
  ];
  # OUT — the freeform layer has no declaration AT ALL (`config` is the freeform config updated by
  # the declared one), and the ecosystem's `freeformType` is `lazyAttrsOf anything`, whose element is
  # terminal. Nothing in the stratum names a freeform key, at any depth.
  freeformIdBase = [
    (
      { config, options, ... }:
      {
        config._module.freeformType = t.lazyAttrsOf t.anything;
        options.name = mkOption { type = t.str; };
        config.stow.id_hash = crateOf config options;
      }
    )
    {
      _file = "ff-base";
      config.name = "igloo";
    }
  ];
  # OUT — an ELEMENT of a container of an untyped slot. `attrsOf raw` enumerates `bag`'s keys, and
  # each entry is a `raw` position: the same boundary as `rawAtBase`, one container level down.
  rawElemBase = [
    (
      { config, options, ... }:
      {
        options.name = mkOption { type = t.str; };
        options.bag = mkOption {
          type = t.attrsOf t.raw;
          default = { };
        };
        config.bag.k.id_hash = crateOf config options;
      }
    )
    {
      _file = "raw-base";
      config.name = "igloo";
    }
  ];
  # OUT — a MEMBER of a union. `either` declares nothing of its own, and which member a value is can
  # only be read off the value, so the declaration does not name an instance here.
  eitherBase = [
    { options.pick = mkOption { type = t.either hostSub t.str; }; }
    {
      _file = "either-base";
      config.pick.spool = "silk";
    }
  ];
  eitherMoves = [
    {
      _file = "either-edit";
      config.pick.spool = mkForce "satin";
    }
  ];
  placePair =
    view: base: edit:
    let
      tryOk = e: builtins.tryEval (builtins.deepSeq e e);
      w = tryOk (view (warmOf base edit).config);
      c = tryOk (view (coldOf (base ++ edit)).config);
    in
    {
      warm = w.success;
      cold = c.success;
      eq = w.success && c.success && jsonEq w.value c.value;
    };
  placeRow =
    {
      ty,
      a,
      b,
      view ? (c: c),
    }:
    {
      hold = placePair view (anchored ty a) placeOther;
      move = placePair view (anchored ty a) [
        {
          _file = "place-edit";
          config.h = mkForce b;
        }
      ];
    };
  placeServed = {
    warm = true;
    cold = true;
    eq = true;
  };
  bothServed = {
    hold = placeServed;
    move = placeServed;
  };
  # walked: the hold re-composes, the move is refused (by gen-memo, a throw `tryEval` contains)
  placeWalked = {
    hold = placeServed;
    move = {
      warm = false;
      cold = true;
      eq = false;
    };
  };
  # the value a `deferredModuleWith` holds is a MODULE, whose `imports` holds `npIdMod`, a function
  # with no JSON form: compared by its count
  deferredView = c: c // { h = builtins.length c.h.imports; };
  # a `getSubOptions` that is a functor set, not a lambda: callable, as nixpkgs' own reader calls it
  functorSub = npSub // {
    getSubOptions = {
      __functor = _self: prefix: npSub.getSubOptions prefix;
    };
  };
  elemRow =
    ty:
    placeRow {
      ty = t.attrsOf ty;
      a.p = silk;
      b.p = satin;
    };
  modRow =
    ty:
    placeRow {
      inherit ty;
      a = silk;
      b = satin;
    };
  npRead =
    ty: v:
    (nixpkgsLib.evalModules {
      modules = [
        { options.h = nixpkgsLib.mkOption { type = ty; }; }
        { config.h = v; }
      ];
    }).config.h;
  placedOf =
    d: builtins.mapAttrs (_: o: { inherit (o) loc declarations; }) (removeAttrs d [ "_module" ]);
  walkDeclares = ty: interface.importedWalkDeclares ty (interface.importedSubstructure ty);
  # a gen record stating its own `declares` (none) beside a raw verdict-`false` published field
  statedCopy = hostSub // {
    substructure = hostSub.substructure // {
      declares = _prefix: { };
    };
    getSubOptions = f5;
  };
  tagType = nixpkgsLib.types.attrTag { a = nixpkgsLib.mkOption { type = npSub; }; };
  tagRow =
    ty:
    placeRow {
      inherit ty;
      a.a = silk;
      b.a = satin;
    };
  warmRefused = {
    warm = false;
    cold = true;
    eq = false;
  };
in
{
  flake.tests.warm = {
    # ══ region 2 — THE ARMING ARMS ════════════════════════════════════════════════════════════════
    #
    # These are the cells that make the two refusals below mean something. A construction that
    # refused every decl-side contribution, or every warm re-compose at all, would satisfy both
    # refusals and fail here — and it would destroy reuse for every consumer of this engine while
    # doing it. The predicate has to see an identity MOVE, not an edit.

    # The same option as the live plant, carrying `internal = true`. It is still a decl-side
    # contribution and still makes the base module dirty, so `id_hash` is re-merged for a
    # declaration-side reason and comes back with the SAME value. Warm, no reason, no refusal.
    test-identity-inert-option-still-recomposes-warm =
      let
        w = warmOf flatBase plantInert;
      in
      {
        expr = {
          mode = w.warmDecision.mode;
          reason = w.warmDecision.reason;
          idHashHeld = w.config.id_hash == (coldOf flatBase).config.id_hash;
          remergedForADeclSideReason = w.warmDecision.remerged ? id_hash;
        };
        expected = {
          mode = "warm";
          reason = null;
          idHashHeld = true;
          remergedForADeclSideReason = true;
        };
      };
    # The registry arming arm, and the GRANULARITY FACT in the same cell. The edit moves a declared
    # field of `hosts.pewter` that is not an identity key: `hosts` is re-merged, nothing minted
    # moves, and warm serves the result. `remerged` names the declared LEAF and carries no `id_hash`
    # key on this shape at all — which is why the fact this engine hands the plane is a per-instance
    # identity map and not a set of declaration paths.
    test-registry-non-identity-edit-recomposes-warm =
      let
        w = warmOf regBase regHolds;
        c = coldOf regBase;
      in
      {
        expr = {
          mode = w.warmDecision.mode;
          reason = w.warmDecision.reason;
          remergedKeys = builtins.attrNames w.warmDecision.remerged;
          remergedNamesNoIdentity = w.warmDecision.remerged ? id_hash;
          pewterHeld = w.config.hosts.pewter.id_hash == c.config.hosts.pewter.id_hash;
          damaskHeld = w.config.hosts.damask.id_hash == c.config.hosts.damask.id_hash;
          editLanded = w.config.hosts.pewter.tally;
        };
        expected = {
          mode = "warm";
          reason = null;
          remergedKeys = [ "hosts" ];
          remergedNamesNoIdentity = false;
          pewterHeld = true;
          damaskHeld = true;
          editLanded = 7;
        };
      };
    # ══ region 2 — WHAT THE FACT DOES *NOT* HOLD, stated rather than left to be inferred ══════════
    #
    # The other side of the refusals on `flake.testsError.warm`. Those say what a moved identity
    # costs; this says where the engine stops calling one a minted identity at all — and the classes
    # here are the WHOLE of the difference, which is why they are asserted together rather than one
    # per cell. THE BOUNDARY: a minted instance must sit at a position whose declared type carries
    # identity; an identity in an untyped slot is not tracked by the warm plane. An `id_hash` AT a
    # `raw` leaf (`at*`), as an ELEMENT of `attrsOf raw` (`elem*`), as a member of a union
    # (`either*`), BELOW a terminal-typed leaf (`below*`), and anywhere in the freeform layer
    # (`free*`) are values carried to a slot whose declaration names no instance. The byte oracle
    # still compares them; the identity fact does not.
    #
    # ★ THE FIRST THREE ARE LOSSES, PINNED. Under the earlier value-first rule each was
    # REFUSED (`at*` was that row's own IN cell, `…-at-a-terminal-typed-position-refuses-by-name`,
    # re-stated here). The owner ruled the declaration decides (2026-09-25, "2, with
    # both losses pinned"), which is what keeps a warm `.config` read from forcing leaves nobody read.
    #
    # ★ `moved` IS THE ARMING HALF AND IT IS WHAT MAKES THE CELL DISCRIMINATE. Without it, a
    # construction that found no identity anywhere — or one that never computed the fact at all —
    # would read green on a fixture where nothing had moved. It asserts the digest genuinely changed
    # across the re-compose, so the only thing left for `mode`/`reason` to say is that the change was
    # not refused. The refusal cells are the instrument's other arm: they fail by NOT throwing, so no
    # construction answering empty everywhere can pass both.
    #
    # ★ AND THE REDUCTION IS NOT SOFTENED. On the ecosystem's own `hasId` membership test, both
    # values below ARE instances; a warm re-compose that moves one is no longer refused. What they
    # are not is instances THIS option tree minted, which is the domain `priorIdentities`'s own bound
    # names — and a cell is what keeps the difference legible instead of silent.
    test-identity-outside-the-declaration-stratum-is-not-a-minted-identity =
      let
        at = warmOf rawAtBase plantLive;
        elem = warmOf rawElemBase plantLive;
        either = warmOf eitherBase eitherMoves;
        below = warmOf rawBelowBase plantLive;
        free = warmOf freeformIdBase plantLive;
      in
      {
        expr = {
          atMode = at.warmDecision.mode;
          atReason = at.warmDecision.reason;
          atMoved = at.config.stow.id_hash != (coldOf rawAtBase).config.stow.id_hash;
          atByte = jsonEq at.config (coldOf (rawAtBase ++ plantLive)).config;

          elemMode = elem.warmDecision.mode;
          elemReason = elem.warmDecision.reason;
          elemMoved = elem.config.bag.k.id_hash != (coldOf rawElemBase).config.bag.k.id_hash;
          elemByte = jsonEq elem.config (coldOf (rawElemBase ++ plantLive)).config;

          eitherMode = either.warmDecision.mode;
          eitherReason = either.warmDecision.reason;
          eitherMoved = either.config.pick.id_hash != (coldOf eitherBase).config.pick.id_hash;
          eitherByte = jsonEq either.config (coldOf (eitherBase ++ eitherMoves)).config;

          belowMode = below.warmDecision.mode;
          belowReason = below.warmDecision.reason;
          belowMoved = below.config.stow.inner.id_hash != (coldOf rawBelowBase).config.stow.inner.id_hash;
          belowByte = jsonEq below.config (coldOf (rawBelowBase ++ plantLive)).config;

          freeMode = free.warmDecision.mode;
          freeReason = free.warmDecision.reason;
          freeMoved = free.config.stow.id_hash != (coldOf freeformIdBase).config.stow.id_hash;
          freeByte = jsonEq free.config (coldOf (freeformIdBase ++ plantLive)).config;
        };
        expected = {
          atMode = "warm";
          atReason = null;
          atMoved = true;
          atByte = true;

          elemMode = "warm";
          elemReason = null;
          elemMoved = true;
          elemByte = true;

          eitherMode = "warm";
          eitherReason = null;
          eitherMoved = true;
          eitherByte = true;

          belowMode = "warm";
          belowReason = null;
          belowMoved = true;
          belowByte = true;

          freeMode = "warm";
          freeReason = null;
          freeMoved = true;
          freeByte = true;
        };
      };
    # A WARM `.config` READ FORCES NO DECLARED LEAF THAT IS NOT AN INSTANCE'S `id_hash`, as cold does
    # not (ADR-0008 §2). An undefined option, in the base or in the edit, and a defined leaf whose
    # value throws, each leave a sibling readable warm.
    # ★ `regBase` CARRIES AN INSTANCE, and that is what arms the cell: gen-memo's `movedIdentities`
    # reads the NEXT map only under a key of the PRIOR one, so over an instance-free base the next
    # walk never runs and `inEditRead` is green whatever the walk forces. `movedRefused` is the
    # half that shows the walk ran at all: the same fixture with the instance moved must refuse.
    test-warm-config-read-forces-no-undeclared-identity =
      let
        undefinedIn = [
          {
            _file = "u";
            options.never = mkOption { type = t.str; };
          }
        ];
        booming = [
          {
            _file = "b";
            options.boom = mkOption { type = t.str; };
            config.boom = throw "a leaf nobody read was forced";
          }
        ];
        other = [
          {
            _file = "o";
            options.other = mkOption { type = t.str; };
            config.other = "o";
          }
        ];
        ok = e: (builtins.tryEval e).success;
        inBase = warmOf (regBase ++ undefinedIn) other;
        inEdit = warmOf regBase (undefinedIn ++ other);
        boomed = warmOf (regBase ++ booming) other;
      in
      {
        expr = {
          inBaseRead = ok inBase.config.other;
          inEditRead = ok inEdit.config.other;
          boomRead = ok boomed.config.other;
          neverReused = builtins.elem "never" inBase.warmDecision.reused;
          hostsReused = builtins.elem "hosts" inEdit.warmDecision.reused;
          pewter = inEdit.config.hosts.pewter.id_hash == (coldOf regBase).config.hosts.pewter.id_hash;
          movedRefused = !(ok (warmOf (regBase ++ undefinedIn) (regMoves ++ other)).config.other);
        };
        expected = {
          inBaseRead = true;
          inEditRead = true;
          boomRead = true;
          neverReused = true;
          hostsReused = true;
          pewter = true;
          movedRefused = true;
        };
      };
    # A WRAPPER THAT ADDS NO PATH LEVEL HOLDS ITS INSTANCE AT ITS OWN POSITION: under gen's `nullOr`
    # an unrelated edit re-composes warm, byte-identical to cold, and an edit moving the instance is
    # refused (`tryEval` contains the refusal, a throw). A walk that iterated the instance's own keys
    # as container entries aborts here, uncatchably. `absent` is a nullable left null.
    # nixpkgs' `nullOr`/`uniq`/`unique` and `attrsOf` (`foreignContainer`) are RAW foreign records:
    # they state no position for their element, and the walk does not read their functor payload to
    # find one, so it stops there — the moved instance is SERVED warm, byte-identical to cold.
    test-identity-wrapper-without-a-path-level-holds-its-instance-in-place =
      let
        ok = e: (builtins.tryEval (builtins.deepSeq e e)).success;
        np = nixpkgsLib.types;
        other = [
          {
            _file = "o";
            options.other = mkOption { type = t.str; };
            config.other = "o";
          }
        ];
        arm = ty: {
          held = jsonEq (warmOf (wrapped ty) other).config (coldOf (wrapped ty ++ other)).config;
          moveRefused = !(ok (warmOf (wrapped ty) wrappedMoves).config);
        };
        # the move replaces the whole value, so `uniq`/`unique` see one definition after priority
        wholeMove = [
          {
            _file = "wrap-edit";
            config.h = mkForce { spool = "satin"; };
          }
        ];
        served = ty: {
          held = jsonEq (warmOf (wrapped ty) other).config (coldOf (wrapped ty ++ other)).config;
          moveServed =
            let
              w = (warmOf (wrapped ty) wholeMove).config;
            in
            ok w && jsonEq w (coldOf (wrapped ty ++ wholeMove)).config;
        };
        absent = [
          {
            options.h = mkOption {
              type = t.nullOr hostSub;
              default = null;
            };
          }
        ];
        foreignReg = [
          { options.hs = mkOption { type = np.attrsOf npSub; }; }
          {
            _file = "fr";
            config.hs.p.spool = "silk";
          }
        ];
      in
      {
        expr = {
          nullOr = arm (t.nullOr hostSub);
          npNullOr = served (np.nullOr npSub);
          npUniq = served (np.uniq npSub);
          npUnique = served (np.unique { message = "warm-unique"; } npSub);
          absent = jsonEq (warmOf absent other).config (coldOf (absent ++ other)).config;
          foreignContainer = jsonEq (warmOf foreignReg other).config (coldOf (foreignReg ++ other)).config;
        };
        expected =
          let
            both = {
              held = true;
              moveRefused = true;
            };
            servedBoth = {
              held = true;
              moveServed = true;
            };
          in
          {
            nullOr = both;
            npNullOr = servedBoth;
            npUniq = servedBoth;
            npUnique = servedBoth;
            absent = true;
            foreignContainer = true;
          };
      };
    # A FOREIGN CONTAINER FORWARDING ITS ELEMENT'S MODULE SET HOLDS NO INSTANCE AT ITS POSITION. With
    # `nestedTypes` stripped, a nixpkgs `listOf`/`attrsOf`/`functionTo` states nothing but the
    # `getSubModules` it forwards; the options its `getSubOptions` hands back sit one placeholder
    # segment below (`*`, `<name>`, `<function body>`), so the walk does not read the container as an
    # instance, and warm equals cold on the hold and the move. Before, the walk read `.id_hash` off
    # the container, an abort `tryEval` does not contain. `idKey` names an entry `id_hash`: the
    # misread there does not abort at `v ? id_hash` and reads a set as the identity, so only the
    # placement read serves it.
    test-a-foreign-container-forwarding-its-module-set-is-served-warm = {
      expr =
        let
          np = nixpkgsLib.types;
        in
        {
          listOf = placeRow {
            ty = strip (np.listOf npSub);
            a = [ silk ];
            b = [ satin ];
          };
          attrsOf = placeRow {
            ty = strip (np.attrsOf npSub);
            a.p = silk;
            b.p = satin;
          };
          functionTo = placeRow {
            ty = strip (np.functionTo npSub);
            a = _: silk;
            b = _: satin;
            view = c: c // { h = c.h null; };
          };
          listOfListOf = placeRow {
            ty = strip (np.listOf (np.listOf npSub));
            a = [ [ silk ] ];
            b = [ [ satin ] ];
          };
          idKey = placeRow {
            ty = strip (np.attrsOf npSub);
            a.id_hash = silk;
            b.id_hash = satin;
          };
        };
      expected = {
        listOf = bothServed;
        attrsOf = bothServed;
        functionTo = bothServed;
        listOfListOf = bothServed;
        idKey = bothServed;
      };
    };
    # A STOCK `coercedTo` OVER A FOREIGN CONTAINER, nothing stripped: its `nestedTypes` are
    # `coercedType`/`finalType`, neither a gen role, and it forwards its final type's module set,
    # which sits one placeholder below. Served warm, equal to cold, where it aborted.
    test-a-stock-coercedTo-over-a-foreign-container-is-served-warm = {
      expr =
        let
          np = nixpkgsLib.types;
          coerced = final: f: {
            ty = np.coercedTo np.str f final;
            a = "silk";
            b = "satin";
          };
        in
        {
          listOf = placeRow (coerced (np.listOf npSub) (s: [ { spool = s; } ]));
          attrsOf = placeRow (
            coerced (np.attrsOf npSub) (s: {
              p.spool = s;
            })
          );
          attrListOf = placeRow (coerced (np.attrListOf npSub) (s: [ { p.spool = s; } ]));
        };
      expected = {
        listOf = bothServed;
        attrsOf = bothServed;
        attrListOf = bothServed;
      };
    };
    # `getSubOptions` IS READ ONLY WHEN IT CAN BE CALLED. A set that is not a functor states no
    # declaration: the position is not walked and warm equals cold, where calling it aborted. A
    # functor set IS callable, as nixpkgs' own reader calls it: under nixpkgs' submodule the instance
    # is still walked (the move refused), and gen's `listOf` over it still declares the element's
    # options at its placeholder, the plain submodule's the control.
    test-a-getSubOptions-is-read-only-when-it-can-be-called = {
      expr = {
        notCallable = placeRow {
          ty = strip (nixpkgsLib.types.nullOr npSub) // {
            getSubOptions = { };
          };
          a = silk;
          b = satin;
        };
        functor = placeRow {
          ty = functorSub;
          a = silk;
          b = satin;
        };
        functorDeclares = builtins.attrNames ((t.listOf functorSub).getSubOptions [ "x" ]);
        plainDeclares = builtins.attrNames ((t.listOf npSub).getSubOptions [ "x" ]);
      };
      expected = {
        notCallable = bothServed;
        functor = placeWalked;
        functorDeclares = [
          "_module"
          "id_hash"
          "spool"
        ];
        plainDeclares = [
          "_module"
          "id_hash"
          "spool"
        ];
      };
    };
    # A `getSubOptions` THAT REACHES NO FUNCTION IS NOT READ FOR THE DECLARATION: the walk reads the record's
    # rebuild over its own module set, the type nixpkgs' declaration merge holds there, so the instance is walked
    # where the unmodified record walks it (the `…Orig` rows), at `h.p` as gen `attrsOf`'s element and at `h` at the
    # position. The warm hold serves nixpkgs' own value, and equals cold on values and provenance; the declarations
    # read are the unmodified record's, at its locs and with its labels (`<unknown-file>`). The moved identity's
    # refusal text is on `flake.testsError.warm`.
    test-a-getSubOptions-reaching-no-function-is-walked-through-the-rebuild = {
      expr = {
        elem = elemRow (overSub f5);
        elemOrig = elemRow npSub;
        mod = modRow (overMod f5);
        modOrig = modRow (strip (nixpkgsLib.types.nullOr npSub));
        elemValue = jsonEq (warmOf (anchored (t.attrsOf (overSub f5)) { p = silk; }) placeOther).config.h (
          npRead (nixpkgsLib.types.attrsOf (overSub f5)) { p = silk; }
        );
        modValue = jsonEq (warmOf (anchored (overMod f5) silk) placeOther).config.h (
          npRead (overMod f5) silk
        );
        elemOracle = byteOracle (anchored (t.attrsOf (overSub f5)) { p = silk; }) placeOther;
        modOracle = byteOracle (anchored (overMod f5) silk) placeOther;
        elemDeclares = placedOf (
          walkDeclares (overSub f5) [
            "h"
            "<name>"
          ]
        );
        modDeclares = placedOf (walkDeclares (overMod f5) [ "h" ]);
        declaredAt = (walkDeclares (overMod f5) [ "h" ]).spool.declarations;
      };
      expected = {
        elem = placeWalked;
        elemOrig = placeWalked;
        mod = placeWalked;
        modOrig = placeWalked;
        elemValue = true;
        modValue = true;
        elemOracle = true;
        modOracle = true;
        elemDeclares = placedOf (
          npSub.getSubOptions [
            "h"
            "<name>"
          ]
        );
        modDeclares = placedOf ((strip (nixpkgsLib.types.nullOr npSub)).getSubOptions [ "h" ]);
        declaredAt = ((strip (nixpkgsLib.types.nullOr npSub)).getSubOptions [ "h" ]).spool.declarations;
      };
    };
    # ONLY A `false` VERDICT TAKES THE REBUILD, AND ONLY ON A RAW RECORD. A set pattern the pushed set cannot bind
    # and chains of 31 and 32 steps ending at 5 are `false`, and walk as the unmodified record does. A functor
    # reaching a function (`two`) answers its own field; one whose body throws throws, both as before. A chain of
    # 33 steps exhausts the verdict's fuel (`null`) and is applied as given, so one ending at a function returning
    # no option states no declaration and is not walked, both arms served. A record stating `substructure` answers
    # its own `declares` (here none), whatever its published field. `attrTag`'s rebuild destructures located
    # modules (`{ _file, imports }`), and the overridden record walks as the unmodified one.
    test-only-a-getSubOptions-reaching-no-function-takes-the-rebuild = {
      expr = {
        unbindable = modRow (overMod {
          __functor = { absent }: 5;
        });
        chain31 = modRow (overMod (mkChain 31 5));
        chain32 = modRow (overMod (mkChain 32 5));
        two = modRow (overMod {
          __functor = _: { __functor = _: npSub.getSubOptions; };
        });
        throws = modRow (overMod {
          __functor = _: throw "a functor body that throws";
        });
        chain33Blind = modRow (overMod (mkChain 33 (_p: { })));
        stated = modRow statedCopy;
        attrTag = jsonEq (tagRow (tagType // { getSubOptions = f5; })) (tagRow tagType);
      };
      expected = {
        unbindable = placeWalked;
        chain31 = placeWalked;
        chain32 = placeWalked;
        two = placeWalked;
        throws = {
          hold = warmRefused;
          move = warmRefused;
        };
        chain33Blind = bothServed;
        stated = bothServed;
        attrTag = true;
      };
    };
    # A MODULE WHERE THE DECLARATION PLACES AN INSTANCE IS REFUSED WARM, BY NAME. nixpkgs'
    # `deferredModuleWith` places its static modules' options at its position, so its declaration
    # declares `id_hash` there; the value is a module, which no declaration field says. The walk does
    # not decide instance-hood by the value (ADR-0034), so the read the declaration
    # claims is refused: warm is refused on the hold and the move, cold serves. The message is pinned
    # on `flake.testsError.warm` (`test-a-deferred-module-where-an-instance-is-declared-refuses-by-name`).
    test-a-deferred-module-where-an-instance-is-declared-is-refused-warm = {
      expr = placeRow {
        ty = deferredStatic;
        a = silk;
        b = satin;
        view = deferredView;
      };
      expected =
        let
          refused = {
            warm = false;
            cold = true;
            eq = false;
          };
        in
        {
          hold = refused;
          move = refused;
        };
    };
    # THE REFUSAL FIRES ONLY WHERE THE MISREAD WAS FORCED. An edit that DECLARES and defines the
    # deferred position is served warm, equal to cold: the prior map has no `h`, and gen-memo forces a
    # new position's key, never its value, so the refusal sits in the value, where `v.id_hash` sat.
    test-a-deferred-module-the-edit-declares-is-served-warm = {
      expr = placePair deferredView (anchor ++ placeOther) [
        { options.h = mkOption { type = deferredStatic; }; }
        {
          _file = "place-base";
          config.h = silk;
        }
      ];
      expected = placeServed;
    };
    # THE SAME READ AS A GEN CONTAINER'S ELEMENT. gen's `attrsOf`/`listOf` expand a foreign element's
    # declaration once, at the placeholder, and hand it to every entry; an element forwarding its set
    # one level further down (a stock `coercedTo` over `listOf`, a stripped `listOf`) holds no
    # instance at the entry, so the entries are not walked and warm equals cold on the hold and the
    # move. Without the read there, each entry, a list, was read as an instance and refused warm
    # where cold serves. A nixpkgs submodule as the element sits at the entry and is still walked.
    test-a-gen-container-over-a-forwarding-foreign-element-is-served-warm = {
      expr =
        let
          np = nixpkgsLib.types;
        in
        {
          attrsOfCoercedListOf = placeRow {
            ty = t.attrsOf (np.coercedTo np.str (s: [ { spool = s; } ]) (np.listOf npSub));
            a.p = "silk";
            b.p = "satin";
          };
          listOfStrippedListOf = placeRow {
            ty = t.listOf (strip (np.listOf npSub));
            a = [ [ silk ] ];
            b = [ [ satin ] ];
          };
          attrsOfSubmodule = placeRow {
            ty = t.attrsOf npSub;
            a.p = silk;
            b.p = satin;
          };
        };
      expected = {
        attrsOfCoercedListOf = bothServed;
        listOfStrippedListOf = bothServed;
        attrsOfSubmodule = placeWalked;
      };
    };
    # A MODULE SET HELD AT ITS POSITION IS STILL WALKED, and the move refused: nixpkgs' `submodule`,
    # an `attrTag` tag, `coercedTo` over a submodule, a stripped `nullOr` (a wrapper places its set at
    # its position), and a hand-written `getSubOptions` whose records carry the `loc` the protocol
    # stamps. Stock `listOf`/`attrsOf` stay served (`test-the-walk-reads-no-raw-payload`). A
    # hand-written `getSubOptions` whose records state no `loc` states no placement: served, warm
    # equal to cold, which is where the refusal given up would have fired.
    test-a-foreign-module-set-held-at-its-position-is-still-walked = {
      expr =
        let
          np = nixpkgsLib.types;
          at =
            ty:
            placeRow {
              inherit ty;
              a = silk;
              b = satin;
            };
          hand =
            stamp:
            npSub
            // {
              getSubOptions = prefix: {
                id_hash =
                  nixpkgsLib.mkOption { type = np.str; }
                  // (if stamp then { loc = prefix ++ [ "id_hash" ]; } else { });
              };
            };
        in
        {
          submodule = at npSub;
          attrTag = placeRow {
            ty = np.attrTag { a = nixpkgsLib.mkOption { type = npSub; }; };
            a.a = silk;
            b.a = satin;
          };
          coercedTo = placeRow {
            ty = np.coercedTo np.str (s: { spool = s; }) npSub;
            a = "silk";
            b = "satin";
          };
          strippedNullOr = at (strip (np.nullOr npSub));
          handLoc = at (hand true);
          handNoLoc = at (hand false);
          listOf = placeRow {
            ty = np.listOf npSub;
            a = [ silk ];
            b = [ satin ];
          };
          attrsOf = placeRow {
            ty = np.attrsOf npSub;
            a.p = silk;
            b.p = satin;
          };
        };
      expected = {
        submodule = placeWalked;
        attrTag = placeWalked;
        coercedTo = placeWalked;
        strippedNullOr = placeWalked;
        handLoc = placeWalked;
        handNoLoc = bothServed;
        listOf = bothServed;
        attrsOf = bothServed;
      };
    };
    # A REUSED `moduleTree` LEAF REPORTS ITS DROPPED DEFS, as the cold merge does (ADR-0025 item 1 on
    # the incremental plane). `nest` must be in `reused`: without it this cell measures the cold
    # branch and passes on a warm splice that answers `[ ]`. The report is asserted against the COLD
    # eval's, not a literal alone, so the two planes are held to one answer; `.config` byte-identity
    # is the fence that the report moved nothing else.
    # The warm identity walk (`priorIdentities`) passes this leaf on both configs: `inst` is a minted
    # instance in the BASE, so the prior map is non-empty and the NEXT walk is forced too (gen-memo's
    # `movedIdentities` reads the next map only under a prior key). At `nest` the walk meets the
    # tree type and reads it as it reads a `submodule`.
    test-reused-module-tree-leaf-reports-its-dropped-def =
      let
        inner =
          (evalModuleTree { check = false; } [
            {
              options.known = mkOption { type = t.str; };
            }
          ]).type;
        base = [
          {
            options.nest = mkOption { type = inner; };
            options.inst = mkOption { type = hostSub; };
          }
          {
            _file = "C";
            config.nest = {
              known = "k";
              bogus = "B";
            };
            config.inst.spool = "s";
          }
        ];
        edited = [
          {
            options.other = mkOption { type = t.str; };
            config.other = "o";
          }
        ];
        coldLax = mods: evalModuleTree { check = false; } mods;
        w = evalModuleTree {
          check = false;
          warmFrom = coldLax base;
          editedModules = edited;
        } (base ++ edited);
        c = coldLax (base ++ edited);
      in
      {
        expr = {
          nestReused = builtins.elem "nest" w.warmDecision.reused;
          warmReport = w.undeclared;
          agreesWithCold = w.undeclared == c.undeclared;
          configByte = jsonEq w.config c.config;
        };
        expected = {
          nestReused = true;
          warmReport = [
            {
              file = "C";
              path = [
                "nest"
                "bogus"
              ];
            }
          ];
          agreesWithCold = true;
          configByte = true;
        };
      };
    # A TREE AS A CONTAINER'S OR WRAPPER'S ELEMENT: an unrelated edit re-composes warm and
    # byte-identical to cold, on every row, the empty and defaulted `attrsOf` included. `inst` is a
    # minted instance in the BASE, so the next walk is forced. The walk reads the tree element as it
    # reads a `submodule` one.
    test-identity-walk-stops-at-a-seam-element =
      let
        inner =
          (evalModuleTree { check = false; } [ { options.known = mkOption { type = t.str; }; } ]).type;
        ok = e: (builtins.tryEval (builtins.deepSeq e e)).success;
        other = [
          {
            _file = "o";
            options.other = mkOption { type = t.str; };
            config.other = "o";
          }
        ];
        arm =
          decl: defs:
          let
            base = [
              {
                options.n = decl;
                options.inst = mkOption { type = hostSub; };
              }
              {
                _file = "sv";
                config = defs // {
                  inst.spool = "s";
                };
              }
            ];
            w = (warmOf base other).config;
          in
          ok w && jsonEq w (coldOf (base ++ other)).config;
        at = ty: v: arm (mkOption { type = ty; }) { n = v; };
      in
      {
        expr = {
          attrsOfEmpty = at (t.attrsOf inner) { };
          attrsOfDefault = arm (mkOption {
            type = t.attrsOf inner;
            default = { };
          }) { };
          attrsOf = at (t.attrsOf inner) { a.known = "k"; };
          listOf = at (t.listOf inner) [ { known = "k"; } ];
          nullOr = at (t.nullOr inner) { known = "k"; };
        };
        expected = {
          attrsOfEmpty = true;
          attrsOfDefault = true;
          attrsOf = true;
          listOf = true;
          nullOr = true;
        };
      };
    # THE SAME REUSED LEAF UNDER A `freeformType`, and AT A NON-EMPTY `prefix`. The reused leaf passes
    # the prior report's records at and below its absolute location through unchanged, since both are
    # in the absolute frame. Under a freeformType the finding is reported (never absorbed, so `nest`
    # keeps its type's merge) and `.config` is byte-identical to cold. At `prefix = [ "sub" ]` the
    # warm report must equal the cold one AND read `sub.nest.z` once: agreement alone is not the
    # discriminator, since a warm reader that inverts a doubled cold frame agrees with it.
    # At `prefix = [ "sub" ]` the warm `.config` is byte-identical to cold as well: the value splice
    # reads the prior `config` at the leaf's relative location, the frame that `config` is rooted in
    # (`test-reused-leaf-under-a-prefix-reads-the-prior-value`, below).
    test-reused-module-tree-leaf-reports-its-finding-under-freeform-and-prefix =
      let
        inner =
          (evalModuleTree { check = false; } [
            {
              options.a = mkOption { type = t.str; };
              options.id_hash = mkOption {
                type = t.str;
                default = "nest:0";
              };
            }
          ]).type;
        def = {
          _file = "C";
          config.nest = {
            a = "declared";
            z = "dropped";
          };
        };
        edited = [
          {
            options.other = mkOption { type = t.str; };
            config.other = "o";
          }
        ];
        ffBase = [
          {
            config._module.freeformType = t.lazyAttrsOf t.anything;
            options.nest = mkOption { type = inner; };
          }
          def
        ];
        pfxBase = [
          { options.nest = mkOption { type = inner; }; }
          (
            def
            // {
              config = def.config // {
                orphan = "o";
              };
            }
          )
        ];
        lax =
          extra: mods:
          evalRequest (
            {
              check = false;
              modules = mods;
            }
            // extra
          );
        warmOver =
          extra: base:
          lax (
            extra
            // {
              warmFrom = lax extra base;
              editedModules = edited;
            }
          ) (base ++ edited);
        ffW = warmOver { } ffBase;
        ffC = lax { } (ffBase ++ edited);
        pW = warmOver { prefix = [ "sub" ]; } pfxBase;
        pC = lax { prefix = [ "sub" ]; } (pfxBase ++ edited);
      in
      {
        expr = {
          ffNestReused = builtins.elem "nest" ffW.warmDecision.reused;
          ffReport = map (u: u.path) ffW.undeclared;
          ffNestKeys = builtins.attrNames ffW.config.nest;
          ffAgreesWithCold = ffW.undeclared == ffC.undeclared;
          ffConfigByte = jsonEq ffW.config ffC.config;
          prefixNestReused = builtins.elem "nest" pW.warmDecision.reused;
          prefixReport = map (u: u.path) pW.undeclared;
          prefixAgreesWithCold = pW.undeclared == pC.undeclared;
          prefixConfigByte = jsonEq pW.config pC.config;
        };
        expected = {
          ffNestReused = true;
          ffReport = [
            [
              "nest"
              "z"
            ]
          ];
          ffNestKeys = [
            "a"
            "id_hash"
          ];
          ffAgreesWithCold = true;
          ffConfigByte = true;
          prefixNestReused = true;
          prefixReport = [
            [
              "sub"
              "orphan"
            ]
            [
              "sub"
              "nest"
              "z"
            ]
          ];
          prefixAgreesWithCold = true;
          prefixConfigByte = true;
        };
      };
    # A REUSED LEAF AT A NON-EMPTY `prefix` IS DECIDED AND READ IN THE PRIOR RESULT'S OWN FRAME.
    # `config`, `provenance` and the footprint `isClean` decides over are all rooted at `[ ]` whatever
    # the `prefix`, so the warm leaf asks and splices at its RELATIVE location. The ABSOLUTE one
    # (`prefix ++ loc`) names nothing in any of them: the value read aborts, and `isClean` admits
    # every leaf, including one the edit contributes to (`ls`, which must re-merge, not keep `[ "a" ]`).
    # Reuse is asserted, not only agreement: a leaf that silently re-merged would agree with cold too.
    # One and two prefix levels, one reused leaf nested a group deep.
    test-reused-leaf-under-a-prefix-reads-the-prior-value =
      let
        base = [
          {
            options.nest.x = mkOption { type = t.int; };
            options.top = mkOption { type = t.str; };
            options.ls = mkOption { type = t.listOf t.str; };
          }
          {
            _file = "B";
            config.nest.x = 1;
            config.top = "t";
            config.ls = [ "a" ];
          }
        ];
        # The edit only contributes to a leaf the prior result already holds, so a mis-framed
        # `isClean` does not abort: it reads the stale `[ "a" ]` silently.
        edited = [ { config.ls = [ "b" ]; } ];
        at =
          prefix:
          let
            w = evalModuleTree {
              prefix = prefix;
              warmFrom = evalModuleTree { prefix = prefix; } base;
              editedModules = edited;
            } (base ++ edited);
            c = evalModuleTree { prefix = prefix; } (base ++ edited);
          in
          {
            inherit (w.warmDecision) mode reused;
            ls = w.config.ls;
            configByte = jsonEq w.config c.config;
            provByte = jsonEq w.provenance c.provenance;
          };
        want = {
          mode = "warm";
          reused = [
            "nest.x"
            "top"
          ];
          ls = [
            "b"
            "a"
          ];
          configByte = true;
          provByte = true;
        };
      in
      {
        expr = {
          one = at [ "sub" ];
          two = at [
            "sub"
            "deep"
          ];
        };
        expected = {
          one = want;
          two = want;
        };
      };
  };
}
