{ genMerge, nixpkgsLib }:
let
  gm = genMerge;
  inherit (gm) evalModuleTree;
  inherit (gm) mkOption;
  inherit (gm) mkForce;
  t = gm.types;
  # ── the byte oracle (design spec §6 / the standing A2 tooth) ─────────────────────────────────────
  # `warmOf base edited` = re-eval of `base ++ edited` warm-started from cold(`base`), with `edited` the
  # appended list. `coldOf` is the reference. The tooth: warm result toJSON == cold result toJSON on
  # VALUES and PROVENANCE (toJSON drops nothing here — the fixtures are function-free data).
  coldOf = mods: evalModuleTree { } mods;
  warmOf =
    base: edited:
    evalModuleTree {
      warmFrom = coldOf base;
      editedModules = edited;
    } (base ++ edited);
  jsonEq = a: b: builtins.toJSON a == builtins.toJSON b;
  byteOracle =
    base: edited:
    let
      w = warmOf base edited;
      c = coldOf (base ++ edited);
    in
    jsonEq w.config c.config && jsonEq w.provenance c.provenance;
  # ══ region 2 fixtures — a warm re-compose that MOVES a minted identity ═════════════════════════
  #
  # gen-schema is not an input here and cannot be: it depends on this library. So the identity SHAPE
  # is reproduced rather than imported — `id_hash` is `"<kind>:<digest>"` over the declared,
  # non-internal `str` options, reflected from inside the fixpoint exactly the way the real stamp did
  # before its key set closed. The shape is all this engine ever sees of an identity, and it is the
  # whole of what the predicate reads.
  idOf =
    kind:
    (
      { config, options, ... }:
      {
        options.id_hash = mkOption { type = t.str; };
        config.id_hash =
          let
            # BOTH spellings, for the reason the real predicate carries both: gen-types names a
            # string "string" and nixpkgs `lib.types` names the same primitive "str". A fixture
            # matching only one of them selects NOTHING here, and an identity over no keys is a
            # CONSTANT — every arm agrees, the refusal correctly finds nothing moved, and the cell
            # reads green while measuring an engine that was never exercised.
            keys = builtins.filter (
              k:
              k != "id_hash"
              && builtins.elem (options.${k}.type.name or "") [
                "str"
                "string"
              ]
              && !(options.${k}.internal or false)
            ) (builtins.attrNames options);
          in
          "${kind}:" + builtins.hashString "sha256" (builtins.toJSON (map (k: config.${k}) keys));
      }
    );
  # FLAT — the instance IS the config root, so its `id_hash` is a declared leaf of this very tree and
  # a declaration-path predicate could in principle see it. This is the arm that shape reaches.
  flatBase = [
    (idOf "host")
    {
      options.name = mkOption { type = t.str; };
      options.role = mkOption { type = t.str; };
    }
    {
      _file = "flat-base";
      config.name = "igloo";
      config.role = "web";
    }
  ];
  # The two arms differ in ONE token. Both are decl-side contributions and both make the base module
  # dirty; only the first is an identity key, which is the whole discrimination.
  plantLive = [
    {
      _file = "plant";
      options.grommet = mkOption {
        type = t.str;
        default = "plain";
      };
    }
  ];
  # REGISTRY — the instances live BELOW a declared leaf. `declLeafEntries` stops at `isOptLeaf`, so
  # `options.hosts` is the leaf and no instance's `id_hash` is a path in `allOptions` at all. This is
  # the arm a declaration-path predicate cannot serve, and the reason the fact is a per-instance map.
  hostSub = t.submodule {
    imports = [
      (idOf "thimble")
      {
        options.spool = mkOption {
          type = t.str;
          default = "";
        };
        # NOT an identity key — an `int`, so it is a field an edit can move without moving anything
        # minted. It is what the arming arm edits.
        options.tally = mkOption {
          type = t.int;
          default = 0;
        };
      }
    ];
  };
  # ★ THE SELF-REFERENTIAL VALUE, AND IT IS AN ORDINARY ONE. `drv.out == drv` holds for a
  # single-output derivation, so EVERY derivation is a cyclic attrset — which makes a real
  # `derivation { … }` the honest fixture for the class and a hand-built cycle the dishonest one (a
  # hand-built cycle is passed by a construction that only handles hand-built cycles). It sits at a
  # `raw` leaf, which is where the type vocabulary says the descent STOPS, and every region-2 cell
  # below forces the warm `config` it is part of — so a construction that explores the CONFIG instead
  # of the declaration stratum diverges here (`stack overflow; max-call-depth exceeded`, uncontained
  # by `tryEval`) rather than passing unobserved.
  #
  # `system` IS A LITERAL, and that is forced rather than stylistic: nix-unit evaluates purely, so
  # `builtins.currentSystem` gives `attribute 'currentSystem' missing` — a plausible-looking red that
  # measures a broken fixture instead of the engine.
  stash = derivation {
    name = "warm-stash";
    system = "x86_64-linux";
    builder = "/bin/sh";
  };
  regBase = [
    {
      options.hosts = mkOption {
        type = t.attrsOf hostSub;
        default = { };
      };
      options.stash = mkOption { type = t.raw; };
    }
    {
      _file = "reg-base";
      config.hosts.pewter.spool = "silk";
      config.hosts.damask.spool = "linen";
      config.stash = stash;
    }
  ];
  regMoves = [
    {
      _file = "reg-edit";
      config.hosts.pewter.spool = mkForce "satin";
    }
  ];
  # ══ region 2 fixtures — A WRAPPER THAT ADDS NO PATH LEVEL ══════════════════════════════════════
  #
  # `nullOr` carries an element but declares it at its OWN location, so an instance sitting in one is
  # at `h`, not at `h.<key>`. The walk asks the type where it declares its element; iterating the
  # instance's own keys as entries would read `.id_hash` off a string, an abort `tryEval` does not
  # contain. nixpkgs' `nullOr`, `uniq` and `unique` are the foreign members of the same class.
  wrapped = ty: [
    { options.h = mkOption { type = ty; }; }
    {
      _file = "wrap-base";
      config.h.spool = "silk";
    }
  ];
  wrappedMoves = [
    {
      _file = "wrap-edit";
      config.h.spool = mkForce "satin";
    }
  ];
  # nixpkgs' own submodule, declaring `id_hash` through nixpkgs' options, so the foreign wrappers
  # hold a foreign instance.
  npSub = nixpkgsLib.types.submodule npIdMod;
  npIdMod =
    { config, ... }:
    {
      options.id_hash = nixpkgsLib.mkOption { type = nixpkgsLib.types.str; };
      options.spool = nixpkgsLib.mkOption {
        type = nixpkgsLib.types.str;
        default = "";
      };
      config.id_hash = "thimble:" + builtins.hashString "sha256" config.spool;
    };
  # ══ FIXTURES — WHERE A FOREIGN MODULE SET SITS ═══════════════════════════════════════════
  #
  # `getSubModules` says which module set a type is built from, never where its instances sit. The
  # walk reads the placement off the `loc` the foreign protocol stamps on the options `getSubOptions`
  # hands back. `anchored` puts a minted instance in the BASE (`reel.a`), so the prior map is
  # non-empty and the NEXT walk is forced (gen-memo's `movedIdentities` reads the next map only under
  # a prior key); `h` is the position under test. A row is `{ hold; move; }`, each a warm/cold pair
  # read through `view` under `tryEval`: `hold` edits an unrelated option, `move` replaces `h`.
  anchor = [
    { options.reel = mkOption { type = t.attrsOf hostSub; }; }
    {
      _file = "anchor";
      config.reel.a.spool = "anchor";
    }
  ];
  anchored =
    ty: v:
    anchor
    ++ [
      { options.h = mkOption { type = ty; }; }
      {
        _file = "place-base";
        config.h = v;
      }
    ];
  placeOther = [
    {
      _file = "o";
      options.other = mkOption { type = t.str; };
      config.other = "o";
    }
  ];
  strip = ty: ty // { nestedTypes = { }; };
  silk.spool = "silk";
  satin.spool = "satin";
  deferredStatic = nixpkgsLib.types.deferredModuleWith { staticModules = [ npIdMod ]; };
  # ══ FIXTURES — A `getSubOptions` THAT REACHES NO FUNCTION ═══════════════════════════════
  #
  # A functor set returning 5 (gen-prelude `applicability` verdict `false`) on a raw nixpkgs record. nixpkgs'
  # value path never calls the field: its declaration merge holds the record's rebuild over its own module set,
  # and the warm walk reads that rebuild (`interface.importedWalkDeclares`). X2 is the record as gen `attrsOf`'s
  # element (`edAt`), X4 the record at the position (the module-set arm). Every RED below was driven by a planted
  # mutant of `importedWalkDeclares` in a scratch tree: K-blind (verdict `false` read
  # blind) reds the `elem`/`mod` move arms, their refusal-text cells and the `chain31`/`chain32`/`attrTag` rows;
  # K-null (the rebuild at verdict `null`) reds `chain33Blind`; K-copy (no `substructure` test) reds `stated`;
  # K-wrap (the module set handed unlocated) reds `attrTag`; K-label (the modules labelled other than nixpkgs'
  # `<unknown-file>`) reds `declaredAt`; K-rebuild (no test on the rebuilt value) and K-field (the rebuild at
  # `importedSubstructure`'s field) red the `testsError.warm` cells that name them.
  f5 = {
    __functor = _: 5;
  };
  mkChain = k: base: if k == 0 then base else { __functor = _: mkChain (k - 1) base; };
  overSub = g: npSub // { getSubOptions = g; };
  overMod = g: strip (nixpkgsLib.types.nullOr npSub) // { getSubOptions = g; };
in
{
  inherit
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
}
