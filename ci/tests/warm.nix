# Warm re-eval path (design spec §§1-4) — the opt-in memoized-override eval.
#
# TWO layers, TWO commits:
#   • 2a (this file's first block) — the pure DECISION layer (`warmDecide` + `collectModules`), reached
#     through the internal `genMergeCore` seam (the classify-suite precedent): footprint contents, the
#     coarse freeform-reuse flag (both conditions), the edited-entry disabledModules refusal, and the EDITED-tail
#     identity (the engine flattens `editedModules` itself; tail-k of the full flatten == the edited
#     flatten, imports included). No splicing yet — these assert the decision, not the merge.
#   • 2b (the byte-oracle block) — `evalModuleTree { warmFrom; editedModules; }` splice execution: warm
#     result toJSON == cold result toJSON on VALUES and PROVENANCE, across registry reuse, decl-side
#     dirtiness, the three freeform scenarios, the group-splice hazard, the two adversarial markers,
#     disabledModules fallback, and chained warm.
{
  evalRequest,
  genMerge,
  genMergeCore,
  interface,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  inherit (gm)
    evalModuleTree
    pureModule
    mkOption
    mkForce
    ;
  inherit (genMergeCore)
    warmDecide
    moduleClosure
    ;
  t = gm.types;

  # A hand-built merged decl tree for the `warmDecide` unit fixtures (isOptLeaf leaves at a/b/c/d).
  opt = mkOption { type = t.int; };
  allOptions4 = {
    a = opt;
    b = opt;
    c = opt;
    d = opt;
  };

  # ── flat-entry constructors (the `moduleClosure` entry fields `warmDecide` reads { _file; content; srcClass }) ──
  clean = file: content: {
    _file = file;
    inherit content;
    srcClass = "attrset";
  };
  markedPure = file: content: {
    _file = file;
    inherit content;
    srcClass = "marked-pure";
  };
  dirty = file: content: {
    _file = file;
    inherit content;
    srcClass = "dirty";
  };

  # identity callM — the `warmDecide`/`moduleClosure` fixtures are all plain attrset modules.
  idCallM = m: m;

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
  # value (owner-ruled 2026-09-25 on den-hoag-72izy, reversing den-hoag-9iobq's rule 1, under which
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

  # ══ drxbc fixtures — WHERE A FOREIGN MODULE SET SITS ═══════════════════════════════════════════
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
  strip = ty: ty // { nestedTypes = { }; };
  silk.spool = "silk";
  satin.spool = "satin";
  # the value a `deferredModuleWith` holds is a MODULE, whose `imports` holds `npIdMod`, a function
  # with no JSON form: compared by its count
  deferredView = c: c // { h = builtins.length c.h.imports; };
  deferredStatic = nixpkgsLib.types.deferredModuleWith { staticModules = [ npIdMod ]; };
  # a `getSubOptions` that is a functor set, not a lambda: callable, as nixpkgs' own reader calls it
  functorSub = npSub // {
    getSubOptions = {
      __functor = _self: prefix: npSub.getSubOptions prefix;
    };
  };

  # ══ 2b0bx fixtures — A `getSubOptions` THAT REACHES NO FUNCTION ═══════════════════════════════
  #
  # A functor set returning 5 (gen-prelude `applicability` verdict `false`) on a raw nixpkgs record. nixpkgs'
  # value path never calls the field: its declaration merge holds the record's rebuild over its own module set,
  # and the warm walk reads that rebuild (`interface.importedWalkDeclares`). X2 is the record as gen `attrsOf`'s
  # element (`edAt`), X4 the record at the position (the module-set arm). Every RED below was driven by a planted
  # mutant of `importedWalkDeclares` in a scratch tree (den-hoag-2b0bx SR build): K-blind (verdict `false` read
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
  movedAt = at: {
    type = "ThrownError";
    msg = "^gen-memo\\.identitiesHeld: minted identity moved on a warm re-compose at '${at}' \\(kind 'thimble', was 'thimble:${builtins.hashString "sha256" "silk"}', now 'thimble:${builtins.hashString "sha256" "satin"}', re-merged declarations: h, 1 instance\\(s\\) moved\\)$";
  };
  notAFunction = {
    type = "TypeError";
    msg = "attempt to call something which is not a function but an integer";
  };
in
{
  flake.tests.warm = {
    # ══ 2a — DECISION LAYER ═══════════════════════════════════════════════════════════════════════

    # Footprint: a dirty DEF (config.c) and a dirty DECL (options.d) each add their leaf; clean modules
    # (a, b) add nothing. Reasons distinguish def from decl, tagged with the originating file.
    test-footprint-dirty-def-and-decl = {
      expr =
        (warmDecide {
          flat = [
            (clean "clean-a" {
              options.a = opt;
              config.a = 1;
            })
            (clean "clean-b" { config.b = 2; })
            (dirty "dirty-c" { config.c = 3; })
            (dirty "dirty-d" { options.d = opt; })
          ];
          editedCount = 0;
          allOptions = allOptions4;
        }).footprint;
      expected = [
        {
          path = [ "c" ];
          reason = "dirty-def dirty-c";
        }
        {
          path = [ "d" ];
          reason = "dirty-decl dirty-d";
        }
      ];
    };

    # The clean/dirty/edited partition (module file lists) + the EDITED tail: the last `editedCount`
    # entries are EDITED regardless of srcClass (an edited attrset is still edited), and a marked-pure
    # non-edited entry is CLEAN.
    test-module-partition-and-edited-tail = {
      expr =
        (warmDecide {
          flat = [
            (clean "clean-a" { config.a = 1; })
            (markedPure "pure-b" { config.b = 2; })
            (dirty "dirty-c" { config.c = 3; })
            (clean "edited-d" { config.d = 4; })
          ];
          editedCount = 1;
          allOptions = allOptions4;
        }).modules;
      expected = {
        clean = [
          "clean-a"
          "pure-b"
        ];
        dirty = [ "dirty-c" ];
        edited = [ "edited-d" ];
      };
    };

    # An EDITED entry's footprint uses the "edited-def" reason for BOTH its decls and its defs.
    test-edited-entry-footprint = {
      expr =
        (warmDecide {
          flat = [
            (clean "clean-a" { config.a = 1; })
            (clean "edited-c" { config.c = 3; })
          ];
          editedCount = 1;
          allOptions = allOptions4;
        }).footprint;
      expected = [
        {
          path = [ "c" ];
          reason = "edited-def";
        }
      ];
    };

    # Freeform flag (a): a CLEAN-only freeform contributor leaves reuse ON (clean freeform is byte-
    # identical); a DIRTY freeform contributor (undeclared `extra`) flips it OFF.
    test-freeform-clean-only-reuses = {
      expr =
        (warmDecide {
          flat = [
            (clean "clean-a" { config.a = 1; })
            (clean "clean-free" { config.extra = 9; })
          ];
          editedCount = 0;
          allOptions.a = opt;
        }).reuseAllFreeform;
      expected = true;
    };
    test-freeform-dirty-contributor-remerges = {
      expr =
        (warmDecide {
          flat = [
            (clean "clean-a" { config.a = 1; })
            (dirty "dirty-free" { config.extra = 9; })
          ];
          editedCount = 0;
          allOptions.a = opt;
        }).reuseAllFreeform;
      expected = false;
    };

    # Freeform flag (b): an EDITED freeformType candidate at EITHER site (top-level `freeformType` or
    # `_module.freeformType`) flips reuse OFF even with NO freeform def contribution.
    test-freeform-edited-toplevel-freeformtype = {
      expr =
        (warmDecide {
          flat = [
            (clean "clean-a" { config.a = 1; })
            (clean "edited-ff" { freeformType = t.lazyAttrsOf t.str; })
          ];
          editedCount = 1;
          allOptions.a = opt;
        }).reuseAllFreeform;
      expected = false;
    };
    test-freeform-edited-module-freeformtype = {
      expr =
        (warmDecide {
          flat = [
            (clean "clean-a" { config.a = 1; })
            (clean "edited-ffm" { _module.freeformType = t.lazyAttrsOf t.str; })
          ];
          editedCount = 1;
          allOptions.a = opt;
        }).reuseAllFreeform;
      expected = false;
    };

    # disabledModules on an EDITED entry ⇒ refuse warm (cold fallback). `warmDecide` reads the edited
    # entries only, so a base entry's list does not set the flag; an evaluation that removes anything,
    # base or edit, is declined before `warmDecide` is consulted (`removal.removes`, the
    # `test-disabled-modules-*-takes-the-cold-fallback` cells).
    test-disabled-modules-edited-refuses = {
      expr =
        (warmDecide {
          flat = [
            (clean "clean-a" { config.a = 1; })
            (clean "edited-dis" {
              disabledModules = [ "x" ];
              config.a = 1;
            })
          ];
          editedCount = 1;
          allOptions.a = opt;
        }).disabledRefusal;
      expected = true;
    };
    test-disabled-modules-nonedited-does-not-refuse = {
      expr =
        (warmDecide {
          flat = [
            (clean "base-dis" {
              disabledModules = [ "x" ];
              config.a = 1;
            })
            (clean "edited-b" { config.b = 2; })
          ];
          editedCount = 1;
          allOptions = allOptions4;
        }).disabledRefusal;
      expected = false;
    };

    # EDITED entries by ORIGIN: the module closure is breadth-first (den-hoag-470xp), so an appended
    # module's imports follow the whole level before them and are NOT a tail of the full closure; the
    # engine takes the edited entries as the closure of the edited roots instead. Re-pinned from the
    # depth-first flatten, which read `[ "base1" "imp" "edit" ]` and `[ "imp" "edit" ]`.
    test-edited-tail-identity-with-imports = {
      expr =
        let
          imp = {
            _file = "imp";
            config.b = 2;
          };
          base = [
            {
              _file = "base1";
              config.a = 1;
            }
          ];
          edited = [
            {
              _file = "edit";
              imports = [ imp ];
              config.c = 3;
            }
          ];
          files = ms: map (e: e._file) (moduleClosure { } idCallM null ms);
        in
        {
          full = files (base ++ edited);
          editedFlat = files edited;
        };
      expected = {
        full = [
          "base1"
          "edit"
          "imp"
        ];
        editedFlat = [
          "edit"
          "imp"
        ];
      };
    };

    # ══ 2b — SPLICE EXECUTION + the byte oracle ═══════════════════════════════════════════════════

    # 1 — registry reuse: clean data modules (a, b) + a dirty module (reads config.a, defines c) + a
    # 1-module edit (forces a). Reusable locs (b) splice BYTE-equal; the dirty (c) and edited (a) locs
    # re-merge; the WHOLE result == cold. The decision proves the split actually happened (not a vacuous
    # cold-equal): b reused, a/c re-merged with their reasons.
    test-registry-reuse-whole-result-and-decision =
      let
        base = [
          {
            options.a = mkOption { type = t.str; };
            options.b = mkOption { type = t.str; };
            options.c = mkOption { type = t.str; };
          }
          {
            _file = "ca";
            a = "av";
          }
          {
            _file = "cb";
            b = "bv";
          }
          (
            { config, ... }:
            {
              _file = "dirty";
              c = "c-${config.a}";
            }
          )
        ];
        edited = [
          {
            _file = "edit";
            a = mkForce "ea";
          }
        ];
        w = warmOf base edited;
      in
      {
        expr = {
          byte = byteOracle base edited;
          reused = w.warmDecision.reused;
          remergedA = w.warmDecision.remerged.a or null;
          remergedC = w.warmDecision.remerged.c or null;
          mode = w.warmDecision.mode;
        };
        expected = {
          byte = true;
          reused = [ "b" ];
          remergedA = "edited-def";
          remergedC = "dirty-def dirty";
          mode = "warm";
        };
      };

    # `inert` — the cheap "admitted warm, reuses nothing" verdict. A function-headed base is admitted
    # warm (`mode` is admission) yet every function module is dirty, so nothing is spliced; `inert`
    # must say so. The attrset and `pureModule` bases carry the same options and DO reuse `bobbin`,
    # so `inert` must stay false there — and `reused` is read beside it on every arm, so the cell
    # pins the implication (`inert` ⇒ `reused == [ ]`) against the spine-forcing field it summarises.
    test-inert-says-a-function-base-reuses-nothing =
      let
        opts = {
          options.spool = mkOption {
            type = t.int;
            default = 1;
          };
          options.bobbin = mkOption {
            type = t.int;
            default = 7;
          };
        };
        edited = [ { config.spool = 2; } ];
        read =
          base:
          let
            d = (warmOf base edited).warmDecision;
          in
          {
            inherit (d) mode inert reused;
          };
      in
      {
        expr = {
          functionBase = read [ (_: opts) ];
          attrsetBase = read [ opts ];
          pureBase = read [ (pureModule (_: opts)) ];
          cold = (coldOf [ (_: opts) ]).warmDecision.inert;
        };
        expected = {
          functionBase = {
            mode = "warm";
            inert = true;
            reused = [ ];
          };
          attrsetBase = {
            mode = "warm";
            inert = false;
            reused = [ "bobbin" ];
          };
          pureBase = {
            mode = "warm";
            inert = false;
            reused = [ "bobbin" ];
          };
          cold = false;
        };
      };

    # `inert` forces classification only, never the loc partition. The dirty module's `config` throws
    # when walked; `reused` walks it (the live control: it must throw on this fixture) and `inert`
    # must read without touching it.
    test-inert-forces-no-leaf-walk =
      let
        w =
          warmOf
            [
              (_: {
                options.spool = mkOption {
                  type = t.int;
                  default = 1;
                };
              })
              (_: { config = throw "gen-merge test: the loc partition was walked"; })
            ]
            [ { config.spool = 2; } ];
        reads = e: (builtins.tryEval (builtins.deepSeq e e)).success;
      in
      {
        expr = {
          # Guarded so an eager `inert` reddens this cell instead of aborting the suite.
          inert = if reads w.warmDecision.inert then w.warmDecision.inert else "threw";
          reusedWalks = !(reads w.warmDecision.reused);
        };
        expected = {
          inert = true;
          reusedWalks = true;
        };
      };

    # 2 — decl-side dirtiness: a dirty module DECLARES an option (b); its loc lands in the footprint and
    # re-merges (reason "dirty-decl <file>"), even though its value is unchanged. A clean leaf (c) still
    # reuses. Whole result == cold.
    test-decl-side-dirtiness =
      let
        base = [
          {
            options.a = mkOption { type = t.str; };
            options.c = mkOption { type = t.str; };
          }
          {
            _file = "ca";
            a = "av";
            c = "cv";
          }
          (
            { config, ... }:
            {
              _file = "dirty-decl";
              options.b = mkOption {
                type = t.str;
                default = "bd";
              };
            }
          )
        ];
        edited = [
          {
            _file = "edit";
            a = mkForce "ea";
          }
        ];
        w = warmOf base edited;
      in
      {
        expr = {
          byte = byteOracle base edited;
          remergedB = w.warmDecision.remerged.b or null;
          reusedC = builtins.elem "c" w.warmDecision.reused;
        };
        expected = {
          byte = true;
          remergedB = "dirty-decl dirty-decl";
          reusedC = true;
        };
      };

    # 3 — freeform, three scenarios, each == cold:
    #   (a) clean-only freeform reuses the whole prev layer (edit touches a declared leaf only);
    #   (b) an EDITED module contributes a NEW freeform key ⇒ ALL freeform re-merges (teeth: reusing prev
    #       would DROP the new key);
    #   (c) an EDITED freeformType at EITHER site ⇒ ALL freeform re-merges (the flag is soundness-forced).
    test-freeform-clean-only-reuses-byte =
      let
        base = [
          {
            freeformType = t.lazyAttrsOf t.str;
            options.a = mkOption { type = t.str; };
          }
          {
            _file = "ca";
            a = "av";
            extra = "ev";
          }
        ];
        edited = [
          {
            _file = "edit";
            a = mkForce "ea";
          }
        ];
      in
      {
        expr = byteOracle base edited;
        expected = true;
      };
    test-freeform-edited-new-key-remerges-byte =
      let
        base = [
          {
            freeformType = t.lazyAttrsOf t.str;
            options.a = mkOption { type = t.str; };
          }
          {
            _file = "ca";
            a = "av";
            extra1 = "e1";
          }
        ];
        edited = [
          {
            _file = "edit-free";
            extra2 = "e2";
          }
        ];
        w = warmOf base edited;
      in
      {
        expr = {
          byte = byteOracle base edited;
          # teeth: the new freeform key IS present (freeform was re-merged, not stale-reused)
          hasNewKey = w.config.extra2 or null;
        };
        expected = {
          byte = true;
          hasNewKey = "e2";
        };
      };
    test-freeform-edited-toplevel-freeformtype-remerges-byte =
      let
        base = [
          {
            config._module.freeformType = t.lazyAttrsOf t.str;
            options.a = mkOption { type = t.str; };
          }
          {
            _file = "ca";
            a = "av";
            extra = "ev";
          }
        ];
        # `mkForce`, matching the `_module`-side twin below. The subject here is warm re-merge BYTE
        # IDENTITY, so the edit has to REPLACE the base freeformType rather than compete with it:
        # `lazyAttrsOf anything` and `lazyAttrsOf str` do not merge, and at equal priority the pair
        # is a conflict, not an edit. It used to be written bare and leaned on the freeform plane's
        # last-wins selection to do the replacing — which is the defect `den-hoag-5r1a7` removed, so
        # the intent is now stated in the fixture instead of being supplied by the engine. The old
        # shape is still asserted, as a refusal, by the cell below.
        edited = [
          {
            _file = "edit-fft";
            freeformType = mkForce (t.lazyAttrsOf t.anything);
          }
        ];
      in
      {
        expr = byteOracle base edited;
        expected = true;
      };
    test-freeform-edited-module-freeformtype-remerges-byte =
      let
        base = [
          {
            freeformType = t.lazyAttrsOf t.str;
            options.a = mkOption { type = t.str; };
          }
          {
            _file = "ca";
            a = "av";
            extra = "ev";
          }
        ];
        edited = [
          {
            _file = "edit-ffm";
            _module.freeformType = mkForce (t.lazyAttrsOf t.anything);
          }
        ];
      in
      {
        expr = byteOracle base edited;
        expected = true;
      };

    # 4 — group-splice hazard: a declared UNTYPED group (grp, holding ONLY the declared leaf grp.x), and
    # the edit INTRODUCES a freeform key nested under it (grp.free), globally re-merging freeform. Prev
    # has NO grp.free, so a WHOLE-GROUP splice of `grp` would pin prev's `{ x = "xv"; }` and DROP the new
    # grp.free entirely. Leaf-granularity splicing (grp.x only) + freeform re-merge yields both — warm ==
    # cold, with the new freeform descendant present. This is the fixture the leaf-granularity rule exists
    # for (spec §2).
    test-group-splice-hazard =
      let
        base = [
          {
            options.grp.x = mkOption { type = t.str; };
            freeformType = t.lazyAttrsOf t.anything;
          }
          {
            _file = "cg";
            grp.x = "xv";
          }
        ];
        edited = [
          {
            _file = "edit";
            grp.free = "fnew";
          }
        ];
        w = warmOf base edited;
      in
      {
        expr = {
          byte = byteOracle base edited;
          freshFree = w.config.grp.free; # present via freeform re-merge (a whole-group splice DROPS it)
          reusedX = w.config.grp.x; # "xv" (leaf-spliced)
        };
        expected = {
          byte = true;
          freshFree = "fnew";
          reusedX = "xv";
        };
      };

    # 5a — adversarial SAFE: an UNMARKED `@`-capture module reads config.a and defines b; it is DIRTY by
    # default, so b re-merges and sees the edited config.a. warm == cold (the whole point of
    # dirty-by-default: an unmarked config reader is never stale-reused).
    test-adversarial-unmarked-capture-safe =
      let
        base = [
          {
            options.a = mkOption { type = t.str; };
            options.b = mkOption { type = t.str; };
          }
          {
            _file = "ca";
            a = "av";
          }
          (
            args@{ config, ... }:
            {
              _file = "capture";
              b = "b-${config.a}";
            }
          )
        ];
        edited = [
          {
            _file = "edit";
            a = mkForce "ea";
          }
        ];
        w = warmOf base edited;
      in
      {
        expr = {
          byte = byteOracle base edited;
          b = w.config.b; # "b-ea" (re-merged against the edited config.a)
        };
        expected = {
          byte = true;
          b = "b-ea";
        };
      };

    # 5b — adversarial LYING marker (pins the DOCUMENTED failure mode, spec §5): a `pureModule`-marked
    # module that LIES — it `@`-captures config and reads config.a, violating the contract. It classifies
    # CLEAN, so its leaf (b) is stale-spliced from prev. The edit changes config.a, so warm.b ("b-av",
    # stale) DIVERGES from cold.b ("b-ea"). The divergence is asserted VISIBLE so the docs' warning stays
    # true — a lying marker is an author bug the standing tooth catches, not a silent-forever hazard.
    test-adversarial-lying-marker-diverges-visibly =
      let
        base = [
          {
            options.a = mkOption { type = t.str; };
            options.b = mkOption { type = t.str; };
          }
          {
            _file = "ca";
            a = "av";
          }
          (pureModule (
            args@{ config, ... }:
            {
              _file = "liar";
              b = "b-${config.a}";
            }
          ))
        ];
        edited = [
          {
            _file = "edit";
            a = mkForce "ea";
          }
        ];
        w = warmOf base edited;
        c = coldOf (base ++ edited);
      in
      {
        expr = {
          warmB = w.config.b; # STALE — spliced from prev (config.a was "av")
          coldB = c.config.b; # FRESH — "b-ea"
          diverges = w.config.b != c.config.b;
        };
        expected = {
          warmB = "b-av";
          coldB = "b-ea";
          diverges = true;
        };
      };

    # 6 — disabledModules on an EDITED entry: the evaluation names a module to remove, so warm is
    # declined (cold fallback) with the reason stated, and the result is the cold evaluation's. The
    # trace once answered mode `cold` about an evaluation whose every value read refused; every read
    # here is a value.
    test-disabled-modules-edit-takes-the-cold-fallback =
      let
        base = [
          {
            options.a = mkOption { type = t.str; };
          }
          {
            _file = "ca";
            a = "av";
          }
        ];
        edited = [
          {
            _file = "edit-dis";
            disabledModules = [ "x" ];
            config.a = mkForce "ea";
          }
        ];
        w = warmOf base edited;
      in
      {
        expr = {
          config = w.config;
          cold = jsonEq w.config (coldOf (base ++ edited)).config;
          inherit (w.warmDecision) mode reason reused;
        };
        expected = {
          config.a = "ea";
          cold = true;
          mode = "cold";
          reason = "disabledModules names a module to remove (warm refused)";
          reused = [ ];
        };
      };
    # 6b — the removal in the BASE, the edit stating none: the base's removal moves which base nodes
    # exist, so warm is declined with the same reason, and the trace reads without refusing.
    test-disabled-modules-base-takes-the-cold-fallback =
      let
        base = [
          {
            options.a = mkOption {
              type = t.listOf t.str;
              default = [ ];
            };
          }
          {
            key = "B";
            a = [ "b" ];
          }
          {
            _file = "ca";
            a = [ "a" ];
          }
          { disabledModules = [ { key = "B"; } ]; }
        ];
        edited = [
          {
            _file = "edit";
            a = [ "e" ];
          }
        ];
        w = warmOf base edited;
      in
      {
        expr = {
          config = w.config;
          cold = jsonEq w.config (coldOf (base ++ edited)).config;
          inherit (w.warmDecision) mode reason;
          modules = builtins.length w.warmDecision.modules.edited;
        };
        expected = {
          config.a = [
            "e"
            "a"
          ];
          cold = true;
          mode = "cold";
          reason = "disabledModules names a module to remove (warm refused)";
          modules = 1;
        };
      };

    # 7 — chained warm: warmFrom = a WARM result, a second append. warm2 reuses warm1's own re-merged
    # locs; the whole result == cold of the twice-appended list.
    test-chained-warm =
      let
        base = [
          {
            options.a = mkOption { type = t.str; };
            options.b = mkOption { type = t.str; };
            options.c = mkOption {
              type = t.str;
              default = "cd";
            };
          }
          {
            _file = "ca";
            a = "av";
          }
          {
            _file = "cb";
            b = "bv";
          }
        ];
        edit1 = [
          {
            _file = "e1";
            b = mkForce "b1";
          }
        ];
        edit2 = [
          {
            _file = "e2";
            c = mkForce "c2";
          }
        ];
        warm1 = warmOf base edit1;
        warm2 = evalModuleTree {
          warmFrom = warm1;
          editedModules = edit2;
        } (base ++ edit1 ++ edit2);
        cold2 = coldOf (base ++ edit1 ++ edit2);
      in
      {
        expr = {
          config = jsonEq warm2.config cold2.config;
          provenance = jsonEq warm2.provenance cold2.provenance;
          # warm2 spliced a AND b from warm1 (b was warm1's own re-merge); only c re-merged.
          reused = warm2.warmDecision.reused;
        };
        expected = {
          config = true;
          provenance = true;
          reused = [
            "a"
            "b"
          ];
        };
      };

    # 8 — cold-path untouched: a plain eval (no warmFrom) reports mode=cold with an empty partition and
    # is byte-identical to itself (the 145 pre-warm tests running UNMODIFIED are the real gate; this
    # pins the always-present trace's cold shape).
    test-cold-path-trace-shape =
      let
        r = evalModuleTree { } [
          {
            options.a = mkOption { type = t.str; };
          }
          {
            _file = "m";
            a = "av";
          }
        ];
      in
      {
        expr = {
          mode = r.warmDecision.mode;
          reason = r.warmDecision.reason;
          reused = r.warmDecision.reused;
          remerged = r.warmDecision.remerged;
          config = r.config;
        };
        expected = {
          mode = "cold";
          reason = "no warmFrom (cold)";
          reused = [ ];
          remerged = { };
          config = {
            a = "av";
          };
        };
      };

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
    # ★ THE FIRST THREE ARE LOSSES, PINNED. Under den-hoag-9iobq's value-first rule 1 each was
    # REFUSED (`at*` was that row's own IN cell, `…-at-a-terminal-typed-position-refuses-by-name`,
    # re-stated here). The owner ruled the declaration decides (2026-09-25, den-hoag-72izy: "2, with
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
    # are not is instances THIS option tree minted, which is the domain `identityMapOf`'s own bound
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
    test-72izy-warm-config-read-forces-no-undeclared-identity =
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
            config.boom = throw "72izy: a leaf nobody read was forced";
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
          npUnique = served (np.unique { message = "72izy"; } npSub);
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
          __functor = _: throw "2b0bx: a functor body that throws";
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
    # not decide instance-hood by the value (ADR-0034, den-hoag-72izy), so the read the declaration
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
    # The warm identity walk (`identityMapOf`) passes this leaf on both configs: `inst` is a minted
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

  # THE OTHER HALF OF `test-freeform-edited-toplevel-freeformtype-remerges-byte`, AND THE ONLY WARM
  # CELL THAT STATES THIS. Both freeformType-edit cells above now `mkForce` their edit, so nothing on
  # the warm path would otherwise say what happens when a warm edit contributes a freeformType at the
  # SAME priority as the base's: the contributions compete, `lazyAttrsOf anything` and `lazyAttrsOf
  # str` do not merge, and the eval refuses by name. That is the shape the top-level cell used to
  # carry, where the freeform plane's last-wins selection silently discarded one of the two and the
  # byte oracle read `true` over a destroyed declaration (den-hoag-5r1a7). It was found by that cell
  # FLIPPING rather than by any oracle, which is why it is written down instead of left for the next
  # person to rediscover.
  #
  # The MESSAGE is asserted, not a bare throw: the reason names both element types, the file list
  # names both contributors, and `<unknown-file>` is the base module's `_file` fallback — it declares
  # none, which is exactly what an author hitting this needs told.
  #
  # ★ IT IS ON THE `testsError` PLANE THOUGH IT LIVES IN THIS FILE, and that is forced rather than
  # stylistic. `mkCi`'s `checks.default` asserter quantifies over `flake.tests` and evaluates every
  # cell's `expr` UNCONDITIONALLY, so a throwing `expr` CRASHES that gate instead of failing it —
  # measured here, not assumed: with this cell on `flake.tests.warm`, `nix flake check ./ci` died
  # carrying this refusal (exit 1), against exit 0 and "all checks passed!" on the same tree without
  # it. `ci/tests-error.nix`'s header states the same rule; the plane is the fix, the file is not.
  flake.testsError.warm = {
    test-freeform-edited-toplevel-freeformtype-at-equal-priority-refuses =
      let
        base = [
          {
            config._module.freeformType = t.lazyAttrsOf t.str;
            options.a = mkOption { type = t.str; };
          }
          {
            _file = "ca";
            a = "av";
            extra = "ev";
          }
        ];
        edited = [
          {
            _file = "edit-fft";
            freeformType = t.lazyAttrsOf t.anything;
          }
        ];
      in
      {
        expr = byteOracle base edited;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the freeform type is defined with types that do not merge \\(`lazyAttrsOf' over `anything' and `lazyAttrsOf' over `string', whose element types do not merge: `anything' and `string'\\); defined in edit-fft, <unknown-file>$";
        };
      };

    # ══ region 2 — THE REFUSAL, on both module shapes ═════════════════════════════════════════════
    #
    # A warm re-compose whose minted identity moved does not fall back to cold and does not populate
    # `reason`. Cold emits the SAME moved identity — the move is a property of the module set, not of
    # the reuse path — so there is no degraded arm that is correct and the plane throws instead.
    #
    # The MESSAGE is asserted rather than a bare throw, and each thing it names is load-bearing: the
    # COORDINATE is what the caller has to go look at, the KIND says which registry moved under it,
    # BOTH identities let a caller diff against whatever it pinned, and the re-merged declarations
    # are the contributing side in this engine's own vocabulary. A refusal that said only "an
    # identity moved" would send its reader back to a full diff of two configs.

    # FLAT — the moved instance is the config root, so its coordinate is the empty path.
    test-identity-move-on-a-flat-warm-recompose-refuses-by-name = {
      expr = (warmOf flatBase plantLive).config.id_hash;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-memo\\.identitiesHeld: minted identity moved on a warm re-compose at '' \\(kind 'host', was 'host:[0-9a-f]{64}', now 'host:[0-9a-f]{64}', re-merged declarations: .*, 1 instance\\(s\\) moved\\)";
      };
    };

    # REGISTRY — the moved instance is below a declared leaf, which is the shape `remerged` cannot
    # name. The coordinate is the instance's, and it is the one the arming arm above proves this
    # predicate does NOT produce for an edit that moves nothing minted.
    test-identity-move-on-a-registry-warm-recompose-refuses-by-name = {
      expr = (warmOf regBase regMoves).config.hosts.pewter.id_hash;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-memo\\.identitiesHeld: minted identity moved on a warm re-compose at 'hosts\\.pewter' \\(kind 'thimble', was 'thimble:[0-9a-f]{64}', now 'thimble:[0-9a-f]{64}', re-merged declarations: hosts, 1 instance\\(s\\) moved\\)";
      };
    };

    # NULLABLE — the instance sits AT the wrapper's own position, because `nullOr` adds no path level,
    # so the coordinate is `h` and not one of the instance's own keys. The hold arm is on
    # `flake.tests.warm` (`…-wrapper-without-a-path-level-holds-its-instance-in-place`).
    test-identity-move-in-a-nullable-refuses-by-name = {
      expr = (warmOf (wrapped (t.nullOr hostSub)) wrappedMoves).config.h.id_hash;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-memo\\.identitiesHeld: minted identity moved on a warm re-compose at 'h' \\(kind 'thimble', was 'thimble:[0-9a-f]{64}', now 'thimble:[0-9a-f]{64}', re-merged declarations: h, 1 instance\\(s\\) moved\\)";
      };
    };

    # A MODULE WHERE THE DECLARATION PLACES AN INSTANCE — the refusal's own words, on an unrelated
    # edit's warm `.config` read: the door and the option, what the declaration claims, and the shape
    # of the value that contradicts it. The pair is on `flake.tests.warm`
    # (`test-a-deferred-module-where-an-instance-is-declared-is-refused-warm`).
    test-a-deferred-module-where-an-instance-is-declared-refuses-by-name = {
      expr = (warmOf (anchored deferredStatic silk) placeOther).config.other;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: `evalModuleTree' at option `h': the warm identity walk reads the option as an instance \\(its declaration declares `id_hash'\\), and the value there is a set without `id_hash': the type declared there holds its module set somewhere its declaration does not say$";
      };
    };

    # A `getSubOptions` THAT REACHES NO FUNCTION: the moved identity is refused in the unmodified record's words,
    # at `h.p` as gen `attrsOf`'s element and at `h` at the position (the hold arms are on `flake.tests.warm`,
    # `test-a-getSubOptions-reaching-no-function-is-walked-through-the-rebuild`), each beside the unmodified record.
    test-a-getSubOptions-reaching-no-function-refuses-the-moved-element =
      let
        ed =
          (warmOf (anchored (t.attrsOf (overSub f5)) { p = silk; }) [
            {
              _file = "place-edit";
              config.h = mkForce { p = satin; };
            }
          ]).config;
      in
      {
        expr = builtins.deepSeq ed ed;
        expectedError = movedAt "h\\.p";
      };
    test-the-unmodified-element-refuses-the-moved-element =
      let
        ed =
          (warmOf (anchored (t.attrsOf npSub) { p = silk; }) [
            {
              _file = "place-edit";
              config.h = mkForce { p = satin; };
            }
          ]).config;
      in
      {
        expr = builtins.deepSeq ed ed;
        expectedError = movedAt "h\\.p";
      };
    test-a-getSubOptions-reaching-no-function-refuses-the-moved-instance =
      let
        ed =
          (warmOf (anchored (overMod f5) silk) [
            {
              _file = "place-edit";
              config.h = mkForce satin;
            }
          ]).config;
      in
      {
        expr = builtins.deepSeq ed ed;
        expectedError = movedAt "h";
      };
    test-the-unmodified-record-refuses-the-moved-instance =
      let
        ed =
          (warmOf (anchored (strip (nixpkgsLib.types.nullOr npSub)) silk) [
            {
              _file = "place-edit";
              config.h = mkForce satin;
            }
          ]).config;
      in
      {
        expr = builtins.deepSeq ed ed;
        expectedError = movedAt "h";
      };
    # A record whose rebuild states no callable declaration (`substSubModules` returning no type record) is not
    # read through it: the walk calls the record's own field and aborts, the class it read before. The container
    # states no module set (`getSubModules = null`), so no mount reads the element's rebuild and the walk alone
    # reaches it (K-rebuild reds it: the walk goes blind and serves; and K-field, whose field-level rebuild tests no
    # rebuilt value). nixpkgs never rebuilds at such a root and serves there: an open residue, not this read's.
    test-a-getSubOptions-reaching-no-function-without-a-rebuild-aborts =
      let
        noRebuild = npSub // {
          substSubModules = _m: null;
          getSubOptions = f5;
        };
      in
      {
        expr =
          (warmOf (anchored (t.attrsOf noRebuild // { getSubModules = null; }) { p = silk; }) placeOther)
          .config.h.p.spool;
        expectedError = notAFunction;
      };
    # A chain of 33 steps exhausts the verdict's fuel and is applied as given: one ending at 5 aborts as before.
    test-a-getSubOptions-chain-past-the-fuel-is-applied-as-given = {
      expr = (warmOf (anchored (overMod (mkChain 33 5)) silk) placeOther).config.h.spool;
      expectedError = notAFunction;
    };
    # The field itself is not classified: the published read of the record as gen `listOf`'s element calls it and
    # aborts as before (K-field reds it: the rebuild at the field serves the names).
    test-the-published-read-of-a-getSubOptions-reaching-no-function-is-unchanged = {
      expr = builtins.attrNames ((t.listOf (overSub f5)).getSubOptions [ "x" ]);
      expectedError = notAFunction;
    };
  };
}
