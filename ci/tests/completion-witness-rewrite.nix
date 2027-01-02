# Completion-witness protocol for pair-rewritten checks (den-hoag-ftvkd).
#
# Replacing both `check` and `_checkWitness` on a completed fold-bearing record — either through
# `witnessedCheck` (same fresh record in both slots) or a bare-function pair `{ check = f; _checkWitness = f; }`
# (which compares unequal on Nix/Determinate and equal on Lix) — departs from the witness held by
# `mergeDefs.completed._checkWitness`. Every fold site, container rebuild (`rebuildClosed.element`),
# union membership check (`isValid`), and published door (`defineType`, `mkOptionType`, `deriveType`)
# enforces the rewritten check uniformly across Nix, Determinate and Lix without altering lawful
# `verify` copies, metadata-only re-exports, laziness, or opaque/error paths.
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
    abort
    deepSeq
    elemAt
    head
    mapAttrs
    removeAttrs
    tryEval
    ;

  safe =
    v:
    let
      r = tryEval (deepSeq v v);
    in
    if r.success then r.value else "REFUSED";

  evalGm =
    ty: val: readFn:
    safe (
      readFn
        (gm.evalModuleTree { } [
          { options.x = gm.mkOption { type = ty; }; }
          { config.x = val; }
        ]).config.x
    );

  evalNp =
    ty: val: readFn:
    safe (
      readFn
        (nl.evalModules {
          modules = [
            { options.x = nl.mkOption { type = ty; }; }
            { config.x = val; }
          ];
        }).config.x
    );

  fFalse = _: false;
  fTrue = _: true;
  fSpy = _: throw "COMPLETION_WITNESS_SPY";

  sub = gt.submodule {
    options = {
      aspects = gm.mkOption {
        type = gt.listOf gt.str;
        default = [ ];
      };
      flag = gm.mkOption {
        type = gt.bool;
        default = false;
      };
    };
    config.aspects = gm.mkDefault [ "k" ];
  };

  spindleDefs = {
    s0 = {
      aspects = [ "loom" ];
    };
    s1 = {
      flag = true;
    };
    s2 = {
      aspects = gm.mkForce [ "nf" ];
    };
  };

  evalSpindle =
    engine: ty:
    let
      mods = [
        { options.spindles = (if engine == "gm" then gm else nl).mkOption { type = ty; }; }
        { config.spindles = spindleDefs; }
      ];
      ev = if engine == "gm" then gm.evalModuleTree { } mods else nl.evalModules { modules = mods; };
    in
    {
      s0 = safe ev.config.spindles.s0.aspects;
      s1 = safe ev.config.spindles.s1.aspects;
      s2 = safe ev.config.spindles.s2.aspects;
    };

  honestSpindle = {
    s0 = [ "loom" ];
    s1 = [ "k" ];
    s2 = [ "nf" ];
  };
  refusedSpindle = {
    s0 = "REFUSED";
    s1 = "REFUSED";
    s2 = "REFUSED";
  };

  # Bases carrying `mergeDefs.completed`: nesting, container, union, and fold-bearing leaves.
  foldBases = {
    sub = {
      ty = sub;
      val = {
        aspects = [ "loom" ];
      };
      read = v: v.aspects;
      ok = [ "loom" ];
    };
    attrsInt = {
      ty = gt.attrsOf gt.int;
      val = {
        a = 1;
      };
      read = v: v.a;
      ok = 1;
    };
    either = {
      ty = gt.either gt.int gt.str;
      val = 1;
      read = v: v;
      ok = 1;
    };
    attrs = {
      ty = gt.attrs;
      val = {
        a = 1;
      };
      read = v: v.a;
      ok = 1;
    };
    anything = {
      ty = gt.anything;
      val = 1;
      read = v: v;
      ok = 1;
    };
    deferredModule = {
      ty = gt.deferredModule;
      val = { };
      read = v: builtins.isAttrs v;
      ok = true;
    };
    unspecified = {
      ty = gt.unspecified;
      val = 1;
      read = v: v;
      ok = 1;
    };
  };

  pairTransforms = t: {
    witFalse = t // gt.witnessedCheck fFalse;
    forgeFalse = t // {
      check = fFalse;
      _checkWitness = fFalse;
    };
  };

  allRoutes = b: t: {
    gmRoot = evalGm t b.val b.read;
    gmAttrsOf = evalGm (gt.attrsOf t) { k = b.val; } (v: b.read v.k);
    gmLazyAttrsOf = evalGm (gt.lazyAttrsOf t) { k = b.val; } (v: b.read v.k);
    gmListOf = evalGm (gt.listOf t) [ b.val ] (v: b.read (head v));
    gmNullOr = evalGm (gt.nullOr t) b.val b.read;
    gmEither = evalGm (gt.either t gt.bool) b.val b.read;
    doorDef = evalGm (gt.defineType t) b.val b.read;
    doorMkOpt = evalGm (gm.mkOptionType t) b.val b.read;
    doorDerive = evalGm (gm.deriveType { } "cw-d" t) b.val b.read;
    elemDoorDef = evalGm (gt.attrsOf (gt.defineType t)) { k = b.val; } (v: b.read v.k);
    elemDoorMkOpt = evalGm (gt.attrsOf (gm.mkOptionType t)) { k = b.val; } (v: b.read v.k);
    npAttrsOf = evalNp (gt.attrsOf t) { k = b.val; } (v: b.read v.k);
  };
in
{
  flake.tests.completion-witness-rewrite = {
    # Exact ftvkd element shape: witnessedCheck and bare-function forge refuse on both engines
    # (gm and np over gt.attrsOf), spy fires, while honest/rebind/admitting witnessedCheck serve.
    test-ftvkd-element-pair-rewrites-refuse-on-gm-and-np = {
      expr = {
        gm = {
          honest = evalSpindle "gm" (gt.attrsOf sub);
          plainFalse = evalSpindle "gm" (gt.attrsOf (sub // { check = fFalse; }));
          npAddCheck = evalSpindle "gm" (gt.attrsOf (np.addCheck sub fFalse));
          witFalse = evalSpindle "gm" (gt.attrsOf (sub // gt.witnessedCheck fFalse));
          forgeFalse = evalSpindle "gm" (
            gt.attrsOf (
              sub
              // {
                check = fFalse;
                _checkWitness = fFalse;
              }
            )
          );
          witSpy = evalSpindle "gm" (gt.attrsOf (sub // gt.witnessedCheck fSpy));
          witTrue = evalSpindle "gm" (gt.attrsOf (sub // gt.witnessedCheck fTrue));
          honestRebind = evalSpindle "gm" (gt.attrsOf (sub // { inherit (sub) check _checkWitness; }));
        };
        npOnGen = {
          honest = evalSpindle "np" (gt.attrsOf sub);
          plainFalse = evalSpindle "np" (gt.attrsOf (sub // { check = fFalse; }));
          npAddCheck = evalSpindle "np" (gt.attrsOf (np.addCheck sub fFalse));
          witFalse = evalSpindle "np" (gt.attrsOf (sub // gt.witnessedCheck fFalse));
          forgeFalse = evalSpindle "np" (
            gt.attrsOf (
              sub
              // {
                check = fFalse;
                _checkWitness = fFalse;
              }
            )
          );
          witSpy = evalSpindle "np" (gt.attrsOf (sub // gt.witnessedCheck fSpy));
          witTrue = evalSpindle "np" (gt.attrsOf (sub // gt.witnessedCheck fTrue));
          honestRebind = evalSpindle "np" (gt.attrsOf (sub // { inherit (sub) check _checkWitness; }));
        };
      };
      expected = {
        gm = {
          honest = honestSpindle;
          plainFalse = refusedSpindle;
          npAddCheck = refusedSpindle;
          witFalse = refusedSpindle;
          forgeFalse = refusedSpindle;
          witSpy = refusedSpindle;
          witTrue = honestSpindle;
          honestRebind = honestSpindle;
        };
        npOnGen = {
          honest = honestSpindle;
          plainFalse = refusedSpindle;
          npAddCheck = refusedSpindle;
          witFalse = refusedSpindle;
          forgeFalse = refusedSpindle;
          witSpy = refusedSpindle;
          witTrue = honestSpindle;
          honestRebind = honestSpindle;
        };
      };
    };

    # Every fold-bearing base x both pair transforms x all 12 raw/element/door/npAttrsOf routes refuses.
    test-all-fold-bearing-bases-enforce-pair-rewrites-across-raw-element-and-doors = {
      expr = mapAttrs (_: b: mapAttrs (_: t: allRoutes b t) (pairTransforms b.ty)) foldBases;
      expected = mapAttrs (
        _: _:
        mapAttrs
          (_: _: {
            gmRoot = "REFUSED";
            gmAttrsOf = "REFUSED";
            gmLazyAttrsOf = "REFUSED";
            gmListOf = "REFUSED";
            gmNullOr = "REFUSED";
            gmEither = "REFUSED";
            doorDef = "REFUSED";
            doorMkOpt = "REFUSED";
            doorDerive = "REFUSED";
            elemDoorDef = "REFUSED";
            elemDoorMkOpt = "REFUSED";
            npAttrsOf = "REFUSED";
          })
          {
            witFalse = null;
            forgeFalse = null;
          }
      ) foldBases;
    };

    # Honest rebind and metadata-only `defineType` re-export preserve completion witness identity
    # and keep serving valid values across raw, container, and repeated door applications.
    test-metadata-only-reexport-preserves-completion-witness-and-serves =
      let
        dSub = gt.defineType (sub // { z = 1; });
        dSub2 = gt.defineType dSub;
        dAttrs = gt.defineType (gt.attrs // { z = 1; });
        dAttrs2 = gt.defineType dAttrs;
      in
      {
        expr = {
          subWitMatches = dSub._checkWitness == dSub.mergeDefs.completed._checkWitness;
          sub2WitMatches = dSub2._checkWitness == dSub2.mergeDefs.completed._checkWitness;
          subCompletedKept = !(dSub.mergeDefs.completed ? z);
          attrsWitMatches = dAttrs._checkWitness == dAttrs.mergeDefs.completed._checkWitness;
          attrs2WitMatches = dAttrs2._checkWitness == dAttrs2.mergeDefs.completed._checkWitness;
          subServed = evalGm (gt.attrsOf dSub2) {
            k = {
              aspects = [ "ok" ];
            };
          } (v: v.k.aspects);
          attrsServed = evalGm (gt.attrsOf dAttrs2) {
            k = {
              a = 7;
            };
          } (v: v.k.a);
        };
        expected = {
          subWitMatches = true;
          sub2WitMatches = true;
          subCompletedKept = true;
          attrsWitMatches = true;
          attrs2WitMatches = true;
          subServed = [ "ok" ];
          attrsServed = 7;
        };
      };

    # Lawful `verify` producers (carriedCopy split-def container, and gen-schema's refined pattern
    # calling `witnessedCheck` with `__typeSelf` stripped and `verify` set) stay intact.
    test-lawful-verify-producers-and-split-defs-hold =
      let
        splitVerify = gm.mkOptionType (
          gt.attrsOf gt.int
          // {
            verify = v: if (v.a or 0) + (v.b or 0) == 3 then null else "sum!=3";
          }
        );
        evalTwo =
          ty: v1: v2:
          safe
            (gm.evalModuleTree { } [
              { options.x = gm.mkOption { type = ty; }; }
              { config.x = v1; }
              { config.x = v2; }
            ]).config.x;
        # gen-schema/lib/refined.nix pattern over an addCheck-ed submodule
        baseChk = np.addCheck sub (v: !(builtins.isAttrs v) || (v.flag or false) == false);
        refinedSub =
          let
            self = gm.mkOptionType (
              removeAttrs baseChk [
                "functor"
                "typeMerge"
                "__mint"
                "__okAt"
                "__payload"
                "__sealed"
                "__typeSelf"
              ]
              // gt.witnessedCheck (v: self.verify v == null)
              // {
                verify =
                  v:
                  if !(baseChk.check v) then
                    "base rejected"
                  else if (v.aspects or [ ]) == [ "bad" ] then
                    "refined rejected"
                  else
                    null;
              }
            );
          in
          self;
      in
      {
        expr = {
          splitOk = evalTwo splitVerify { a = 1; } { b = 2; };
          splitBad = evalTwo splitVerify { a = 1; } { b = 5; };
          refinedOk = evalGm refinedSub { aspects = [ "good" ]; } (v: v.aspects);
          refinedBaseBad = evalGm refinedSub { flag = true; } (v: v.flag);
          refinedOwnBad = evalGm refinedSub { aspects = [ "bad" ]; } (v: v.aspects);
        };
        expected = {
          splitOk = {
            a = 1;
            b = 2;
          };
          splitBad = "REFUSED";
          refinedOk = [ "good" ];
          refinedBaseBad = "REFUSED";
          refinedOwnBad = "REFUSED";
        };
      };

    # Laziness, discarded definitions, union fallthrough, and no accidental demand on opaque/error records.
    test-laziness-union-fallthrough-and-no-accidental-witness-demand =
      let
        evLazy = gm.evalModuleTree { } [
          {
            options.spindles = gm.mkOption {
              type = gt.attrsOf (sub // gt.witnessedCheck fTrue);
            };
            config.spindles = {
              s0 = {
                aspects = [ "loom" ];
              };
              boom = {
                aspects = abort "UNREAD_SIBLING";
              };
            };
          }
        ];
        evDiscarded = gm.evalModuleTree { } [
          {
            options.spindles = gm.mkOption {
              type = gt.attrsOf (sub // gt.witnessedCheck (v: builtins.isAttrs v && !(v ? bad)));
            };
            config.spindles.s0 = gm.mkDefault {
              bad = true;
              aspects = abort "LOSING_DEFAULT";
            };
          }
          {
            config.spindles.s0 = gm.mkForce {
              aspects = [ "winner" ];
            };
          }
        ];
        # Single-slot rewrite must short-circuit `check != _checkWitness` without forcing `mergeDefs.completed`
        opaqueSingleSlot = sub // {
          check = fFalse;
          mergeDefs = sub.mergeDefs // {
            completed = abort "OPAQUE_COMPLETED_FORCED";
          };
        };
        # A verify-carrying record must not force `mergeDefs.completed` on its completion-witness check
        opaqueVerify = (gt.attrsOf gt.int) // {
          verify = _: null;
          mergeDefs = (gt.attrsOf gt.int).mergeDefs // {
            completed = abort "OPAQUE_COMPLETED_FORCED";
          };
        };
      in
      {
        expr = {
          unreadSibling = safe evLazy.config.spindles.s0.aspects;
          discardedDefault = safe evDiscarded.config.spindles.s0.aspects;
          unionFallthrough = evalGm (gt.either (sub // gt.witnessedCheck fFalse) gt.bool) true (v: v);
          unionRejected = evalGm (gt.either (sub // gt.witnessedCheck fFalse) gt.bool) {
            aspects = [ "x" ];
          } (v: v);
          opaqueSingleSlot = evalGm opaqueSingleSlot { aspects = [ "x" ]; } (v: v.aspects);
          opaqueVerify = evalGm opaqueVerify { a = 1; } (v: v.a);
        };
        expected = {
          unreadSibling = [ "loom" ];
          discardedDefault = [ "winner" ];
          unionFallthrough = true;
          unionRejected = "REFUSED";
          opaqueSingleSlot = "REFUSED";
          opaqueVerify = 1;
        };
      };

    # Foldless leaves (`int`, `str`, `raw`, `enum`, authored `defineType`/`mkOptionType`) enforce
    # all pair rewrites — 2-field `witnessedCheck`, bare-function forge, 3-field coherent
    # (`isV2MergeCoherent = true`), and borrowed coherent witness — across direct, `attrsOf`
    # element (`gm` and `np`), and all doors, preserving the real constructor completion witness.
    test-foldless-leaves-enforce-all-pair-rewrites-and-preserve-real-witness =
      let
        w3F = gt.witnessRecord fFalse // {
          isV2MergeCoherent = true;
        };
        borrowed = gt.bool;
        enumBase = gt.enum "e" [
          "a"
          "b"
        ];
        defAuth = gt.defineType {
          name = "authA";
          admits = v: builtins.isInt v && v > 0;
        };
        mkAuth = gt.mkOptionType {
          name = "authV";
          verify = v: if builtins.isInt v && v > 0 then null else "pos";
        };
        checkLeaf =
          base: val:
          let
            variants = {
              wit2 = base // gt.witnessedCheck fFalse;
              forge = base // {
                check = fFalse;
                _checkWitness = fFalse;
              };
              coh3 = base // {
                check = w3F;
                _checkWitness = w3F;
              };
              borrowed = base // {
                check = borrowed.check;
                _checkWitness = borrowed._checkWitness;
              };
            };
          in
          builtins.mapAttrs (
            _: ty:
            evalGm ty val (v: v) == "REFUSED"
            && evalGm (gt.attrsOf ty) { k = val; } (v: v.k) == "REFUSED"
            && evalNp (gt.attrsOf ty) { k = val; } (v: v.k) == "REFUSED"
            && evalGm (gt.defineType ty) val (v: v) == "REFUSED"
            && evalGm (gt.mkOptionType ty) val (v: v) == "REFUSED"
            && evalGm (gt.deriveType { } "d" ty) val (v: v) == "REFUSED"
          ) variants;
        defIntCoh3 = gt.defineType (
          gt.int
          // {
            check = w3F;
            _checkWitness = w3F;
          }
        );
        defRawWit = gt.defineType (gt.raw // gt.witnessedCheck fFalse);
        defEnumCoh3 = gt.defineType (
          enumBase
          // {
            check = w3F;
            _checkWitness = w3F;
          }
        );
        allTrue = m: builtins.all (x: x) (builtins.attrValues m);
      in
      {
        expr = {
          intAllRefused = allTrue (checkLeaf gt.int 1);
          strAllRefused = allTrue (checkLeaf gt.str "hi");
          rawAllRefused = allTrue (checkLeaf gt.raw 1);
          enumAllRefused = allTrue (checkLeaf enumBase "a");
          defAuthAllRefused = allTrue (checkLeaf defAuth 1);
          mkAuthAllRefused = allTrue (checkLeaf mkAuth 1);
          realWitnessInt = defIntCoh3._checkWitness == gt.int._checkWitness;
          realWitnessRaw = defRawWit._checkWitness == gt.raw._checkWitness;
          realWitnessEnum = defEnumCoh3._checkWitness == enumBase._checkWitness;
        };
        expected = {
          intAllRefused = true;
          strAllRefused = true;
          rawAllRefused = true;
          enumAllRefused = true;
          defAuthAllRefused = true;
          mkAuthAllRefused = true;
          realWitnessInt = true;
          realWitnessRaw = true;
          realWitnessEnum = true;
        };
      };

    # Both `check`+`merge` rewrites on foldless leaves, plus malformed/short/extra `_protoLeafMerge`
    # shapes (never aborting out-of-bounds).
    test-foldless-check-and-merge-rewrites-and-malformed-leaf-slots =
      let
        customMerge = _: _: 99;
        w3F = gt.witnessRecord fFalse // {
          isV2MergeCoherent = true;
        };
        w3T = gt.witnessRecord fTrue // {
          isV2MergeCoherent = true;
        };
        bothReject = gt.int // gt.witnessedCheck fFalse // { merge = customMerge; };
        bothCoh3Reject = gt.int // {
          check = w3F;
          _checkWitness = w3F;
          merge = customMerge;
        };
        bothAdmit = gt.int // gt.witnessedCheck fTrue // { merge = customMerge; };
        bothCoh3Admit = gt.int // {
          check = w3T;
          _checkWitness = w3T;
          merge = customMerge;
        };
        emptySlot = gt.int // {
          _protoLeafMerge = [ ];
        };
        oneSlot = gt.int // {
          _protoLeafMerge = [ gt.int.merge ];
        };
        extraSlot = gt.int // {
          _protoLeafMerge = gt.int._protoLeafMerge ++ [ "extra" ];
        };
        boolSlot = gt.int // {
          _protoLeafMerge = true;
        };
        oneSlotWitFalse = oneSlot // gt.witnessedCheck fFalse;
        oneSlotWitTrue = oneSlot // gt.witnessedCheck fTrue;
        oneSlotCoh3False = oneSlot // {
          check = w3F;
          _checkWitness = w3F;
        };
        emptySlotWitFalse = emptySlot // gt.witnessedCheck fFalse;
        extraSlotWitFalse = extraSlot // gt.witnessedCheck fFalse;
      in
      {
        expr = {
          bothReject = evalGm bothReject 1 (v: v);
          bothCoh3Reject = evalGm bothCoh3Reject 1 (v: v);
          bothAdmit = evalGm bothAdmit 1 (v: v);
          bothCoh3Admit = evalGm bothCoh3Admit 1 (v: v);
          emptySlotOk = evalGm emptySlot 1 (v: v);
          emptySlotBad = evalGm emptySlot "x" (v: v);
          emptySlotElem = evalGm (gt.attrsOf emptySlot) { k = 1; } (v: v.k);
          emptySlotWitFalse = evalGm emptySlotWitFalse 1 (v: v);
          oneSlotOk = evalGm oneSlot 1 (v: v);
          oneSlotBad = evalGm oneSlot "x" (v: v);
          oneSlotElem = evalGm (gt.attrsOf oneSlot) { k = 1; } (v: v.k);
          oneSlotWitFalseRaw = evalGm oneSlotWitFalse 1 (v: v);
          oneSlotWitFalseElem = evalGm (gt.attrsOf oneSlotWitFalse) { k = 1; } (v: v.k);
          oneSlotWitFalseDoor = evalGm (gt.defineType oneSlotWitFalse) 1 (v: v);
          oneSlotCoh3FalseRaw = evalGm oneSlotCoh3False 1 (v: v);
          oneSlotWitTrueRaw = evalGm oneSlotWitTrue 1 (v: v);
          oneSlotWitTrueElem = evalGm (gt.attrsOf oneSlotWitTrue) { k = 1; } (v: v.k);
          extraSlotOk = evalGm extraSlot 1 (v: v);
          extraSlotBad = evalGm extraSlot "x" (v: v);
          extraSlotElem = evalGm (gt.attrsOf extraSlot) { k = 1; } (v: v.k);
          extraSlotWitFalse = evalGm extraSlotWitFalse 1 (v: v);
          boolSlotOk = evalGm boolSlot 1 (v: v);
          boolSlotBad = evalGm boolSlot "x" (v: v);
        };
        expected = {
          bothReject = "REFUSED";
          bothCoh3Reject = "REFUSED";
          bothAdmit = 99;
          bothCoh3Admit = 99;
          emptySlotOk = 1;
          emptySlotBad = "REFUSED";
          emptySlotElem = 1;
          emptySlotWitFalse = "REFUSED";
          oneSlotOk = 1;
          oneSlotBad = "REFUSED";
          oneSlotElem = 1;
          oneSlotWitFalseRaw = "REFUSED";
          oneSlotWitFalseElem = "REFUSED";
          oneSlotWitFalseDoor = "REFUSED";
          oneSlotCoh3FalseRaw = "REFUSED";
          oneSlotWitTrueRaw = 1;
          oneSlotWitTrueElem = 1;
          extraSlotOk = 1;
          extraSlotBad = "REFUSED";
          extraSlotElem = 1;
          extraSlotWitFalse = "REFUSED";
          boolSlotOk = 1;
          boolSlotBad = "REFUSED";
        };
      };

    # Foldless laziness, union fallthrough, honest rebinds, and metadata-only door re-exports.
    test-foldless-laziness-union-fallthrough-and-metadata-reexport =
      let
        enumBase = gt.enum "e" [
          "a"
          "b"
        ];
        evLazy = gm.evalModuleTree { } [
          {
            options.a = gm.mkOption { type = gt.int; };
            options.unreadBad = gm.mkOption {
              type = gt.int // gt.witnessedCheck fFalse;
            };
            config.a = 7;
            config.unreadBad = abort "UNREAD_FOLDLESS_OPTION";
          }
        ];
      in
      {
        expr = {
          unreadFoldless = safe evLazy.config.a;
          unionFallthrough = evalGm (gt.either (gt.int // gt.witnessedCheck fFalse) gt.str) "ok" (v: v);
          unionRejected = evalGm (gt.either (gt.int // gt.witnessedCheck fFalse) gt.str) 1 (v: v);
          honestRebindInt = evalGm (
            gt.int
            // {
              inherit (gt.int) check _checkWitness;
            }
          ) 1 (v: v);
          honestRebindRaw = evalGm (
            gt.raw
            // {
              inherit (gt.raw) check _checkWitness;
            }
          ) 1 (v: v);
          metaIntOk = evalGm (gt.defineType (gt.int // { z = 1; })) 1 (v: v);
          metaIntBad = evalGm (gt.defineType (gt.int // { z = 1; })) "x" (v: v);
          metaRawOk = evalGm (gt.defineType (gt.raw // { z = 1; })) 1 (v: v);
          metaEnumOk = evalGm (gt.defineType (enumBase // { z = 1; })) "a" (v: v);
          metaEnumBad = evalGm (gt.defineType (enumBase // { z = 1; })) "c" (v: v);
        };
        expected = {
          unreadFoldless = 7;
          unionFallthrough = "ok";
          unionRejected = "REFUSED";
          honestRebindInt = 1;
          honestRebindRaw = 1;
          metaIntOk = 1;
          metaIntBad = "REFUSED";
          metaRawOk = 1;
          metaEnumOk = "a";
          metaEnumBad = "REFUSED";
        };
      };
  };
}
