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
  H = import ./_fixtures/warm-helpers.nix { inherit genMerge nixpkgsLib; };
  inherit (H)
    byteOracle
    coldOf
    evalModuleTree
    gm
    jsonEq
    mkForce
    mkOption
    t
    warmOf
    ;
  inherit (gm) pureModule;
  inherit (genMergeCore) warmDecide;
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
    # EDITED entries by ORIGIN: the module closure is breadth-first, so an appended
    # module's imports follow the whole level before them and are NOT a tail of the full closure; the
    # engine takes the edited entries as the closure of the edited roots instead. Re-pinned from the
    # depth-first flatten, which read `[ "base1" "imp" "edit" ]` and `[ "imp" "edit" ]`. Read off a
    # cold evaluation's own collection: every module here is an attrset, so each is clean, and
    # `warmDecision.modules.clean` lists the collection in closure order.
    test-a-cold-collection-lists-imports-after-their-level =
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
        files = ms: (evalModuleTree { } ms).warmDecision.modules.clean;
      in
      {
        expr = {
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
        # last-wins selection to do the replacing — which is a defect since removed, so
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
  };
}
