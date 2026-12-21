{
  evalRequest,
  lib,
  genMerge,
  genMergeCore,
  nixpkgsLib,
  interface,
  genMergeVocab,
  genMergeWith,
  genMergeWithScope,
  genMergeWithLib,
  genTypes,
  genTypesFlake,
  genLinkset,
  genScope,
  prelude,
  ...
}:
let
  H = import ./_helpers.nix { inherit evalRequest genMerge; };
  inherit (H)
    cfg
    gm
    realize
    t
    withControl
    ;
  # ── declaration-plane misuse: one fixture skeleton, one message per DIAGNOSIS ───────────────
  # Every cell in the group below declares the SAME option path `a` and differs in exactly the tag
  # it misplaces there, so what separates the cells is the tag and nothing else.
  misdeclare = v: realize { modules = [ { options.a = v; } ]; };
  declLeaf = gm.mkOption {
    type = t.str;
    default = "x";
  };
  # The five combinators share ONE message shape parameterized by their path and tag — which is the
  # claim being asserted (same remedy, different tag), not a shortcut. The `option-type` cell below
  # spells its own regex out in full precisely because it must NOT match this one.
  combinatorRefusal =
    loc: tag:
    "^gen-merge: option `${loc}' is declared as the `${tag}' combinator "
    + "\\(mkMerge/mkIf/mkOrder/mkBefore/mkAfter/mkForce/mkOverride/mkDefinition build DEFINITIONS, not "
    + "DECLARATIONS\\); move it under `config'/`imports', or write one plain attrset here$";
  coldOf = mods: gm.evalModuleTree { } mods;
  warmOf =
    base: edited:
    gm.evalModuleTree {
      warmFrom = coldOf base;
      editedModules = edited;
    } (base ++ edited);
  warmBase = [
    {
      _file = "base";
      options.clean = declLeaf;
      config.clean = "c";
    }
  ];
  remergedKeys = edited: builtins.attrNames (warmOf warmBase edited).warmDecision.remerged;
in
{
  # ── THE ENGINE'S OWN `_module` RECORDS AND THE TWO TYPES THEY STATE ──────────
  # `ci/tests/module-option-records.nix` reads what is served; here, what is refused by name. A pair
  # of types that does not merge is refused with the type-merge text (nixpkgs says `already
  # declared`), naming its files in authored order; `types.optionType.merge` is handed its
  # definitions last module first, as every type's merge is, so a direct call names them reversed.
  flake.testsError.module-option-records =
    let
      T = gm.types;
      pair = [
        {
          file = "A";
          value = T.attrsOf T.int;
        }
        {
          file = "B";
          value = T.attrsOf T.str;
        }
      ];
      atOption =
        defs:
        (gm.evalModuleTree { } (
          [ { options.t = gm.mkOption { type = T.optionType; }; } ]
          ++ map (d: {
            _file = d.file;
            config.t = d.value;
          }) defs
        )).config.t;
      valueMeta = loc: {
        type = "ThrownError";
        msg = "^gen-merge: the option `${loc}' does not answer `valueMeta': it is the reference engine's v2-merge metadata, whose records carry that engine's own type objects and evaluations$";
      };
    in
    {
      test-optionType-merge-of-an-unmergeable-pair-refused-by-name = {
        expr = builtins.deepSeq (T.optionType.merge [ "t" ] pair) null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `t' is defined with types that do not merge \\(`attrsOf' over `string' and `attrsOf' over `int', whose element types do not merge: `string' and `int'\\); defined in B, A$";
        };
      };
      test-optionType-option-of-an-unmergeable-pair-refused-by-name = {
        expr = builtins.deepSeq (atOption pair) null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `t' is defined with types that do not merge \\(`attrsOf' over `int' and `attrsOf' over `string', whose element types do not merge: `int' and `string'\\); defined in A, B$";
        };
      };
      test-optionType-option-of-a-non-type-refused-by-name = {
        expr = builtins.deepSeq (atOption [
          {
            file = "A";
            value = 5;
          }
        ]) null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `t' has definitions `optionType' cannot consume \\(A\\)$";
        };
      };
      test-published-record-valueMeta = {
        expr = (gm.evalModuleTree { } [ ]).options._module.check.valueMeta;
        expectedError = valueMeta "_module.check";
      };
      test-module-argument-record-valueMeta = {
        expr =
          (gm.evalModuleTree { } [
            (
              { options, ... }:
              {
                options.o = gm.mkOption { default = null; };
                config.o = options._module.args.valueMeta;
              }
            )
          ]).config.o;
        expectedError = valueMeta "_module.args";
      };
      test-declared-record-value = {
        expr = (gm.declaredOptions { } [ ])._module.check.value;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a gen option record does not answer `value'";
        };
      };
    };
  # ── `valueMeta` at a GEN type, REFUSED BY NAME AT EVERY POSITION gen-merge serves the record ──
  # A gen type states no v2-merge metadata; a foreign type folded by
  # its own merge answers nixpkgs' (`ci/tests/option-record-keys.nix`). The getSubOptions position is
  # `tree-type`'s cell.
  flake.testsError.option-record-keys =
    let
      nl = nixpkgsLib;
      x = gm.mkOption { type = t.str; };
      reader = {
        options.out = gm.mkOption { type = t.raw; };
        imports = [ ({ options, ... }: { config.out = options.x.valueMeta; }) ];
      };
      refusal = loc: {
        type = "ThrownError";
        msg = "^gen-merge: the option `${loc}' does not answer `valueMeta': its type `[^']*' is gen-merge's own, which states no v2-merge metadata$";
      };
      below = loc: {
        type = "ThrownError";
        msg = "^gen-merge: the option `${loc}' does not answer `valueMeta': its type `[^']*' holds a module set or a gen-merge type, whose v2-merge metadata gen-merge does not serve from the evaluation it folds$";
      };
    in
    {
      test-top = {
        expr = (gm.evalModuleTree { } [ { options.x = x; } ]).options.x.valueMeta;
        expectedError = refusal "x";
      };
      test-group = {
        expr = (gm.evalModuleTree { } [ { options.g.x = x; } ]).options.g.x.valueMeta;
        expectedError = refusal "g.x";
      };
      test-module-argument = {
        expr =
          (gm.evalModuleTree { } [
            { options.x = x; }
            reader
          ]).config.out;
        expectedError = refusal "x";
      };
      test-submodule-module-argument = {
        expr =
          (gm.evalModuleTree { } [
            {
              options.s = gm.mkOption {
                type = t.submodule [
                  { options.x = x; }
                  reader
                ];
                default = { };
              };
            }
          ]).config.s.out;
        expectedError = refusal "s.x";
      };
      test-attrsOf-submodule-module-argument = {
        expr =
          (gm.evalModuleTree { } [
            {
              options.s = gm.mkOption {
                type = t.attrsOf (
                  t.submodule [
                    { options.x = x; }
                    reader
                  ]
                );
              };
            }
            { config.s.k = { }; }
          ]).config.s.k.out;
        expectedError = refusal "s.k.x";
      };
      # each half of the gen-record test alone: a relation stating no completion (`anything`), and a
      # met record over a gen join, a completion stating no relation, owing a foreign leaf's check
      test-a-relation = {
        expr =
          (gm.evalModuleTree { } [
            {
              options.x = gm.mkOption { type = t.anything; };
              config.x = 1;
            }
          ]).options.x.valueMeta;
        expectedError = refusal "x";
      };
      test-a-met-record = {
        expr =
          (gm.evalModuleTree { } [
            { options.x = nl.mkOption { type = nl.types.addCheck t.int (v: v > 0); }; }
            {
              options.x = nl.mkOption { type = t.int; };
              config.x = 1;
            }
          ]).options.x.valueMeta;
        expectedError = refusal "x";
      };
      # a met record over a FOREIGN join below a foreign container is walked no further: its
      # owed check is the element's, which the container's metadata does not state. An open ADR-0039 defect,
      # refused as before at a value nixpkgs serves (option-record-keys.test-valueMeta-guard-meet is its guard)
      test-a-met-record-below-a-foreign-container = {
        expr =
          (gm.evalModuleTree { } [
            {
              options.x = nl.mkOption { type = nl.types.attrsOf (nl.types.addCheck nl.types.int (v: v > 0)); };
            }
            {
              options.x = nl.mkOption { type = nl.types.attrsOf nl.types.int; };
              config.x.a = 1;
            }
          ]).options.x.valueMeta;
        expectedError = below "x";
      };
      test-a-gen-container-of-a-foreign-submodule = {
        expr =
          (gm.evalModuleTree { } [
            {
              options.x = gm.mkOption { type = t.attrsOf (nl.types.submodule { }); };
              config.x.a = { };
            }
          ]).options.x.valueMeta;
        expectedError = refusal "x";
      };
      # a foreign type folded by its own merge answers, a module set below it included; a gen type below it is
      # refused, as is a module set below an option of a configuration, which gen-merge's guard folds again
      test-a-module-set-inside-a-configuration = {
        expr =
          (gm.evalModuleTree { } [
            {
              options.x = nl.mkOption {
                type = nl.types.submodule {
                  options.inner = nl.mkOption { type = nl.types.attrsOf (nl.types.submodule { }); };
                };
              };
              config.x.inner.a = { };
            }
          ]).options.x.valueMeta.configuration.options.inner.valueMeta;
        expectedError = below "x.inner";
      };
      test-a-gen-type-below-a-foreign-container = {
        expr =
          (gm.evalModuleTree { } [
            {
              options.x = nl.mkOption { type = nl.types.attrListOf t.anything; };
              config.x = [ { a = 1; } ];
            }
          ]).options.x.valueMeta;
        expectedError = below "x";
      };
      # an ad-hoc `check` over a v2 type is refused as its fold is
      test-an-ad-hoc-check = {
        expr =
          (gm.evalModuleTree { } [
            {
              options.x = nl.mkOption {
                type = nl.types.attrsOf nl.types.int // {
                  check = builtins.isAttrs;
                };
              };
              config.x.a = 1;
            }
          ]).options.x.valueMeta;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `x' has a type `[^']*' that uses an ad-hoc `type // \\{ check = \\.\\.\\.; \\}' override, which the v2 merge protocol refuses; state the check with `addCheck' instead$";
        };
      };
    };
  # A DEFINITION-plane value standing in a DECLARATION position used to abort with a raw, pathless,
  # `tryEval`-UNCATCHABLE Nix type error (`expected a set but found a string: "merge"`) — fired
  # frames below the mistake, naming neither the option nor the tag. `isOptLeaf`'s disjunction is
  # binary, so the misplaced value was recursed into as though its own internals were
  # sub-declarations. ADR-0025 item 1: every operation returns a value or a NAMED refusal.
  #
  # ★ THE MISPLACEABLE TAG SET IS CLOSED AT SEVEN and enumerable from the library's own source
  # (`grep -rhoP '_type\s*=\s*"\K[a-zA-Z-]+' lib/` ⇒ merge · if · order · override · definition ·
  # option-type · configuration, plus `option`, the legitimate leaf), so this group quantifies over
  # the whole class rather than over the one tag that was reported.
  #
  # ★★ AND THE SEVEN CARRY **THREE** DIAGNOSES, WHICH IS WHAT THE LAST CELLS FENCE. An
  # implementation emitting ONE shared message for all seven would satisfy the enumeration while
  # giving `option-type` the wrong remedy — telling an author to move a TYPE under `imports`. The
  # `option-type` cell asserts the `mkOption` wrap SPECIFICALLY, and its regex matches none of the
  # four above it, so a shared-string implementation fails here while passing the combinator cells.
  flake.testsError.decl-plane-misuse = {
    test-merge-combinator-refusal-names-the-option = {
      expr = misdeclare (gm.mkMerge [ { b = declLeaf; } ]);
      expectedError = {
        type = "ThrownError";
        msg = combinatorRefusal "a" "merge";
      };
    };
    test-if-combinator-refusal-names-the-option = {
      expr = misdeclare (gm.mkIf true { b = declLeaf; });
      expectedError = {
        type = "ThrownError";
        msg = combinatorRefusal "a" "if";
      };
    };
    test-order-combinator-refusal-names-the-option = {
      expr = misdeclare (gm.mkOrder 100 { b = declLeaf; });
      expectedError = {
        type = "ThrownError";
        msg = combinatorRefusal "a" "order";
      };
    };
    test-override-combinator-refusal-names-the-option = {
      expr = misdeclare (gm.mkForce { b = declLeaf; });
      expectedError = {
        type = "ThrownError";
        msg = combinatorRefusal "a" "override";
      };
    };
    # Before the tag joined the set, this aborted uncatchably: `expected a set but found a string:
    # "definition"`.
    test-definition-combinator-refusal-names-the-option = {
      expr = misdeclare (
        gm.mkDefinition {
          file = "/r/a.nix";
          value = declLeaf;
        }
      );
      expectedError = {
        type = "ThrownError";
        msg = combinatorRefusal "a" "definition";
      };
    };
    # THE DISCRIMINATING CELL. Same boundary, same class, DIFFERENT mistake: a bare type where a
    # declaration belongs. The remedy is `mkOption`, never `imports` — and this regex is spelled
    # out rather than derived from `combinatorRefusal` so the two diagnoses cannot silently become
    # one string.
    test-option-type-refusal-names-the-mkoption-remedy = {
      expr = misdeclare t.str;
      expectedError = {
        type = "ThrownError";
        msg =
          "^gen-merge: option `a' is declared as a bare type \\(`string'\\), not a declaration; "
          + "wrap it: `mkOption \\{ type = <that type>; \\}'$";
      };
    };
    # A THIRD DIAGNOSIS: an evaluated configuration (nixpkgs modules.sh
    # `options-type-error-configuration.nix`). Before the tag joined the set, the walk descended into
    # the result and aborted uncatchably on whatever its fields forced first.
    test-configuration-refusal-names-the-option = {
      expr = misdeclare (gm.evalModuleTree { } [ ]);
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `a' is declared as an evaluated configuration \\(an evaluation's result\\), not a declaration; ";
      };
    };
    # LIVE CONTROL, same run: the same option path, declared correctly, still realizes. Without it
    # the cells above are consistent with a door that refuses every declaration.
    test-legitimate-mkoption-leaf-control = {
      expr = cfg { modules = [ { options.a = declLeaf; } ]; };
      expected = {
        a = "x";
      };
    };

    # ★★ THE SECOND CALL SITE. Every cell above forces `.config`, which is built from the GUARDED
    # `allOptions`; this one reads `.warmDecision.remerged` and nothing else, which is built from
    # `footOf`'s RAW per-module `options`. A misuse that is DECLARED and never DEFINED is invisible
    # to every other reader — `moduleDefFootprint` is definition-driven and never visits it — so
    # without a guard at that second site this fixture returns `{ }` at exit 0, silently, both at
    # HEAD and with the fold's guard alone. ★ That is the discrimination this cell exists for, and
    # it is why it must be driven red against a FOLD-GUARD-ONLY tree and not merely against HEAD:
    # a cell that already passes with one guard is measuring the other cells' door, not this one.
    test-warm-remerged-declared-only-misuse-refuses-by-name = {
      expr = remergedKeys [
        {
          _file = "edit";
          options.misuse = gm.mkMerge [ { b = declLeaf; } ];
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = combinatorRefusal "misuse" "merge";
      };
    };
    # LIVE CONTROL for the cell above, same run, SAME READ PATH — `.warmDecision.remerged`, not
    # `.config`. The control the group already has runs through a different reader entirely, so it
    # cannot say whether this one is reachable: without this cell, a guard that made `footOf` throw
    # unconditionally would pass the cell above and look like a working door.
    test-warm-remerged-clean-edit-control = {
      expr = remergedKeys [
        {
          _file = "edit";
          options.other = declLeaf;
          config.other = "o";
        }
      ];
      expected = [ "other" ];
    };
  };
  # ── A DEFINITION WHERE A TREE OF DEFINITIONS BELONGS ──────────────────────────────────────
  # A module's `config`, or a value at a declared group, that is not an attrset once its properties
  # are pushed down (nixpkgs modules.sh `test-push-down-non-attrs.nix`: `config = mkIf true true`)
  # used to abort uncatchably (`expected a set but found a Boolean`); nixpkgs refuses it by name.
  flake.testsError.definition-tree = {
    test-config-root-property-over-a-non-attrset-refuses-by-name = {
      expr = realize {
        modules = [
          {
            _file = "m";
            config = gm.mkIf true true;
          }
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: module `m' defines its configuration as a value of type `bool', not an attribute set of definitions; ";
      };
    };
    test-declared-group-defined-as-a-value-refuses-by-name = {
      expr = realize {
        modules = [
          {
            _file = "m";
            options.g.b = declLeaf;
            config.g = gm.mkMerge [
              { }
              5
            ];
          }
        ];
      };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: module `m' defines the option group `g' as a value of type `int', not an attribute set of definitions; ";
      };
    };
  };
  # ── nixpkgs' renamed-option family: what the staged passes still refuse ─────
  # The guard's staged passes serve a declaration that reads an earlier-resolved one
  # (`ci/tests/renamed-option-module.nix`). What no pass resolves refuses at the end, the spine-first
  # of the groups and the residue: a group at pass 0, so a presence that moves with `options` reads
  # the poison, and a residue node at the last pass, so a cycle bottoms out in the poison while a
  # node whose read resolved reports its own error rather than a read it did not make. A node whose
  # hops outrun the passes refuses by name too, by the read the last pass could not make.
  flake.testsError.renamed-option-module =
    let
      lib = nixpkgsLib;
      inherit (lib) mkOption types;
      A = lib.mkAliasOptionModule;
      base = {
        options.warnings = mkOption {
          type = types.listOf types.str;
          default = [ ];
        };
        options.a = mkOption { type = types.int; };
      };
      refused = modules: realize { inherit modules; };
      optionsRead = {
        type = "ThrownError";
        msg = "^gen-merge: a module read `options' while its own declarations were being folded.*";
      };
      presenceReadsA = (
        { options, ... }:
        {
          options.s =
            if options ? a then
              {
                x = mkOption {
                  type = types.int;
                  default = 3;
                };
              }
            else
              { };
        }
      );
    in
    {
      test-a-rename-cycle-refuses-by-name = {
        expr = refused [
          base
          (A [ "b" ] [ "c" ])
          (A [ "c" ] [ "b" ])
          { a = 1; }
        ];
        expectedError = optionsRead;
      };
      test-a-three-cycle-refuses-by-name = {
        expr = refused [
          base
          (A [ "b" ] [ "c" ])
          (A [ "c" ] [ "d" ])
          (A [ "d" ] [ "b" ])
          { a = 1; }
        ];
        expectedError = optionsRead;
      };
      # Beside a rename that serves, the cycle still refuses: the served node leaves the pending
      # set and the cycle is what remains.
      test-a-cycle-beside-a-served-rename-refuses-by-name = {
        expr = refused [
          base
          (lib.mkRenamedOptionModule [ "e" ] [ "a" ])
          (A [ "b" ] [ "c" ])
          (A [ "c" ] [ "b" ])
          { e = 1; }
        ];
        expectedError = optionsRead;
      };
      # The read resolves at pass 1 and the node then throws its own error: that error is the
      # refusal, as in nixpkgs, and not the in-flight poison of pass 0.
      test-a-resolved-read-reports-the-node-own-error = {
        expr = refused [
          base
          (
            { options, ... }:
            {
              options.b =
                if options ? a then
                  throw "planted: a exists"
                else
                  mkOption {
                    type = types.int;
                    default = 1;
                  };
            }
          )
          { a = 1; }
        ];
        expectedError = {
          type = "ThrownError";
          msg = "^planted: a exists$";
        };
      };
      test-a-throw-at-every-pass-reports-its-own-error = {
        expr = refused [
          base
          (lib.mkRenamedOptionModule [ "b" ] [ "a" ])
          (_: { options.c = throw "planted every pass"; })
          { b = 1; }
        ];
        expectedError = {
          type = "ThrownError";
          msg = "^planted every pass$";
        };
      };
      # The refusal is the spine-first unresolved node, a group or a residue alike: a throw at `aa`
      # is reported before the group at `s`, as the base guard and nixpkgs report it.
      test-the-spine-first-unresolved-node-is-reported = {
        expr = refused [
          base
          (_: { options.aa = throw "planted aa"; })
          presenceReadsA
          { a = 1; }
        ];
        expectedError = {
          type = "ThrownError";
          msg = "^planted aa$";
        };
      };
    };
  # ── a declaration whose own top type constructor is gen's keeps the stratum refusal ──
  # A module not declared gen grammar reads its own evaluation at declaration time as nixpkgs' fold
  # does (`ci/tests/nixpkgs-grammar-declaration.nix`); the classifier reads the declaration's own top
  # constructor, so a gen-typed declaration, or a gen container over a nixpkgs element, still refuses
  # by the base's text, whoever it reads and whoever reads it.
  flake.testsError.nixpkgs-grammar-declaration =
    let
      lib = nixpkgsLib;
      inherit (lib) mkOption types optionalAttrs;
      refused =
        modules:
        realize {
          inherit modules;
          specialArgs = { inherit lib; };
        };
      configRead = {
        type = "ThrownError";
        msg = "^gen-merge: a module read `config' while its own declarations were being folded.*";
      };
      release = mk: ty: {
        options.v = mk {
          type = ty;
          default = "26.11";
        };
      };
      v = {
        options.v = mkOption {
          type = types.int;
          default = 0;
        };
      };
      readV =
        modules:
        builtins.deepSeq
          (cfg {
            inherit modules;
            specialArgs = { inherit lib; };
          }).v
          null;
      stockV = modules: builtins.deepSeq (lib.evalModules { inherit modules; }).config.v null;
      argGated =
        {
          redecl ? false,
        }:
        [
          { config._module.args.other.on = true; }
          {
            options.flag = mkOption {
              type = types.bool;
              default = true;
            };
          }
          (
            { other, ... }:
            {
              options.g = {
                a = mkOption {
                  type = types.int;
                  default = 1;
                };
              }
              // optionalAttrs other.on {
                b = mkOption {
                  type = if redecl then types.int else throw "unread type";
                  default = 2;
                };
              };
            }
          )
          { config.g.a = 5; }
        ]
        ++ lib.optional redecl { options.g.b = mkOption { type = types.str; }; };
      poisonText = {
        type = "ThrownError";
        msg = "^POISON-P-TYPE$";
      };
      poisonP = {
        options.p = mkOption {
          type = throw "POISON-P-TYPE";
          default = "x";
        };
      };
      poisonCfg = [
        v
        poisonP
        ({ config, ... }: {
          options.y =
            mkOption {
              type = types.int;
              default = 1;
            }
            // optionalAttrs (config.p == "x") { description = "y"; };
        })
      ];
      poisonAlias = [
        v
        poisonP
        (lib.mkRenamedOptionModule [ "q" ] [ "p" ])
      ];
    in
    {
      test-a-gen-declaration-reading-config-refuses = {
        expr = refused [
          (release gm.mkOption t.str)
          ({ config, ... }: {
            options.p =
              gm.mkOption { type = t.str; } // optionalAttrs (config.v == "26.11") { default = "grav_2"; };
          })
        ];
        expectedError = configRead;
      };
      test-a-gen-declaration-reading-a-nixpkgs-typed-option-refuses = {
        expr = refused [
          (release mkOption types.str)
          ({ config, ... }: {
            options.p =
              gm.mkOption { type = t.str; } // optionalAttrs (config.v == "26.11") { default = "grav_2"; };
          })
        ];
        expectedError = configRead;
      };
      test-a-gen-container-over-a-nixpkgs-element-refuses = {
        expr = refused [
          (release mkOption types.str)
          ({ config, ... }: {
            options.p =
              mkOption { type = t.nullOr types.str; }
              // optionalAttrs (config.v == "26.11") { default = "grav_2"; };
          })
        ];
        expectedError = configRead;
      };
      test-a-group-with-a-gen-typed-member-refuses = {
        expr = refused [
          (release mkOption types.str)
          (
            { config, ... }:
            {
              options.g = {
                a = mkOption {
                  type = t.int;
                  default = 1;
                };
                b = 5;
              }
              // optionalAttrs (config.v == "26.11") { };
            }
          )
        ];
        expectedError = configRead;
      };
      test-a-gen-declaration-whose-default-reads-itself-refuses = {
        expr = refused [
          v
          ({ config, ... }: {
            options.p =
              gm.mkOption {
                type = t.int;
                default = config.p + 1;
              }
              // optionalAttrs (config.v >= 0) { };
          })
        ];
        expectedError = configRead;
      };
      test-a-nixpkgs-declaration-reading-a-gen-declaration-refuses = {
        expr = refused [
          v
          ({ config, ... }: {
            options.q =
              gm.mkOption {
                type = t.int;
                default = 4;
              }
              // optionalAttrs (config.v >= 0) { };
          })
          ({ config, ... }: {
            options.p = mkOption { type = types.int; } // optionalAttrs (config.q >= 0) { default = 5; };
          })
        ];
        expectedError = configRead;
      };
      # A failed type is not evidence of a cycle. `p`'s type throws on its own, only `v` is read, and the
      # refusal names that throw, as nixpkgs' does: read through `config` (a declaration's WHNF reads
      # `config.p`) and through `options` (the rename alias `q` -> `p`). Each gen cell has its nixpkgs twin
      # over the same modules, so both texts are read here, unnormalised.
      test-a-type-failed-declaration-read-through-config-names-its-own-throw = {
        expr = readV poisonCfg;
        expectedError = poisonText;
      };
      test-a-type-failed-declaration-read-through-config-names-its-own-throw-on-nixpkgs = {
        expr = stockV poisonCfg;
        expectedError = poisonText;
      };
      test-a-type-failed-declaration-read-through-an-alias-names-its-own-throw = {
        expr = readV poisonAlias;
        expectedError = poisonText;
      };
      test-a-type-failed-declaration-read-through-an-alias-names-its-own-throw-on-nixpkgs = {
        expr = stockV poisonAlias;
        expectedError = poisonText;
      };
      # a gen-typed declaration decided at its level while a caught read is refused keeps the stratum refusal: the
      # branch a later level would take (a `throw` here) is never forced (`ci/tests/nixpkgs-grammar-declaration.nix`
      # holds the `abort` twin, caught)
      test-a-declaration-decided-under-a-caught-read-keeps-the-stratum-refusal = {
        expr = readV [
          v
          {
            options.a = mkOption {
              type = types.int;
              default = 0;
            };
          }
          ({ config, ... }: {
            options.b =
              mkOption {
                type = types.int;
                default = 1;
              }
              // optionalAttrs (config.a == 0) { };
          })
          ({ config, ... }: {
            options.w =
              mkOption {
                type = types.int;
                default = 2;
              }
              // optionalAttrs (config.b == 1) { };
          })
          (
            { config, ... }:
            {
              options.y =
                if (builtins.tryEval config.w).success then
                  throw "late branch"
                else
                  gm.mkOption {
                    type = t.str;
                    default = "x";
                  }
                  // optionalAttrs (config.a == 0) { };
            }
          )
        ];
        expectedError = configRead;
      };
      # the same declarations in a group whose key set reads a module argument, one member deciding to a group
      test-a-group-decided-under-a-caught-read-keeps-the-stratum-refusal = {
        expr = readV [
          v
          {
            options.a = mkOption {
              type = types.int;
              default = 0;
            };
          }
          ({ config, ... }: {
            options.b =
              mkOption {
                type = types.int;
                default = 1;
              }
              // optionalAttrs (config.a == 0) { };
          })
          ({ config, ... }: {
            options.w =
              mkOption {
                type = types.int;
                default = 2;
              }
              // optionalAttrs (config.b == 1) { };
          })
          (
            { config, ... }:
            {
              options.y =
                if (builtins.tryEval config.w).success then
                  throw "late branch"
                else
                  {
                    s = gm.mkOption {
                      type = t.str;
                      default = "x";
                    };
                  }
                  // optionalAttrs (config.a == 0) { };
            }
          )
          { config.y.s = "z"; }
        ];
        expectedError = configRead;
      };
      # an argument-gated group no level decided: the walk reads its shape alone, so a read that demands the
      # unread member still meets its type's throw, a type pair that does not merge is still refused when the
      # member is read, and an undeclared definition beside the group is refused first, as nixpkgs refuses it (one
      # under the group meets the unread member's type first)
      test-a-read-member-of-an-argument-gated-group-raises-its-type = {
        expr = builtins.deepSeq (cfg { modules = argGated { }; }).g.b null;
        expectedError = {
          type = "ThrownError";
          msg = "^unread type$";
        };
      };
      test-a-read-redeclared-member-of-an-argument-gated-group-is-refused = {
        expr = builtins.deepSeq (cfg { modules = argGated { redecl = true; }; }).g.b null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `g.b' is declared with types that do not merge.*";
        };
      };
      test-an-undeclared-definition-beside-an-argument-gated-group-is-refused-first = {
        expr =
          builtins.deepSeq (cfg { modules = argGated { } ++ [ { config.undeclared = 1; } ]; }).flag
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^The option `undeclared' does not exist.*";
        };
      };
      # a cycle through a VALUE: `p`'s WHNF reads `config.L`, a plainly declared option whose definition
      # reads `config.p`. nixpkgs aborts with infinite recursion; a decided node's value is never served
      # to the read that decides another, so the cycle refuses by name
      test-a-declaration-cycle-through-a-definition-refuses = {
        expr = refused [
          v
          {
            options.L = mkOption {
              type = types.bool;
              default = false;
            };
          }
          ({ config, ... }: { config.L = config.p == "x"; })
          ({ config, ... }: {
            options.p =
              mkOption {
                type = types.str;
                default = "x";
              }
              // optionalAttrs config.L { description = "p"; };
          })
        ];
        expectedError = configRead;
      };
    };
  # ── THE TWO COLLECTIONS OF ONE MODULE SET AGREE, NODE BY NODE ──────────────────────────
  # A graph reader pairs the merge path's entries with the identity-keyed closure by index (`alignedGraph`), so
  # every index is checked first. The `positions` rule is handed a collection whose nodes 1 and 2 are swapped,
  # through the published `scope` formal: an anonymous pair isolates the shape comparison, a pair of `key`-stated
  # modules the key comparison. Control: the identity permutation refuses nothing.
  flake.testsError.module-family-agreement =
    let
      probe = import ../tests/_fixtures/scope-probe.nix { inherit genScope genMergeWithScope; };
      permuted =
        perm: attributes:
        attributes
        // {
          positions =
            self: id:
            attributes.positions (
              self
              // {
                get =
                  i: a:
                  let
                    v = self.get i a;
                  in
                  if i == id && a == "result" && v ? _flat then v // { _flat = perm v._flat; } else v;
              }
            ) id;
        };
      swap12 = xs: [
        (builtins.elemAt xs 0)
        (builtins.elemAt xs 2)
        (builtins.elemAt xs 1)
      ];
      family =
        perm: mods:
        builtins.deepSeq
          ((probe.evaluationWith (permuted perm) { } mods).get "module-tree" "positions").modules
          true;
      anon = [
        { config = { }; }
        { options = { }; }
      ];
      keyed = [
        {
          key = "x";
          config = { };
        }
        {
          key = "y";
          config = { };
        }
      ];
      disagree = {
        type = "ThrownError";
        msg = "^gen-merge: the module family of `module-tree' pairs module node 1 with a different module than the tree collected there; the two collections of one module set disagree$";
      };
    in
    {
      test-the-family-refuses-a-collection-whose-shapes-disagree = {
        expr = withControl (family (xs: xs) anon) true (family swap12 anon);
        expectedError = disagree;
      };
      test-the-family-refuses-a-collection-whose-keys-disagree = {
        expr = withControl (family (xs: xs) keyed) true (family swap12 keyed);
        expectedError = disagree;
      };
    };
  # ── A WHOLE `_module.args` OVERRIDE OUTRANKS THE ENGINE'S OWN ARGUMENTS ────────────────────
  # nixpkgs' override pass runs over each module's whole definition, the engine's own at the default priority
  # among them, so an argument the winning definitions do not state is undefined, and nixpkgs aborts on
  # `attribute 'x' missing`. gen refuses its read by name with the text of any undefined argument, catchably.
  # One cell per form × position × read nixpkgs leaves undefined (`tests/_fixtures/module-args-whole-set.nix`;
  # the served reads are `tests/module-args-whole-set.nix`). RED before the landing: every forced form's
  # `extendModules`, `moduleType` and child `name`, `mmerge`'s `r` and `dflt`/`odflt`'s `q` (served).
  flake.testsError.module-args-whole-set =
    let
      fx = import ../tests/_fixtures/module-args-whole-set.nix {
        inherit gm;
        np = nixpkgsLib;
      };
      undefinedText = x: {
        type = "ThrownError";
        msg = "^gen-merge: module argument `${x}' is not defined$";
      };
    in
    builtins.listToAttrs (
      builtins.concatMap (
        form:
        builtins.concatMap (
          pos:
          map (read: {
            name = "test-${form}-${pos}-${read}";
            value = {
              expr = fx.cell "gm" form pos read;
              # a key a false condition disabled stays (the value cells' `iff` departure), and refuses as disabled
              expectedError =
                if form == "iff" && read == "q" then
                  {
                    type = "ThrownError";
                    msg = "^gen-merge: module argument `q' [(]`_module[.]args[.]q'[)] is used but every definition of it is disabled; defined in ";
                  }
                else
                  undefinedText read;
            };
          }) (fx.undefinedAt form pos)
        ) fx.positions
      ) fx.forms
    )
    // {
      # a child re-declaring `options._module.args` reads `name` off the merged set, which a force left without one
      test-declaring-child-name-forced = {
        expr = fx.declaring true;
        expectedError = undefinedText "name";
      };
      # a condition over a forced set is forced to rank it, and one reading an argument the force would remove has
      # no fixpoint: it recurses, as nixpkgs' does, and only where the law needs the condition
      test-conditional-over-a-forced-set-recurses = {
        expr = fx.conditional "gm" "forced" "q";
        expectedError = {
          type = "EvalError";
          msg = "infinite recursion encountered";
        };
      };
    };
}
