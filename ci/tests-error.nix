# THE SECOND TEST OUTPUT — cells whose subject is an ERROR, and the runner that reads them.
#
# The engine refuses several shapes BY NAME: an undeclared key names the option path it could not
# place, an option-group beneath a leaf whose type admits none names the option and the type. That each refuses is a boolean and
# `builtins.tryEval` can assert it — the suites under ./tests do exactly that in a dozen places.
# WHICH option a refusal named is a claim about the message, and `tryEval` discards the message
# (`{ success = false; value = false; }`). The only assertion available for it is nix-unit's
# `expectedError`.
#
# ★ WHY A SECOND OUTPUT RATHER THAN A SECOND SUITE. `gen-harness.lib.mkCi` builds `checks.default`
# from a homegrown asserter that evaluates `t.expr == t.expected` UNCONDITIONALLY, and it
# quantifies over `config.flake.tests` and nothing else (`gen-harness/flakeModule.nix`). A cell
# with no `expected` and a throwing `expr` therefore CRASHES that batch gate rather than failing
# it — measured here, not adopted: with the first cell below moved into `flake.tests`,
# `nix flake check ./ci` died carrying this file's own refusal message rather than reporting a
# failed cell. Hosting these cells on `flake.testsError` puts them outside the asserter's
# quantifier while keeping them live on the nix-unit path.
#
# ★ AND THE SPLIT IS STRUCTURAL, NOT CONVENTIONAL. This file is NOT under `./tests`, which is the
# whole of `testModules`, so which cells land in which output depends on no filter predicate and
# no ignore convention that a dependency bump could redefine. It reaches the flake through
# `mkCi`'s `extraModules`.
#
# BOTH OUTPUTS NEED RUNNING, so both get a hook — and `gen-harness`'s shared flake module wires
# both, beside each other, off the same read-roots guard. The wrapper its `ci` hook builds bakes
# `./ci#tests` into its own text and cannot be pointed at this one; `ci-error` is its counterpart,
# under a distinct id so the two merge rather than collide, and this file supplies only its cells.
#
#   nix-unit --flake ./ci#tests        # the suites
#   nix-unit --flake ./ci#testsError   # these cells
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
  gm = genMerge;
  t = gm.types;
  cfg = args: (evalRequest args).config;
  # `deepSeq` is the forcing idiom the ./tests suites use: the refusals below fire while the
  # config tree is realized, so a shallow force would not reach them.
  realize = args: builtins.deepSeq (cfg args) null;
  # `lint` and `mkCoreValue` carry no unrelated eagerly-computed sibling field the way the module
  # tree's `.type.description` does (door-checks.nix), so a plain `deepSeq` of their result reads
  # the door-check refusal directly.
  force = v: builtins.deepSeq v null;

  # ── the refusal pair and its control share one skeleton ────────────────────────────────────
  # `rack.slot` is declared; `rack.stray` is not. The three fixtures differ in exactly one module,
  # so what separates refusal from absorption is that module and nothing else.
  skeleton = {
    options.rack.slot = gm.mkOption {
      type = t.str;
      default = "s";
    };
  };
  stray = {
    rack.stray = 1;
  };
  # ── the sub-protocol refusal and its control share one skeleton ─────────────────────────────
  # A type carrying an ELEMENT TYPE owes the three sub-protocol answers. These three fixtures are
  # the same hand-built type differing in exactly which of them it supplies, so what separates
  # refusal from construction is that and nothing else — not the hand-building, which the control
  # below does identically and which succeeds.
  rackOf =
    extra:
    gm.mkOptionType (
      {
        name = "rackOf";
        elemType = t.str;
        getSubOptions = _prefix: { };
        getSubModules = null;
      }
      // extra
    );

  # ── the functor refusal's subject: a SYNTHETIC foreign-relation container ──────────────────
  # A container written in the nixpkgs convention, whose `functor.payload` is the element type BARE
  # rather than a `{ elemType = …; }` row, and whose `binOp` defers to the two elements' OWN foreign
  # `typeMerge` rather than to gen-merge's `mergeTypes`. gen-aspects no longer ships this shape:
  # it was lifted field for field from gen-aspects' container as it stood when the defect this
  # refusal converts was measured, and gen-aspects has since bound its `binOp` to `mergeTypes`. It
  # stays because any consumer may still write a `binOp` that asks the elements' own relation, and
  # gen-merge's protocol owes that shape an answer; the fixture holds the protocol to it. Its type
  # `name` is kept verbatim from the lifted original so the cells' expected values are unchanged.
  foreignElemRelation = a: b: if a ? typeMerge && b ? functor then a.typeMerge b.functor else null;
  foreignRelationRootWith =
    elemType:
    gm.mkOptionType {
      name = "aspectsRoot";
      inherit elemType;
      nestedTypes = { inherit elemType; };
      functor = {
        name = "aspectsRoot";
        payload = elemType;
        binOp = a: b: if b == null then null else foreignElemRelation a b;
        type = foreignRelationRootWith;
      };
      getSubOptions = prefix: elemType.getSubOptions (prefix ++ [ "<name>" ]);
      getSubModules = elemType.getSubModules or null;
      substSubModules =
        m:
        foreignRelationRootWith (
          if elemType ? substSubModules then elemType.substSubModules m else elemType
        );
      merge = _loc: defs: (builtins.head defs).value;
    };

  # ── the declaration-merge refusal and its control share one skeleton ────────────────────────
  # One option, declared in two named files, each declaration carrying a type and nothing else.
  # The three fixtures below differ in exactly which types those are, so what separates refusal
  # from merge is the type algebra's answer about the pair and nothing else.
  declaredTwice =
    aType: bType:
    (gm.evalModuleTree { } [
      {
        _file = "a.nix";
        options.x = gm.mkOption { type = aType; };
      }
      {
        _file = "b.nix";
        options.x = gm.mkOption { type = bType; };
      }
    ]).options.x.type.name;

  # gen-types' `checkedAttrs` (formerly `attrs`), PROTOCOL-COMPLETED by the library's own export path rather than hand-built,
  # and reached under a non-colliding key so the linkset does not shadow it with the strategy that
  # now wins at `attrs`. Its `.name` is still `attrs`, which is exactly the hazard the relation this
  # file's `attrs-container` group reads was stated for.
  attrsCompletedLeaf =
    (genMergeWith (genTypes // { attrsLeaf = genTypes.checkedAttrs; })).types.attrsLeaf;

  # The same redeclaration one level down, inside a `submodule` — the nested eval carries a
  # non-empty `prefix`. `sub-a.nix` always declares `str`; the second type and its default are the
  # only things that vary between the refusal and its control.
  subHost = bType: bDefault: {
    modules = [
      {
        _file = "outer.nix";
        options.host = gm.mkOption {
          type = t.submodule [
            {
              _file = "sub-a.nix";
              # no `default`: two declarations both stating it are refused (nixpkgs' `bothHave`)
              options.inner = gm.mkOption { type = t.str; };
            }
            {
              _file = "sub-b.nix";
              options.inner = gm.mkOption {
                type = bType;
                default = bDefault;
              };
            }
          ];
          default = { };
        };
      }
    ];
  };

  # ── the union refusal and its controls share one skeleton ───────────────────────────────────
  # `x` is `either (listOf str) str`, whose two members accept exactly what the other rejects, and
  # every fixture below declares it in `decl.nix` and defines it from named files. They differ in
  # the DEFINITIONS and in nothing else, so what separates a refusal from a merge is the definition
  # set — not the type, not the declaration, and not which file declared it.
  unionOf =
    loc: defs:
    (gm.evalModuleTree { } (
      [
        {
          _file = "decl.nix";
          options = lib.setAttrByPath loc (gm.mkOption { type = t.either (t.listOf t.str) t.str; });
        }
      ]
      ++ map (d: {
        _file = d.file;
        config = lib.setAttrByPath loc d.value;
      }) defs
    )).config;

  # Declaring `thing` as a `str` leaf in one module and as an option-group in another: a `str`
  # admits no nested option (only a leaf typed `submodule` does, nixpkgs' `optionTreeToOption`), so
  # the decl merge refuses rather than `//` the two together.
  collision = {
    modules = [
      {
        options.thing = gm.mkOption {
          type = t.str;
          default = "x";
        };
      }
      {
        options.thing.sub = gm.mkOption {
          type = t.str;
          default = "y";
        };
      }
    ];
  };

  # ── the freeform refusal's fixtures ────────────────────────────────────────
  # Two contributions of the SAME container over element types that do not merge, plus a mergeable
  # third for the N > 2 cell. `_file` is what the refusal names, so it is the only field that
  # distinguishes `ffStrA` from `ffIntB` beyond the element type. The `_module`-routed twins are
  # the second feeder: identical contributions arriving as `config._module.freeformType` rather
  # than top-level, which the engine collects per module so N of them stay N defs.
  ffSubA = {
    _file = "A";
    freeformType = t.attrsOf (
      t.submodule {
        options.a = gm.mkOption {
          type = t.str;
          default = "a";
        };
      }
    );
  };
  ffStrA = {
    _file = "A";
    freeformType = t.attrsOf t.str;
  };
  ffIntB = {
    _file = "B";
    freeformType = t.attrsOf t.int;
  };
  ffModStrA = {
    _file = "A";
    config._module.freeformType = t.attrsOf t.str;
  };
  ffModIntB = {
    _file = "B";
    config._module.freeformType = t.attrsOf t.int;
  };
  ffUseK = {
    _file = "Z";
    config.k = { };
  };
  ffUseX = {
    _file = "Z";
    config.x = "s";
  };

  # ── the `anything` scalar tie's fixtures ───────────────────────────────────
  # One declaration and two definitions of it differing in exactly the value, so what separates
  # refusal from a merge is the pair and nothing else. `_file` distinguishes them, and `mergeLeaf`
  # names each file in its refusal, so every message here lists `A' and `B'.
  anyDecl = {
    options.o = gm.mkOption { type = t.anything; };
  };
  anyStrA = {
    _file = "A";
    o = "x";
  };
  anyStrB = {
    _file = "B";
    o = "y";
  };
  # Two functions that AGREE pointwise, and a third that does not. Nix's `==` answers `false` for
  # any two lambdas — even for the same one — so the agreement is unobservable to the fold and the
  # pair is here to say exactly that.
  anyFnA = {
    _file = "A";
    o = _: "v";
  };
  anyFnAgreeB = {
    _file = "B";
    o = _: "v";
  };
  anyFnDisagreeB = {
    _file = "B";
    o = _: "w";
  };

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

  # ── the SECOND call site's fixture: a DECLARED-ONLY misuse on the warm path ─────────────────
  # `footOf`'s `declPaths` reads a module's own raw `options`, not `allOptions`, so the fold's guard
  # never reaches it. `moduleDefFootprint` is DEFINITION-driven, so a key that is declared and never
  # defined is not visited by it either — which is why this fixture defines nothing for `misuse`.
  # Read through `.warmDecision.remerged` ONLY: never `.config`, never `.reused`, never `.options`,
  # each of which is already reached by the fold's guard and would make the cell pass for the wrong
  # reason.
  # A lax nested tree (`check = false`) and a definition of it that carries a key it does not declare.
  laxNest =
    (gm.evalModuleTree { check = false; } [ { options.a = gm.mkOption { type = t.str; }; } ]).type;
  laxNestDef = {
    _file = "C";
    config.nest = {
      a = "declared";
      z = "dropped";
    };
  };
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

  # ── the module reader: module syntax refused by name, through every reader path ─────────────
  # `readerDecl` declares `a` and `foo`; `readerBad` is a structured module carrying a surplus key.
  # Each refusal cell first forces its LIVE CONTROL through the same path — C0 `{ config.a = 2; }`
  # must read 2 — and throws a different message when it does not, so a reader that refused
  # everything fails the match.
  readerDecl = {
    options.a = gm.mkOption {
      type = t.int;
      default = 0;
    };
    options.foo = gm.mkOption {
      type = t.int;
      default = 0;
    };
  };
  readerBad = {
    bogus = 1;
    config.a = 2;
  };
  readerC0 = {
    config.a = 2;
  };
  withControl =
    ctl: want: v:
    if ctl == want then v else throw "reader control failed: ${builtins.toJSON ctl}";
  viaTop =
    m:
    cfg {
      modules = [
        readerDecl
        {
          _file = "/real/M.nix";
          imports = [ m ];
        }
      ];
    };
  viaTopLax =
    m:
    map (u: u.path)
      (gm.evalModuleTree { check = false; } [
        readerDecl
        m
      ]).undeclared;
  viaSubmodule =
    m:
    (cfg {
      modules = [
        { options.s = gm.mkOption { type = t.submodule readerDecl; }; }
        {
          _file = "/real/S.nix";
          config.s = m;
        }
      ];
    }).s;
  viaDeferred =
    m:
    cfg {
      modules = [
        readerDecl
        (cfg {
          modules = [
            { options.d = gm.mkOption { type = t.deferredModule; }; }
            {
              _file = "/real/D.nix";
              config.d = m;
            }
          ];
        }).d
      ];
    };
  viaLint =
    m:
    gm.lint [
      readerDecl
      ({ _file = "/real/L.nix"; } // m)
    ];
  surplusKeyMsg =
    file: key:
    "^gen-merge: module `${file}' has an unsupported attribute `${key}'\\. A module carrying a top-level `config' or `options' reads only the module keys; move ${key} into its explicit `config', or drop `config'/`options' and write every configuration key at the top level\\.$";
  surplusMsg = file: surplusKeyMsg file "bogus";
  readerInt0 = gm.mkOption {
    type = t.int;
    default = 0;
  };
  # The typo `option.c` (for `options.c`), and its spelled-right twin, for the declaration-only reads.
  readerTypo = {
    _file = "/real/T.nix";
    options.b = readerInt0;
    option.c = readerInt0;
  };
  readerRight = {
    _file = "/real/R.nix";
    options.b = readerInt0;
    options.c = readerInt0;
  };
  readerDeclares = m: builtins.attrNames ((t.submodule m).substructure.declares [ "s" ]);
  # Module B declares `x`, keyed so a `disabledModules` item can name it.
  readerKeyed = {
    key = "B";
    options.x = readerInt0;
  };
  # A module function whose result is itself: the reference's `does not look like a module` shape.
  readerSelfFn = { lib, ... }: readerSelfFn;
  readerOptionNames =
    m:
    builtins.attrNames
      (gm.evalModuleTree { } [
        readerDecl
        m
      ]).options;
  readerDeclaredNames =
    m:
    builtins.attrNames (
      gm.declaredOptions { } [
        readerDecl
        m
      ]
    );
  readerPathA =
    p:
    (cfg {
      modules = [
        readerDecl
        p
      ];
    }).a;
  fnResultMsg =
    file: type:
    "^gen-merge: module `${file}' is a function whose result is ${type}, not an attribute set\\. A module function is applied once, to the module arguments, and must return the module itself; .* is not a module\\.$";
  # A module reading the `pkgs` argument into `x`, and a module defining it from `file`.
  moduleArgsReader = [
    (
      { pkgs, ... }:
      {
        options.x = gm.mkOption { type = t.str; };
        config.x = pkgs;
      }
    )
  ];
  argAt = file: v: {
    _file = file;
    config._module.args.pkgs = v;
  };
  moduleArgsDupMsg =
    files:
    "^gen-merge: module argument `pkgs' \\(`_module\\.args\\.pkgs'\\) is defined multiple times, and a module argument must be unique; defined in ${files}$";
  # `_module.<x>`: one declared option beside the module under test.
  moduleKey = file: m: [
    { options.x = gm.mkOption { default = "dflt"; }; }
    ({ _file = file; } // m)
  ];
  orphanMsg =
    p: file: rest:
    "^The option `${p}' does not exist\\. Definition values:\n- In `${file}'${nixpkgsLib.escapeRegex rest}$";
  specialArgsMsg =
    file:
    "^gen-merge: `_module\\.specialArgs' is set by the caller, never by a module: pass it as `evalModuleTree \\{ specialArgs = …; }'; defined in ${file}$";
  alreadyDeclaredMsg =
    k: files:
    "^gen-merge: the option `_module\\.${k}' in ${files} is already declared by the engine's own `_module' options$";
  nonAttrModuleMsg =
    file: "^gen-merge: `_module' must be an attribute set, and this one is int; defined in ${file}$";
in
{
  config = {
    # An unknown root argument is refused by name before `forced` resolves anything, so the throwing
    # `src` is never reached.
    flake.testsError.root-entry.test-an-unknown-root-argument-is-refused-by-name-before-any-dependency = {
      expr = builtins.deepSeq (import ../default.nix {
        inherit prelude;
        src = _: throw "tests-error rootPlanted: a dependency was resolved before the check";
        bogus = 1;
      }) true;
      expectedError.msg =
        "^"
        + prelude.escapeRegex (
          prelude.refusals.unknownOption "gen-merge" (builtins.attrNames (
            builtins.functionArgs (import ../default.nix)
          )) "bogus"
        )
        + "$";
    };

    flake.testsError.refusal-messages = {
      # OF TWO THROWING EXPORT FIELDS, THE EARLIER ONE IN `exportFields` ORDER SURFACES: `closuresFirst`'s prefix forces
      # each present field in that order (`lib/interface.nix` `closuresOf`), never in attribute-name order, where
      # `functor` precedes `merge`. Which throw surfaces decides whether a comparison is a caught refusal or an
      # uncatchable abort (ADR-0025 item 1), so the prefix moves neither.
      test-the-prefix-forces-export-fields-in-protocol-order = {
        expr =
          let
            r = {
              check = _: true;
              merge = throw "MERGE-first";
              functor = throw "FUNCTOR-first";
            };
          in
          force (gm.closuresFirst [ r ] r);
        expectedError = {
          type = "ThrownError";
          msg = "^MERGE-first$";
        };
      };
      # and a second pair, `name` before `check`, so a chain reordered only in part reds one of the two
      test-the-prefix-forces-name-before-check = {
        expr =
          let
            r = {
              name = throw "NAME-first";
              check = throw "CHECK-first";
            };
          in
          force (gm.closuresFirst [ r ] r);
        expectedError = {
          type = "ThrownError";
          msg = "^NAME-first$";
        };
      };
      # The message NAMES THE FULL PATH of the key it could not place — `rack.stray`, not `rack`
      # and not a count. A refusal that only said "undeclared key" would leave the caller to
      # re-derive which one, over a tree the engine has already walked.
      test-undeclared-key-refusal-names-the-full-path = {
        expr = realize {
          modules = [
            skeleton
            stray
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^The option `rack\\.stray' does not exist\\. Definition values:\n- In `<unknown-file>': 1\n\nDid you mean `rack.slot'\\?$";
        };
      };
      # The refusal names the option and the type that admits no nested option: the option is
      # the piece of the module set the author has to go edit, and the type is why.
      test-leaf-group-collision-refusal-names-the-option = {
        expr = realize collision;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `thing' is declared both as an option and as an option-group, and its type `string' admits no nested option$";
        };
      };
      # LIVE CONTROL, same run: the same skeleton and the same stray key, plus a `freeformType`
      # to absorb it, evaluates — and the declared sibling survives alongside the absorbed key.
      # Without it the two cells above are consistent with a surface that refuses everything. It
      # is an `expected` cell in an `expectedError` output on purpose: a control has to run in
      # the same invocation as the thing it controls, or it controls nothing.
      test-freeform-absorbs-the-same-key-control = {
        expr = cfg {
          modules = [
            skeleton
            stray
            { freeformType = t.lazyAttrsOf t.raw; }
          ];
        };
        expected = {
          rack = {
            slot = "s";
            stray = 1;
          };
        };
      };
      # A LEAF `freeformType` REFUSES CONFLICTING UNDECLARED DEFS BY NAME, CATCHABLY. The leaf folds
      # the plane as one value by the engine's leaf fold, so two files defining different keys are a
      # conflict, named with both files, as nixpkgs names it; the fold was once `null`, and applying it
      # aborted uncatchably with no name at all. The accepting arm is `../tests/undeclared.nix` cell 20.
      test-leaf-freeformtype-conflict-names-both-files = {
        expr = realize {
          modules = [
            { freeformType = t.raw; }
            {
              _file = "/demo/a.nix";
              q = "a";
            }
            {
              _file = "/demo/b.nix";
              r = "b";
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `' has conflicting definitions:\n- In `/demo/b\\.nix': <a set>\n- In `/demo/a\\.nix': <a set>$";
        };
      };
      # TWO MODULES DEFINING ONE `_module.args` ENTRY REFUSE BY NAME, in either order, naming the
      # argument and both files, as nixpkgs' `lazyAttrsOf raw` does, last module first, the order the
      # `_module.args` record lists them in. The fold here was a last-wins
      # `recursiveUpdate`, so the pair read "b" and, reversed, "a", at rc 0. Identical values refuse
      # too (`raw` merges with `mergeOneOption`). The accepting arms are `./tests/merge.nix`
      # `moduleArgs` (one definition, two distinct names, `mkForce` deciding a pair).
      test-module-args-same-name-pair-names-the-arg-and-both-files = {
        expr = realize {
          modules = moduleArgsReader ++ [
            (argAt "/demo/a.nix" "a")
            (argAt "/demo/b.nix" "b")
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = moduleArgsDupMsg "/demo/b\\.nix, /demo/a\\.nix";
        };
      };
      test-module-args-same-name-pair-reversed-names-the-arg-and-both-files = {
        expr = realize {
          modules = moduleArgsReader ++ [
            (argAt "/demo/b.nix" "b")
            (argAt "/demo/a.nix" "a")
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = moduleArgsDupMsg "/demo/a\\.nix, /demo/b\\.nix";
        };
      };
      test-module-args-identical-pair-refuses-by-name = {
        expr = realize {
          modules = moduleArgsReader ++ [
            (argAt "/demo/a.nix" "a")
            (argAt "/demo/b.nix" "a")
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = moduleArgsDupMsg "/demo/b\\.nix, /demo/a\\.nix";
        };
      };
      # An `mkMerge` inside ONE module carrying both definitions names that file once, with the
      # count, rather than twice as if two modules defined it.
      test-module-args-same-name-pair-in-one-module-names-the-file-once = {
        expr = realize {
          modules = moduleArgsReader ++ [
            {
              _file = "/demo/m.nix";
              config = gm.mkMerge [
                { _module.args.pkgs = "a"; }
                { _module.args.pkgs = "b"; }
              ];
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = moduleArgsDupMsg "/demo/m\\.nix \\(2 definitions\\)";
        };
      };
      # A PLAIN `moduleType` BESIDE THE ENGINE'S OWN REFUSES BY NAME, as a thrown error a caller can
      # catch: the engine's definition is the second one, filed as `<module system>`. nixpkgs refuses
      # the same pair in `mergeUniqueOption` and overflows the stack rendering its own `moduleType`
      # into the message. The accepting arms are `./tests/request-surface.nix` `mtForce`/`mtDefault`.
      test-module-args-plain-moduleType-refuses-by-name = {
        expr = realize {
          modules = [
            (
              { moduleType, ... }:
              {
                options.x = gm.mkOption { default = moduleType; };
              }
            )
            {
              _file = "/demo/mt.nix";
              config._module.args.moduleType = 5;
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: module argument `moduleType' \\(`_module\\.args\\.moduleType'\\) is defined multiple times, and a module argument must be unique; defined in <module system>, /demo/mt\\.nix$";
        };
      };
      # A TOP-LEVEL `_module` BESIDE `config`/`options` IS REFUSED BY NAME, naming the module file,
      # as nixpkgs' `unifyModuleSyntax` refuses it: `_module` is not one of its `attrsToRemove`.
      # Two sites in one module are two definitions with no order between them; the trigger is the
      # top-level key, whatever either site holds. Control: the same definition at one site resolves
      # (`./tests/merge.nix` `moduleArgs`).
      test-module-args-both-sites-of-one-module-refuse-by-name = {
        expr = realize {
          modules = moduleArgsReader ++ [
            {
              _file = "/demo/both.nix";
              _module.args.pkgs = "a";
              config._module.args.pkgs = "b";
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = surplusKeyMsg "/demo/both\\.nix" "_module";
        };
      };
      # A property at either site changes nothing: the config-site argument was dropped silently
      # when the top-level site was an `mkIf`.
      test-module-args-mkif-top-beside-config-refuses-by-name = {
        expr = realize {
          modules = [
            (
              { qq, ... }:
              {
                options.x = gm.mkOption { type = t.str; };
                config.x = qq;
              }
            )
            {
              _file = "/demo/both.nix";
              _module = gm.mkIf true { args.pkgs = "a"; };
              config._module.args.qq = "q";
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = surplusKeyMsg "/demo/both\\.nix" "_module";
        };
      };
      test-module-args-top-beside-options-only-refuses-by-name = {
        expr = realize {
          modules = moduleArgsReader ++ [
            {
              _file = "/demo/top.nix";
              _module.args.pkgs = "a";
              options.y = gm.mkOption { default = 1; };
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = surplusKeyMsg "/demo/top\\.nix" "_module";
        };
      };
      test-module-freeformtype-both-sites-of-one-module-refuse-by-name = {
        expr = realize {
          modules = [
            {
              _file = "/demo/both.nix";
              options.x = gm.mkOption { default = 1; };
              _module.freeformType = t.attrsOf t.int;
              config._module.freeformType = t.lazyAttrsOf t.raw;
              config.y = "s";
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = surplusKeyMsg "/demo/both\\.nix" "_module";
        };
      };
      # A `_module.<x>` THE ENGINE DOES NOT OWN IS AN ORDINARY CONFIG PATH. nixpkgs
      # refuses it as an option that does not exist; it was dropped here with nothing said. Every
      # spelling meets the same orphan refusal: `config.`, the shorthand, a misspelt `args`, an
      # `mkIf false` (captured undischarged, as `.undeclared` states), one beside a read `args`, and
      # one inside a submodule value, refused at the tree that owns it.
      test-module-unknown-key-refused-by-name = {
        expr = realize { modules = moduleKey "/g/B.nix" { config._module.bogus = 1; }; };
        expectedError = {
          type = "ThrownError";
          msg =
            orphanMsg "_module\\.bogus" "/g/B.nix"
              ": 1\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
        };
      };
      test-module-unknown-key-shorthand-refused-by-name = {
        expr = realize { modules = moduleKey "/g/B.nix" { _module.bogus = 1; }; };
        expectedError = {
          type = "ThrownError";
          msg =
            orphanMsg "_module\\.bogus" "/g/B.nix"
              ": 1\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
        };
      };
      test-module-misspelt-args-refused-by-name = {
        expr = realize { modules = moduleKey "/g/A.nix" { config._module.arg.pkgs = 1; }; };
        expectedError = {
          type = "ThrownError";
          msg =
            orphanMsg "_module\\.arg" "/g/A.nix"
              ":\n    {\n      pkgs = 1;\n    }\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
        };
      };
      test-module-unknown-key-under-mkif-false-refused-by-name = {
        expr = realize {
          modules = moduleKey "/g/B.nix" { config._module = gm.mkIf false { bogus = 1; }; };
        };
        expectedError = {
          type = "ThrownError";
          msg =
            orphanMsg "_module\\.bogus" "/g/B.nix"
              ":\n    {\n      _type = \"if\";\n      condition = false;\n      content = 1;\n    }\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
        };
      };
      test-module-unknown-key-beside-args-refused-by-name = {
        expr = realize {
          modules = moduleKey "/g/A.nix" {
            config._module = {
              args.pkgs = "P";
              bogus = 1;
            };
          };
        };
        expectedError = {
          type = "ThrownError";
          msg =
            orphanMsg "_module\\.bogus" "/g/A.nix"
              ": 1\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
        };
      };
      test-module-unknown-key-in-a-submodule-refused-by-name = {
        expr = realize {
          modules = moduleKey "/g/N.nix" {
            options.n = gm.mkOption { type = t.submodule { options.a = gm.mkOption { default = 1; }; }; };
            config.n._module.bogus = 1;
          };
        };
        expectedError = {
          type = "ThrownError";
          msg =
            orphanMsg "n\\._module\\.bogus" "/g/N.nix"
              ": 1\n\nDid you mean `n._module.args', `n._module.check' or `n._module.specialArgs'?";
        };
      };
      # Under a `_module.freeformType` the key is absorbed (`./tests/module-key.nix`), so a pair
      # defining it twice refuses through the freeform type's own merge, naming both files. The text
      # is gen-merge's `lazyAttrsOf raw`; nixpkgs' says `is defined multiple times`.
      test-module-unknown-key-pair-under-a-freeformtype-names-both-files = {
        expr = realize {
          modules = [
            { options.x = gm.mkOption { default = "dflt"; }; }
            { config._module.freeformType = t.lazyAttrsOf t.raw; }
            {
              _file = "/g/B1.nix";
              config._module.bogus = 1;
            }
            {
              _file = "/g/B2.nix";
              config._module.bogus = 2;
            }
            (
              { config, ... }:
              {
                options.r = gm.mkOption { };
                config.r = config._module.bogus or "ABSENT";
              }
            )
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `_module' has conflicting definitions:\n- In `/g/B2\\.nix': <a set>\n- In `/g/B1\\.nix': <a set>$";
        };
      };
      # THE ENGINE'S OWN `_module` INPUT A MODULE MAY NOT SET, refused by presence naming the file.
      # `specialArgs` comes through `evalModuleTree`'s door, and nixpkgs is silent on a module's.
      test-module-special-args-refused-by-name = {
        expr = realize { modules = moduleKey "/g/S.nix" { config._module.specialArgs.z = 1; }; };
        expectedError = {
          type = "ThrownError";
          msg = specialArgsMsg "/g/S\\.nix";
        };
      };
      test-module-non-attrset-refused-by-name = {
        expr = realize { modules = moduleKey "/g/N.nix" { config._module = 5; }; };
        expectedError = {
          type = "ThrownError";
          msg = nonAttrModuleMsg "/g/N\\.nix";
        };
      };
      # A MODULE'S `_module.check` IS THE OPTION IT IS IN nixpkgs, honoured at this level only (H′;
      # the values are `./tests/module-key.nix`). Its refusals are nixpkgs': a conflicting pair is
      # refused by `bool`'s merge, the door's `check` is a `mkDefault` a module's `mkDefault` conflicts
      # with, and a module's `true` under a caller's `false` refuses an undeclared sibling. A check
      # computed from a lax nested tree's value leaves that tree's strictness on the door's, so its
      # finding is refused by its owner, never an infinite recursion.
      test-module-check-conflicting-pair-refused-by-the-bool-merge = {
        expr = realize {
          modules = moduleKey "/g/C.nix" { config._module.check = true; } ++ [
            {
              _file = "/g/E.nix";
              config._module.check = false;
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `_module\\.check' has conflicting definitions:\n- In `/g/E\\.nix': false\n- In `/g/C\\.nix': true$";
        };
      };
      test-module-check-true-under-a-caller-false-refuses-an-undeclared-sibling = {
        expr = realize {
          check = false;
          modules = moduleKey "/g/C.nix" { config._module.check = true; } ++ [
            {
              _file = "/g/U.nix";
              y = 1;
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = orphanMsg "y" "/g/U.nix" ": 1\n\nDid you mean `x'?";
        };
      };
      test-module-check-mkdefault-conflicts-with-the-callers-check = {
        expr = realize {
          check = false;
          modules = moduleKey "/g/C.nix" { config._module.check = gm.mkDefault true; };
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `_module\\.check' has conflicting definitions:\n- In `/g/C\\.nix': true\n- In `<gen-merge: evalModuleTree \\{ check }>': false$";
        };
      };
      test-module-check-from-a-lax-nested-value-refused-by-its-owner = {
        expr = realize {
          modules = [
            {
              options.x = gm.mkOption { default = "dflt"; };
              options.nest = gm.mkOption { type = laxNest; };
            }
            laxNestDef
            (
              { config, ... }:
              {
                _file = "/g/C.nix";
                config._module.check = config.nest.a == "declared";
              }
            )
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `nest\\.z' is not declared by the nested tree that owns it$";
        };
      };
      # `_module` DECLARED AS ONE OPTION would swallow every `_module.<x>` and see the engine's own
      # keys taken out of it. nixpkgs refuses the declaration (it would be a parent of its own
      # `_module` options); so does this engine, naming the declaring file.
      test-module-declared-as-a-single-option-refused-by-name = {
        expr = realize {
          modules = moduleKey "/g/L.nix" {
            options._module = gm.mkOption {
              type = t.attrsOf t.anything;
              default = { };
            };
            config._module.bogus = 1;
          };
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `_module' is declared as a single option, but the engine owns its sub-keys `args', `freeformType', `check' and `specialArgs': declare `options\\._module\\.<name>' instead; declared in /g/L\\.nix$";
        };
      };
      # A `submodule`-typed `_module` is not refused: nixpkgs merges its own `_module` options into the
      # submodule, and this engine gives the same reads (`./tests/module-key.nix`).
      #
      # AN ENGINE-OWNED `_module.<k>` RE-DECLARED, refused where nixpkgs' `mergeOptionDecls` refuses it
      # with the engine's own declaration taking part: a type that does not merge with the engine's
      # own, or a field the engine's own declaration states (`description`; `default` at `check` and
      # `freeformType`). Two modules' fields right-bias, as every redeclaration here does.
      test-module-owned-key-redeclared-with-another-type-refused-by-name = {
        expr = realize {
          modules = moduleKey "/g/O.nix" {
            options._module.args = gm.mkOption { type = t.attrsOf t.int; };
            config._module.args.pkgs = "P";
          };
        };
        expectedError = {
          type = "ThrownError";
          msg = alreadyDeclaredMsg "args" "`/g/O\\.nix'";
        };
      };
      test-module-owned-key-redeclared-with-a-description-refused-by-name = {
        expr = realize {
          modules = moduleKey "/g/O.nix" { options._module.check = gm.mkOption { description = "d"; }; };
        };
        expectedError = {
          type = "ThrownError";
          msg = alreadyDeclaredMsg "check" "`/g/O\\.nix'";
        };
      };
      # The same keys declared inside a `submodule`-typed `_module` leaf are judged alike, named by the
      # file that declared the leaf.
      test-module-owned-key-inside-a-submodule-leaf-refused-by-name = {
        expr = realize {
          modules = moduleKey "/g/O.nix" {
            options._module = gm.mkOption {
              type = t.submodule {
                options.foo = gm.mkOption { default = 1; };
                options.args = gm.mkOption { type = t.attrsOf t.int; };
              };
              default = { };
            };
            config._module.foo = 2;
          };
        };
        expectedError = {
          type = "ThrownError";
          msg = alreadyDeclaredMsg "args" "`/g/O\\.nix'";
        };
      };
      # An EXPLICIT `type = unspecified` is a stated type, and it does not merge with the engine's own.
      # gen's `types.submodule` states it on the record; a nixpkgs record states it for an untyped
      # declaration too, so a nixpkgs leaf is judged by nixpkgs, in its words, with the engine's own
      # declarations taking part.
      test-module-owned-key-typed-unspecified-inside-a-submodule-leaf-refused-by-name = {
        expr = realize {
          modules = moduleKey "/g/O.nix" {
            options._module = gm.mkOption {
              type = t.submodule {
                options.foo = gm.mkOption { default = 1; };
                options.args = gm.mkOption { type = nixpkgsLib.types.unspecified; };
              };
              default = { };
            };
            config._module.foo = 2;
          };
        };
        expectedError = {
          type = "ThrownError";
          msg = alreadyDeclaredMsg "args" "`/g/O\\.nix'";
        };
      };
      test-module-owned-key-typed-unspecified-inside-a-nixpkgs-submodule-leaf-refused-by-name = {
        expr = realize {
          modules = moduleKey "/g/O.nix" {
            options._module = gm.mkOption {
              type = nixpkgsLib.types.submodule {
                options.foo = nixpkgsLib.mkOption { default = 1; };
                options.args = nixpkgsLib.mkOption { type = nixpkgsLib.types.unspecified; };
              };
              default = { };
            };
            config._module.foo = 2;
          };
        };
        expectedError = {
          type = "ThrownError";
          # The leaf module's file is not asserted: this engine's mount of a nixpkgs submodule states no
          # module location, so nixpkgs names it `<unknown-file>', as it does for any option there.
          msg = "^The option `_module\\.args' in `[^']*' is already declared in `<the engine's own _module options>'\\.$";
        };
      };
      # An owned key declared as a group would be the parent of options its own type cannot carry.
      test-module-owned-key-declared-as-a-group-refused-by-name = {
        expr = realize {
          modules = moduleKey "/g/O.nix" { options._module.args.foo = gm.mkOption { type = t.int; }; };
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `_module\\.args' is the engine's own, and its type does not support nested options, so it cannot be the parent of `_module\\.args\\.foo'; declared in /g/O\\.nix$";
        };
      };
      # An accepted re-declaration's `readOnly` refuses a second definition, as nixpkgs' does: its own
      # module defines `args`, and the re-declaration's own `default` counts as one.
      test-module-owned-key-read-only-refuses-a-definition = {
        expr = realize {
          modules = moduleKey "/g/O.nix" {
            options._module.args = gm.mkOption { readOnly = true; };
            config._module.args.pkgs = "P";
          };
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `_module\\.args' is read-only, but it is defined more than once \\(the engine defines it too\\); defined in /g/O\\.nix$";
        };
      };
      test-module-owned-key-read-only-refuses-its-own-default = {
        expr = realize {
          modules = moduleKey "/g/O.nix" {
            options._module.args = gm.mkOption {
              readOnly = true;
              default = { };
            };
          };
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `_module\\.args' is read-only, but it is defined more than once \\(the engine defines it too\\); defined in /g/O\\.nix$";
        };
      };
      # A readOnly option's declared default counts as a setting, as nixpkgs' `defs'` counts it, so one
      # definition beside it is refused by name.
      test-read-only-default-beside-one-definition-refused-by-name = {
        expr = realize {
          modules = [
            {
              options.o = gm.mkOption {
                type = t.int;
                readOnly = true;
                default = 1;
              };
            }
            { config.o = 2; }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' is read-only, but it is defined 2 times \\(its declared default counts as one\\)$";
        };
      };
      # `check` is not read from a module, so a re-declaration that would act on it is refused by
      # name.
      test-module-check-redeclared-with-an-apply-refused-by-name = {
        expr = realize {
          modules = moduleKey "/g/O.nix" { options._module.check = gm.mkOption { apply = _: false; }; };
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `_module\\.check' is read only from `evalModuleTree \\{ check = …; }', so a module's `apply' on it would not run; declared in /g/O\\.nix$";
        };
      };
      # A re-declared `specialArgs` type is honoured where a module reads `config._module.specialArgs`:
      # a type the caller's set does not satisfy refuses on that read, as nixpkgs'.
      test-module-special-args-redeclared-with-a-type-refuses-a-read-it-does-not-admit = {
        expr = realize {
          specialArgs.s = "S";
          modules =
            moduleKey "/g/O.nix" { options._module.specialArgs = gm.mkOption { type = t.attrsOf t.int; }; }
            ++ [
              (
                { config, ... }:
                {
                  options.r = gm.mkOption { };
                  config.r = config._module.specialArgs.s;
                }
              )
            ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `_module\\.specialArgs\\.s' is not of the expected type: expected type 'int' but value \"S\" is of type 'string'$";
        };
      };
      # The lint refuses what the engine refuses before merging. An unknown `_module.<x>` is no lint
      # finding (`./tests/module-key.nix`): both engines refuse or absorb it alike.
      test-module-special-args-refused-by-lint = {
        expr = withControl (viaLint readerC0) [ ] (viaLint {
          config._module.specialArgs.z = 1;
        });
        expectedError = {
          type = "ThrownError";
          msg = specialArgsMsg "/real/L\\.nix";
        };
      };
      test-module-non-attrset-refused-by-lint = {
        expr = withControl (viaLint readerC0) [ ] (viaLint {
          config._module = 5;
        });
        expectedError = {
          type = "ThrownError";
          msg = nonAttrModuleMsg "/real/L\\.nix";
        };
      };
      # A NESTED TREE'S FINDING IS REFUSED BY NAME UNDER A `freeformType` TOO. `nest.z` has an
      # associated option (`nest`, whose declared type is a lax moduleTree that drops `z`), so it is
      # outside the freeform type's domain: it can be neither absorbed nor dropped silently, and at
      # `check = true` it is refused, naming the finding's own absolute path.
      test-nested-finding-refused-under-a-freeformtype-names-its-path = {
        expr = realize {
          check = true;
          modules = [
            {
              config._module.freeformType = t.lazyAttrsOf t.anything;
              options.nest = gm.mkOption { type = laxNest; };
            }
            laxNestDef
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `nest\\.z' is not declared by the nested tree that owns it$";
        };
      };
      # THE FRAME OF THAT PATH. A finding is ABSOLUTE (the nested eval ran at `prefix = abs`), so the
      # refusal names it as is: at `prefix = [ "sub" ]` the message reads `sub.nest.z`, never
      # `sub.sub.nest.z`. At `prefix = [ ]` the two frames coincide, which is why the cell above
      # cannot see a message that prepends `prefix` a second time and this one can.
      test-nested-finding-refusal-is-not-prefixed-twice = {
        expr = realize {
          check = true;
          prefix = [ "sub" ];
          modules = [
            { options.nest = gm.mkOption { type = laxNest; }; }
            laxNestDef
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `sub\\.nest\\.z' is not declared by the nested tree that owns it$";
        };
      };
    };

    # A redeclared option whose two types do not merge is refused BY NAME. The message is the whole
    # of what the author gets — there is no bad intermediate to inspect, because the point of the
    # rule is that one is never built.
    #
    # ★ EVERY PATTERN HERE IS ANCHORED `^…$`, for the reason stated below the sub-protocol cells.
    # These messages DO carry ERE metacharacters — the parenthesised type pair, and the `.` in every
    # file name — so each is escaped and the anchors are left to carry only the ends.
    # A TYPEDEF'S STATED FOLD: a definition outside the type is blamed on its file
    # before the fold, `merge loc` no function is refused before `defs` is applied, and a result
    # outside the type is refused naming the type's `merge`, in gen-merge and through a nixpkgs mount.
    flake.testsError.typedef-merge =
      let
        tally = m: gm.types.typedef { merge = m; } "tally" builtins.isInt;
        sum = _loc: defs: builtins.foldl' (a: d: a + d.value) 0 defs;
        defined =
          ty: vs:
          (gm.evalModuleTree { } (
            [ { options.o = gm.mkOption { type = ty; }; } ]
            ++ map (v: {
              _file = "${toString v}.nix";
              config.o = v;
            }) vs
          )).config.o;
        mounted =
          ty: vs:
          (nixpkgsLib.evalModules {
            modules = [ { options.o = nixpkgsLib.mkOption { type = ty; }; } ] ++ map (v: { config.o = v; }) vs;
          }).config.o;
      in
      {
        test-a-definition-outside-the-type-is-blamed-on-its-file = {
          expr = defined (tally sum) [
            2
            "a"
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `o' is not of type `tally', in `a\\.nix': expected type 'tally' but value \"a\" is of type 'string'$";
          };
        };
        test-a-merge-whose-location-application-is-no-function-is-refused = {
          expr = defined (tally (_: 3)) [
            2
            3
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `o' has a type `tally' whose `merge', applied to the location, is of type `int', not a function of the definitions$";
          };
        };
        test-a-result-outside-the-type-names-the-merge = {
          expr = defined (tally (_: _: "x")) [
            2
            3
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `o' has a type `tally' whose `merge' returned a value outside it: expected type 'tally' but value \"x\" is of type 'string'$";
          };
        };
        test-mounted-a-result-outside-the-type-names-the-merge = {
          expr = mounted (tally (_: _: "x")) [
            2
            3
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `o' has a type `tally' whose `merge' returned a value outside it: expected type 'tally' but value \"x\" is of type 'string'$";
          };
        };
        # gen-types owns the message; this library pins only that its `typedef` door refuses
        test-a-name-in-the-options-place-is-refused-by-gen-types-typedef = {
          expr = gm.types.typedef "tally" builtins.isInt;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-types: typedef: ";
          };
        };
      };
    # ONE MARK, TWO TYPES (U1 landing gate C2): two types sharing one mark and differing at a sealed
    # component are refused with that reason, never "mint to different constructions" (the distinct-mark
    # refusal, pinned beside them).
    flake.testsError.shared-mark-refusal =
      let
        t = gm.types;
        algebra = genTypesFlake.inputs.gen-algebra.lib;
        identity = genTypesFlake.inputs.gen-identity.lib;
        its =
          args:
          algebra.mkIntensional identity.hashIdentity {
            revision = "r1";
            members.stitch = a: v: builtins.isInt v && v >= a.lo && v <= a.hi;
          } "stitch" args;
      in
      {
        test-two-lambda-predicates-name-the-shared-mark = {
          expr = declaredTwice (t.typedef { } "even" (v: builtins.bitAnd v 1 == 0)) (
            t.typedef { } "even" (v: builtins.bitAnd v 1 == 0)
          );
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `x' is declared with types that do not merge \\(`even' and `even', which mint one identity and differ at a sealed component \\(a caller-supplied predicate or a registered construction\\) that identity is blind to, where two separately written predicates cannot be compared: declare one binding, or register the predicate \\(gen-algebra `mkIntensional`\\) so that two constructions of it decide\\); declared in a\\.nix, b\\.nix$";
          };
        };
        test-two-registered-terms-name-the-shared-mark = {
          expr =
            declaredTwice
              (t.typedef { } "stitched" (its {
                lo = 1;
                hi = 9;
              }))
              (
                t.typedef { } "stitched" (its {
                  lo = 1;
                  hi = 10;
                })
              );
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `x' is declared with types that do not merge \\(`stitched' and `stitched', which mint one identity and differ at a sealed component \\(a caller-supplied predicate or a registered construction\\) that identity is blind to, and their sealed subjects decide them two types\\); declared in a\\.nix, b\\.nix$";
          };
        };
        # the distinct-mark refusal keeps its own reason
        test-two-marks-keep-the-distinct-construction-reason = {
          expr = declaredTwice (t.struct "s" { a = t.str; }) (t.struct "s" { a = t.int; });
          expectedError = {
            type = "ThrownError";
            msg = "which mint to different constructions";
          };
        };
      };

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

    flake.testsError.declaration-merge = {
      # The message names the option, the two types that could not be combined, and the files that
      # declared them: an author who is told only "types do not merge" still has to find both.
      test-unmergeable-redeclaration-refused-by-name = {
        expr = declaredTwice t.str t.int;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(`string' and `int'\\); declared in a\\.nix, b\\.nix$";
        };
      };
      # The refusal belongs to the option, as nixpkgs' `mergeOptionDecls` throw does: its record
      # refuses at WHNF, and an unrelated option's value serves
      # (`decl-merge.test-a-type-clash-leaves-an-unrelated-options-value-readable`).
      test-unmergeable-redeclaration-refuses-a-read-of-its-option-record = {
        expr =
          builtins.seq
            (gm.evalModuleTree { } [
              {
                _file = "a.nix";
                options.x = gm.mkOption { type = t.str; };
              }
              {
                _file = "b.nix";
                options.x = gm.mkOption { type = t.int; };
              }
              {
                options.q = gm.mkOption {
                  type = t.str;
                  default = "q";
                };
              }
            ]).options.x
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(`string' and `int'\\); declared in a\\.nix, b\\.nix$";
        };
      };
      # A mixed nixpkgs/gen union whose members do not merge pairwise keeps GEN's named reason in
      # both orders. The rebuilt nixpkgs `either` relation answers nothing for this pair, so gen's own
      # member-wise relation decides, and `tryEval` alone could not tell this reason from an abort.
      test-mixed-union-members-that-do-not-merge-keep-gen-reason-np-first = {
        expr = declaredTwice (nixpkgsLib.types.either nixpkgsLib.types.int nixpkgsLib.types.bool) (
          t.either t.int (t.listOf t.int)
        );
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(`either' and `either', whose members do not merge pairwise\\); declared in a\\.nix, b\\.nix$";
        };
      };
      test-mixed-union-members-that-do-not-merge-keep-gen-reason-gen-first = {
        expr = declaredTwice (t.either t.int (t.listOf t.int)) (
          nixpkgsLib.types.either nixpkgsLib.types.int nixpkgsLib.types.bool
        );
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(`either' and `either', whose members do not merge pairwise\\); declared in a\\.nix, b\\.nix$";
        };
      };
      # A definition no member accepts, under a mixed nixpkgs/gen `either int bool`, is refused
      # with the nixpkgs × nixpkgs twin's text in both orders, because the declared type IS nixpkgs'
      # record. Where nixpkgs' declaration comes first, base read gen's own fold refusal ("no single
      # `either' member accepts") off the gen record it built.
      test-mixed-union-bad-definition-has-the-twin-text-np-first =
        let
          npE = nixpkgsLib.types.either nixpkgsLib.types.int nixpkgsLib.types.bool;
        in
        {
          expr =
            (gm.evalModuleTree { } [
              { options.x = gm.mkOption { type = npE; }; }
              { options.x = gm.mkOption { type = t.either t.int t.bool; }; }
              { x = "s"; }
            ]).config.x;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `x' is not of type `signed integer or boolean'\\. TypeError: The option `x` is neither a value of type `signed integer` nor `boolean`";
          };
        };
      test-mixed-union-bad-definition-has-the-twin-text-gen-first =
        let
          npE = nixpkgsLib.types.either nixpkgsLib.types.int nixpkgsLib.types.bool;
        in
        {
          expr =
            (gm.evalModuleTree { } [
              { options.x = gm.mkOption { type = t.either t.int t.bool; }; }
              { options.x = gm.mkOption { type = npE; }; }
              { x = "s"; }
            ]).config.x;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `x' is not of type `signed integer or boolean'\\. TypeError: The option `x` is neither a value of type `signed integer` nor `boolean`";
          };
        };
      # THE PARAMETRIC ARM. A gen-types parametric leaf's `typeMergeRel` decides by MINTED
      # CONSTRUCTION, not by name, and two same-named `enum`s over different value sets now merge to
      # their union (the value cells are in ./tests/decl-merge.nix). What still refuses says WHICH of
      # two things is missing: a law for the two constructions, though both payloads are readable, or
      # a readable payload at all. The messages show the names matching while the pair does not merge,
      # which is what distinguishes this arm from the one above.
      test-parametric-redeclaration-without-a-law-names-the-constructor = {
        expr = declaredTwice (t.struct "s" { a = t.str; }) (t.struct "s" { a = t.int; });
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(`s' and `s', which mint to different constructions, and gen-merge has no reconciliation law for `struct'\\); declared in a\\.nix, b\\.nix$";
        };
      };
      test-parametric-redeclaration-across-constructors-names-both = {
        expr = declaredTwice (t.enum "e" [ "a" ]) (t.struct "e" { a = t.str; });
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(`e' and `e', which mint to different constructions, and gen-merge has no reconciliation law between `enum' and `struct'\\); declared in a\\.nix, b\\.nix$";
        };
      };
      # ★ THE READ IS TOTAL. A sealed partner has no payload `payloadOf` can certify, and the reader
      # refuses it by `throw`; the refusal a declarer sees must still be THIS library's, naming the
      # pair, and never the reader's. RED against a relation calling `payloadOf` unguarded, whose
      # message is gen-types' "has no readable construction payload".
      test-enum-against-a-sealed-partner-keeps-this-librarys-refusal = {
        expr = declaredTwice (t.enum "e" [ "a" ]) (t.typedef' "e" (_: null));
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(`e' and `e', which mint to different constructions and carry no readable component values to reconcile\\); declared in a\\.nix, b\\.nix$";
        };
      };
      # The path is the FULL option path, and the file list is EVERY declaring file rather than the
      # two the merge happened to be holding: the list folds from the last declaration back, so
      # `c.nix` against `b.nix` refuses first and `a.nix` is party to no refusing step, and a message
      # naming only the pair at the point of refusal would send the author to two of the three
      # modules they have to reconcile.
      test-refusal-names-the-full-path-and-every-declaring-file = {
        expr =
          (gm.evalModuleTree { } [
            {
              _file = "a.nix";
              options.rack.slot = gm.mkOption { type = t.str; };
            }
            {
              _file = "b.nix";
              options.rack.slot = gm.mkOption { type = t.str; };
            }
            {
              _file = "c.nix";
              options.rack.slot = gm.mkOption { type = t.int; };
            }
          ]).options.rack.slot.type.name;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `rack\\.slot' is declared with types that do not merge \\(`string' and `int'\\); declared in a\\.nix, b\\.nix, c\\.nix$";
        };
      };
      # INSIDE A SUBMODULE the engine runs with a non-empty `prefix`, so the loc the merge reports
      # is prefixed while the modules it is looking the declaration up in are not. The message has
      # to name the OUTER path and the INNER files: `host.inner`, declared in the submodule's own
      # two modules and not in the one that declared `host`. Mismatch the two and the path survives
      # while the file list comes back empty, which is a refusal that names half of what it needs.
      test-refusal-inside-a-submodule-names-outer-path-and-inner-files = {
        expr = realize (subHost t.int 7);
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `host\\.inner' is declared with types that do not merge \\(`string' and `int'\\); declared in sub-a\\.nix, sub-b\\.nix$";
        };
      };
      # LIVE CONTROLS, same run, same skeletons: a pair the algebra DOES merge is not refused — at
      # the root, where the merged declaration answers with the algebra's type, and inside the
      # submodule, where it evaluates to a value. Without them the cells above are consistent with a
      # declaration path that refuses every redeclaration.
      test-mergeable-redeclaration-is-not-refused-control = {
        expr = declaredTwice t.str t.str;
        expected = "string";
      };
      test-mergeable-redeclaration-in-a-submodule-control = {
        expr = cfg (subHost t.str "B");
        expected = {
          host = {
            inner = "B";
          };
        };
      };
    };

    # `attrs` — THE NULLARY CONTAINER'S TWO REFUSALS AND ITS NAME COLLISION.
    #
    # ★★ EVERY CELL HERE READS THE MESSAGE BECAUSE THE BIT DOES NOT DISCRIMINATE. Before the type
    # was constructed the engine refused all three of these inputs too — a rejected definition, a
    # same-key collision and a redeclaration against the other spelling — and two of the three threw
    # `has conflicting definitions`, which a `tryEval` failure bit cannot tell from the refusals
    # below. A cell asserting only that it threw passes on the unrepaired tree.
    flake.testsError.attrs-container = {
      # A DEFINITION THE TYPE CANNOT CONSUME IS REFUSED BEFORE THE FOLD, and the refusal names the
      # FILE. That last conjunct is the whole cell: the pre-construction refusal was catchable and
      # named both the option and `attrs`, and named no file, so every other conjunct here was
      # already satisfied by the state this cell exists to exclude.
      test-attrs-rejected-definition-refuses-naming-the-file = {
        expr = realize {
          modules = [
            { options.x = gm.mkOption { type = t.attrs; }; }
            {
              _file = "a.nix";
              x = "not-an-attrset";
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has definitions `attrs' cannot consume \\(a\\.nix\\)$";
        };
      };
      # THE SAME INPUT ONE TYPE OVER REFUSES THE SAME WAY. `attrsOf` once indexed the definition by
      # key without asking its domain first, so the interpreter answered with a raw `TypeError`
      # naming neither the option nor the file. Every structural container now checks its domain
      # through the one binding `attrs` uses (`refusingOutside`), so the two refusals differ only in
      # the type they name; the per-member cells are the `structural-domain` group.
      test-attrsOf-on-the-same-input-refuses-naming-the-file = {
        expr = realize {
          modules = [
            { options.x = gm.mkOption { type = t.attrsOf t.int; }; }
            {
              _file = "a.nix";
              x = "not-an-attrset";
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has definitions `attrsOf' cannot consume \\(a\\.nix\\)$";
        };
      };
      # A SURVIVING SAME-KEY DISAGREEMENT IS AN UNRESOLVED AMBIGUITY, NOT AN OVERRIDE (ADR-0029): the
      # priority pass has already resolved every intended override by the time this fold runs, and
      # these definitions disagree. nixpkgs' `//` keeps one value silently; this is the recorded
      # divergence (ADR-0039's exception). The message names the KEY, which is the part the author has
      # to go and reconcile and the part the engine's own `has conflicting definitions` never carried.
      test-attrs-same-key-collision-refuses-naming-the-key = {
        expr = realize {
          modules = [
            { options.x = gm.mkOption { type = t.attrs; }; }
            {
              _file = "a.nix";
              x.a = 1;
            }
            {
              _file = "b.nix";
              x.a = 2;
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has `attrs' definitions that set `a' to different values \\(b\\.nix, a\\.nix\\)$";
        };
      };
      # A FUNCTION AT A SHARED KEY, WRITTEN AT EACH SITE, CANNOT BE SHOWN TO AGREE: `==` compares
      # functions by identity, so two lambdas of one text are unequal on every evaluator. The
      # refusal says so rather than calling them different values, which is all the author can
      # act on: bind the function once and write that binding at both sites.
      test-attrs-two-written-functions-refuse-naming-the-function-case = {
        expr = realize {
          modules = [
            { options.x = gm.mkOption { type = t.attrs; }; }
            {
              _file = "a.nix";
              x.a = n: n;
            }
            {
              _file = "b.nix";
              x.a = n: n;
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has `attrs' definitions that set `a' to a function, and Nix compares functions only by identity, so these cannot be shown to agree \\(b\\.nix, a\\.nix\\)$";
        };
      };
      # A FUNCTION AGAINST A NON-FUNCTION IS SHOWN TO DISAGREE: no function equals an int, so the
      # pair is a disagreement like any other, and "bind it once" is not its remedy. Only a pair of
      # functions gets the function text.
      test-attrs-function-against-an-int-refuses-as-different-values = {
        expr = realize {
          modules = [
            { options.x = gm.mkOption { type = t.attrs; }; }
            {
              _file = "a.nix";
              x.a = 1;
            }
            {
              _file = "b.nix";
              x.a = n: n;
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has `attrs' definitions that set `a' to different values \\(b\\.nix, a\\.nix\\)$";
        };
      };
      # A NESTED DISAGREEMENT IS A DISAGREEMENT AT THE TOP KEY. nixpkgs' `//` keeps the first file's
      # `{ p = 1; }` and drops `{ q = 2; }` without a word, which is the silent value this fold
      # refuses (ADR-0039's exception): `attrs` has no element type, so `a` is one value, not a
      # tree to merge.
      test-attrs-nested-disagreement-refuses-at-the-top-key = {
        expr = realize {
          modules = [
            { options.x = gm.mkOption { type = t.attrs; }; }
            {
              _file = "a.nix";
              x.a.p = 1;
            }
            {
              _file = "b.nix";
              x.a.q = 2;
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has `attrs' definitions that set `a' to different values \\(b\\.nix, a\\.nix\\)$";
        };
      };
      # THE NAME COLLISION, END TO END, IN BOTH ORDERS. A redeclaration step asks the EARLIER
      # declaration's gen-native relation first and otherwise lets the LATER one decide, so gen's
      # `attrs` answers its foldless partner whichever module declares it: first (the veto arm meets
      # both operands) or second (`mergeTypesBy` meets the partner). The answer is gen's `attrs` fold
      # met with the partner's check, `nullaryRel`'s convention for a raw foreign partner (G11).
      test-attrs-redeclared-against-the-shadowed-predicate-merges = {
        expr = declaredTwice t.attrs attrsCompletedLeaf;
        expected = "attrs";
      };
      test-attrs-redeclared-against-the-foreign-spelling-merges = {
        expr = declaredTwice t.attrs nixpkgsLib.types.attrs;
        expected = "attrs";
      };
      test-attrs-redeclared-after-the-foreign-spelling-merges = {
        expr = declaredTwice nixpkgsLib.types.attrs t.attrs;
        expected = "attrs";
      };
      test-attrs-redeclared-after-the-shadowed-predicate-merges = {
        expr = declaredTwice attrsCompletedLeaf t.attrs;
        expected = "attrs";
      };
      # A refusal the DECIDING relation words is that relation's text, deciding type first.
      test-a-relation-worded-refusal-names-the-deciding-type-first = {
        expr =
          declaredTwice
            (gm.evalModuleTree { check = false; } [ { options.known = gm.mkOption { type = t.str; }; } ]).type
            (t.submodule { options.known = gm.mkOption { type = t.str; }; });
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(`submodule' reading every definition as a module, and a `submodule' reading an attribute-set definition as config\\); declared in a\\.nix, b\\.nix$";
        };
      };
      # LIVE CONTROL, same run and same helper — an `expected` cell in an `expectedError` output on
      # purpose, exactly as the `declaration-merge` group's controls are. `attrs` against ITSELF
      # merges, so the two cells above read the partner's foldlessness rather than the shared name.
      # A relation refusing every same-named partner passes both of them and breaks the ordinary
      # redeclaration every consumer hits.
      test-attrs-redeclared-against-itself-merges-control = {
        expr = declaredTwice t.attrs t.attrs;
        expected = "attrs";
      };
    };

    # THE SUBMODULE'S DOOR THROUGH THE DIRECT FOLD. An `attrsOf (submodule …)`
    # at the root folds the key walk's records, so the element's door tests the records' definitions,
    # and names the element's option and every file outside its domain, in the order the split would
    # hand them. An element's own throw is the element's, through the same branch. The value cells
    # are `ci/tests/direct-fold.nix`.
    flake.testsError.direct-fold =
      let
        users =
          defs:
          realize {
            modules = [
              {
                options.users = gm.mkOption {
                  type = t.attrsOf (
                    t.submodule {
                      options.uid = gm.mkOption {
                        type = t.int;
                        default = 0;
                      };
                    }
                  );
                  default = { };
                };
              }
            ]
            ++ defs;
          };
        at = file: v: {
          _file = file;
          config.users = v;
        };
        refuses = files: {
          type = "ThrownError";
          msg = "^gen-merge: option `users.u0' has definitions `submodule' cannot consume \\(${files}\\)$";
        };
      in
      {
        test-an-element-outside-the-domain-is-refused-by-name = {
          expr = users [ (at "/p/F.nix" { u0 = 5; }) ];
          expectedError = refuses "/p/F\\.nix";
        };
        test-every-file-outside-the-domain-is-named = {
          expr = users [
            (at "/p/F.nix" { u0 = 5; })
            (at "/p/G.nix" { u0 = 6; })
          ];
          expectedError = refuses "/p/G\\.nix, /p/F\\.nix";
        };
        test-a-file-inside-the-domain-is-not-named = {
          expr = users [
            (at "/p/F.nix" { u0 = 5; })
            (at "/p/G.nix" { u0.uid = 1; })
          ];
          expectedError = refuses "/p/F\\.nix";
        };
        test-an-element-s-own-throw-is-its-own = {
          expr = users [
            (at "/p/F.nix" { u0 = throw "an element's own throw"; })
            (at "/p/G.nix" { u1.uid = 7; })
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^an element's own throw$";
          };
        };
      };

    # A STRUCTURAL CONTAINER REFUSES A DEFINITION OUTSIDE ITS DOMAIN BY NAME, BEFORE ITS FOLD RUNS
    # (`refusingOutside`, lib/types.nix). Before it did, `listOf`/`attrsOf`/`lazyAttrsOf` aborted in
    # the interpreter (`TypeError`, escaping `tryEval`, naming neither option nor file),
    # `deferredModule` accepted the value silently, and `submodule` refused with the module
    # reader's text, which names neither. Every pattern is anchored `^…$`, so each cell reads the
    # option, the type and the file, and the reader's text cannot pass it.
    flake.testsError.structural-domain =
      let
        defined =
          ty: defs:
          realize {
            modules = [ { options.o = gm.mkOption { type = ty; }; } ] ++ defs;
          };
        at = file: v: {
          _file = file;
          o = v;
        };
        refuses = o: ty: file: {
          type = "ThrownError";
          msg = "^gen-merge: option `${o}' has definitions `${ty}' cannot consume \\(${file}\\)$";
        };
        sub = t.submodule {
          options.a = gm.mkOption {
            type = t.int;
            default = 0;
          };
        };
      in
      {
        test-listOf-refuses-a-non-list-definition = {
          expr = defined (t.listOf t.int) [ (at "/p/F.nix" 5) ];
          expectedError = refuses "o" "listOf" "/p/F\\.nix";
        };
        test-attrsOf-refuses-a-non-attrset-definition = {
          expr = defined (t.attrsOf t.int) [ (at "/p/F.nix" 5) ];
          expectedError = refuses "o" "attrsOf" "/p/F\\.nix";
        };
        test-lazyAttrsOf-refuses-a-non-attrset-definition = {
          expr = defined (t.lazyAttrsOf t.int) [ (at "/p/F.nix" [ 1 ]) ];
          expectedError = refuses "o" "lazyAttrsOf" "/p/F\\.nix";
        };
        test-deferredModule-refuses-a-non-module-definition = {
          expr = defined t.deferredModule [ (at "/p/F.nix" 5) ];
          expectedError = refuses "o" "deferredModule" "/p/F\\.nix";
        };
        test-submodule-refuses-a-non-module-definition-naming-option-and-file = {
          expr = defined sub [ (at "/p/F.nix" 5) ];
          expectedError = refuses "o" "submodule" "/p/F\\.nix";
        };
        # THE FORCED-CONDITION LEAK. `mkForce (mkIf false …)` survives
        # discharge as the `mkIf` record itself, and wins on priority, so the fold is handed a set
        # where it expects a list. The guard reads the definitions AFTER discharge — where nixpkgs'
        # `checkedAndMerged` reads `defsFinal` — so only the leaking file is named, not `G.nix`,
        # whose definition lost on priority.
        test-listOf-refuses-a-forced-condition-leak = {
          expr = defined (t.listOf t.int) [
            (at "/p/F.nix" (gm.mkForce (gm.mkIf false [ 1 ])))
            (at "/p/G.nix" [ 2 ])
          ];
          expectedError = refuses "o" "listOf" "/p/F\\.nix";
        };
        test-listOf-submodule-refuses-a-forced-condition-leak = {
          expr = defined (t.listOf sub) [
            (at "/p/F.nix" (gm.mkForce (gm.mkIf false [ { a = 1; } ])))
            (at "/p/G.nix" [ { a = 2; } ])
          ];
          expectedError = refuses "o" "listOf" "/p/F\\.nix";
        };
        # THE NESTED POSITION: the inner container's fold is reached through the element path, so
        # the location is the element's and the type named is the inner one.
        test-nested-listOf-in-attrsOf-refuses-at-the-key = {
          expr = defined (t.attrsOf (t.listOf t.int)) [ (at "/p/F.nix" { k = 5; }) ];
          expectedError = refuses "o\\.k" "listOf" "/p/F\\.nix";
        };
        # The index is nixpkgs `listOf`'s segment, `[definition n-entry m]`.
        test-nested-attrsOf-in-listOf-refuses-at-the-index = {
          expr = defined (t.listOf (t.attrsOf t.int)) [ (at "/p/F.nix" [ 5 ]) ];
          expectedError = refuses ''o\."\[definition 1-entry 1\]"'' "attrsOf" "/p/F\\.nix";
        };
      };

    # The DEFINITION-side twin of `declaration-merge` above. Two equal-priority `freeformType`
    # contributions used to be resolved by taking the last: the loser was destroyed and no channel
    # said so, and where the pair was UNMERGEABLE the engine threw about the AUTHOR'S KEY — in one
    # presentation order only — for a fault living in the freeform declarations. The selection now
    # folds through `mergeTypes` and a `null` answer is a named refusal, exactly as one plane over.
    #
    # ★ TWO ORDERS, TWO REGEXES, DELIBERATELY. `mergeTypesReason` reports the pair in the order it
    # was asked, and the file list is in fold order for the same reason `declaringSitesAt` reports
    # in authored order. A cell asserting ONE message for both orders would go red against a correct
    # build, so the per-order patterns ARE the discrimination rather than a duplication of it.
    #
    # ★ EVERY PATTERN HERE IS ANCHORED `^…$`. These messages carry ERE metacharacters — the
    # parenthesised reason clause and the backquoted type names' surrounding punctuation — so each
    # is escaped and the anchors carry only the ends.
    flake.testsError.freeform-selection = {
      # Asserting the MESSAGE, not that it threw: the old site threw here too, in this order, about
      # `x'. A bare throw assertion cannot separate the two.
      test-unmergeable-freeform-pair-refused-by-name = {
        expr = realize {
          modules = [
            ffStrA
            ffIntB
            ffUseX
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the freeform type is defined with types that do not merge \\(`attrsOf' over `string' and `attrsOf' over `int', whose element types do not merge: `string' and `int'\\); defined in A, B$";
        };
      };
      # The reverse order. This is the one that did not throw at all — it returned `{ x = "s"; }` by
      # discarding `attrsOf str` — so it is what fails if the refusal is order-dependent.
      test-unmergeable-freeform-pair-refused-in-the-reverse-order = {
        expr = realize {
          modules = [
            ffIntB
            ffStrA
            ffUseX
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the freeform type is defined with types that do not merge \\(`attrsOf' over `int' and `attrsOf' over `string', whose element types do not merge: `int' and `string'\\); defined in B, A$";
        };
      };
      # The SECOND feeder, same pair. `_module.freeformType` reaches the selection as N definitions
      # rather than as one `recursiveUpdate` result, so these two cells are what fail if the
      # selection is fixed and the collapse above it is not.
      test-unmergeable-module-freeform-pair-refused-by-name = {
        expr = realize {
          modules = [
            ffModStrA
            ffModIntB
            ffUseX
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the freeform type is defined with types that do not merge \\(`attrsOf' over `string' and `attrsOf' over `int', whose element types do not merge: `string' and `int'\\); defined in A, B$";
        };
      };
      test-unmergeable-module-freeform-pair-refused-in-the-reverse-order = {
        expr = realize {
          modules = [
            ffModIntB
            ffModStrA
            ffUseX
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the freeform type is defined with types that do not merge \\(`attrsOf' over `int' and `attrsOf' over `string', whose element types do not merge: `int' and `string'\\); defined in B, A$";
        };
      };
      # THE FILE LIST IS EVERY CONTRIBUTOR, NOT THE PAIR HOLDING THE REFUSAL. The fold starts from
      # the LAST winner, so it refuses at its first step — `attrsOf str` from `A` against `attrsOf
      # int` from `B` — and `ffSubA`'s `A` is named anyway, undeduplicated and in fold order, because
      # it is a module the author still has to reconcile. Same convention, and same reason, as
      # `test-refusal-names-the-full-path-and-every-declaring-file` above.
      test-freeform-refusal-names-every-contributing-file = {
        expr = realize {
          modules = [
            ffSubA
            ffStrA
            ffIntB
            ffUseK
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the freeform type is defined with types that do not merge \\(`attrsOf' over `string' and `attrsOf' over `int', whose element types do not merge: `string' and `int'\\); defined in A, A, B$";
        };
      };
      # The runner is not uniformly throwing: the same fixture vocabulary, one contribution, returns
      # a value. The mergeable-pair and priority arms live in `ci/tests/merge.nix`, which is where a
      # cell asserting a VALUE belongs.
      test-control-a-single-freeform-contribution-returns-a-value = {
        expr = cfg {
          modules = [
            ffSubA
            ffUseK
          ];
        };
        expected = {
          k = {
            a = "a";
          };
        };
      };
    };

    # The VALUE-plane twin of `freeform-selection` above, one file over in the vocabulary.
    # `anything`'s non-structural arm ended `prelude.last vals`: two UNEQUAL
    # equal-priority definitions returned ONE of them and destroyed the other in silence, where
    # nixpkgs' `anything.merge` reaches `mergeEqualOption` and THROWS. Reproduced against the pinned
    # nixpkgs before the edit: `"x"` vs `"y"` returned a value here and refused there. The arm now
    # consults `mergeLeaf`, this engine's own agree-or-refuse leaf fold — the same relation `raw`
    # and every no-`.merge` leaf already fold by.
    #
    # ★ ASSERTING THE MESSAGE, NOT THAT IT THREW. The old site did not throw AT ALL on any of these,
    # so a bare `tryEval` cell would be satisfied by the defect's own successful answer; and the
    # nested cell's whole subject is WHICH path the refusal names, which `tryEval` discards.
    #
    # ★ EVERY PATTERN IS ANCHORED `^…$` and the option paths carry `.`, an ERE metacharacter, so the
    # separators are escaped and the anchors carry only the ends.
    flake.testsError.anything-scalar-tie = {
      test-unequal-scalar-pair-refused-by-name = {
        expr = realize {
          modules = [
            anyDecl
            anyStrA
            anyStrB
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `B': \"y\"\n- In `A': \"x\"$";
        };
      };
      # The reverse order. Both orders SUCCEEDED before, with two DIFFERENT wrong answers — defs
      # reach the fold in reverse module order, so `last` returned `"x"` for `[A B]` and `"y"` for
      # `[B A]`. A one-order cell would only ever have caught half of it.
      test-unequal-scalar-pair-refused-in-the-reverse-order = {
        expr = realize {
          modules = [
            anyDecl
            anyStrB
            anyStrA
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `A': \"x\"\n- In `B': \"y\"$";
        };
      };
      # THE DESCENT NAMES THE FULL PATH. The tie is under two attrset levels, reached through the
      # arm's own per-key recursion, and the refusal names `o.svc.k` rather than the option root.
      # This is the cell that fails if the arm refuses but the recursion drops `loc` — which the old
      # fold did, taking neither `loc` nor `file` past its own door.
      test-nested-scalar-tie-names-the-full-path = {
        expr = realize {
          modules = [
            anyDecl
            {
              _file = "A";
              o.svc = {
                k = "x";
                keep = "same";
              };
            }
            {
              _file = "B";
              o.svc = {
                k = "y";
                keep = "same";
              };
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o\\.svc\\.k' has conflicting definitions:\n- In `B': \"y\"\n- In `A': \"x\"$";
        };
      };
      # A HETEROGENEOUS pair. nixpkgs refuses this through a different arm — `commonType` fails
      # before any merge function is chosen, with "conflicting option types" — so this cell records
      # that gen-merge refuses the same shape and says which words it uses, rather than leaving a
      # reader to assume the two libraries' messages coincide. It used to return `1`.
      test-heterogeneous-scalar-pair-refused-by-name = {
        expr = realize {
          modules = [
            anyDecl
            {
              _file = "A";
              o = 1;
            }
            {
              _file = "B";
              o = "one";
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `B': \"one\"\n- In `A': 1$";
        };
      };
      # ★★ A STATED DIVERGENCE FROM THE FOREIGN PROTOCOL, ASSERTED RATHER THAN INHERITED.
      # FUNCTIONS reach this arm, because gen-merge ships no `lambda` arm for
      # `anything` — the type's own header declares that absence. nixpkgs has one: it applies the
      # definitions POINTWISE and merges the results, so two functions AGREEING at every argument
      # give it a value (measured at the pinned rev: `"v"`). Here the arm is agree-or-refuse and
      # Nix's `==` answers `false` for any two lambdas — even for the same lambda — so agreement is
      # not observable and this refuses. It is stricter than nixpkgs, and strictly better than the
      # `prelude.last` selection it replaced, which returned one function and destroyed the other
      # in silence. These two cells record WHAT IS; whether `anything` should compose functions is
      # a design question filed on its own, and closing it is what turns them red.
      test-pointwise-agreeing-function-definitions-refused-though-nixpkgs-composes = {
        expr = realize {
          modules = [
            anyDecl
            anyFnA
            anyFnAgreeB
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `B': <a lambda>\n- In `A': <a lambda>$";
        };
      };
      # The control that keeps the cell above honest about its subject. Both arms refuse, and with
      # the SAME message — which is the finding, not a duplication of it: agreement changes nothing
      # here, where in nixpkgs it is the whole difference between a value and a refusal.
      test-disagreeing-function-definitions-refused-with-the-same-message = {
        expr = realize {
          modules = [
            anyDecl
            anyFnA
            anyFnDisagreeB
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `B': <a lambda>\n- In `A': <a lambda>$";
        };
      };
      # The runner is not uniformly throwing on this vocabulary: one definition attempts no merge
      # and returns a value. The equal-pair and priority arms are VALUE assertions and live in
      # `ci/tests/merge.nix`, which is where a cell asserting a value belongs.
      test-control-a-single-anything-definition-returns-a-value = {
        expr = cfg {
          modules = [
            anyDecl
            anyStrA
          ];
        };
        expected = {
          o = "x";
        };
      };
    };

    # `anything`'s KEY SET IS STRICT, as nixpkgs' is. Its attrset arm keeps a key only if a
    # definition survives discharge there, so it forces every definition at the node to WHNF, and reading one
    # key throws where a definition BESIDE it throws. The value cells (`ci/tests/anything-nested-properties.nix`)
    # pin the discharge; these pin the price, on both engines, through the three shapes those cells use.
    # RED: the old per-key recursion was lazy in the key set and served `"fine"`.
    flake.testsError.anything-nested-properties =
      let
        shapes = L: {
          anything = L.types.anything;
          attrsOf = L.types.attrsOf L.types.anything;
          lazyAttrsOf = L.types.lazyAttrsOf L.types.anything;
        };
        wrap = s: v: if s == "anything" then v else { x = v; };
        unwrap = s: v: if s == "anything" then v else v.x;
        defs = bad: [
          { fine = "fine"; }
          {
            bad = if bad then throw "anything-nested-properties: the definition beside the key read" else "b";
          }
        ];
        modules =
          L: s: bad:
          [ { options.o = L.mkOption { type = (shapes L).${s}; }; } ]
          ++ map (v: { config.o = wrap s v; }) (defs bad);
        gen = s: bad: (unwrap s (gm.evalModuleTree { } (modules gm s bad)).config.o).fine;
        nixpkgs =
          s: bad: (unwrap s (nixpkgsLib.evalModules { modules = modules nixpkgsLib s bad; }).config.o).fine;
        refused = {
          type = "ThrownError";
          msg = "^anything-nested-properties: the definition beside the key read$";
        };
        cells = s: {
          "test-${s}-gen-forces-the-sibling-definition" = {
            expr = gen s true;
            expectedError = refused;
          };
          "test-${s}-nixpkgs-forces-the-sibling-definition" = {
            expr = nixpkgs s true;
            expectedError = refused;
          };
          # LIVE CONTROL, same run: the sibling defined, the key read is served on both engines
          "test-${s}-control-a-defined-sibling-serves-the-key" = {
            expr = {
              gen = gen s false;
              nixpkgs = nixpkgs s false;
            };
            expected = {
              gen = "fine";
              nixpkgs = "fine";
            };
          };
        };
      in
      cells "anything" // cells "attrsOf" // cells "lazyAttrsOf";

    # `anything` carries a value carrying `__mint` WHOLE, by `mergeLeaf` (lib/types.nix), so two
    # minted definitions are agree-or-refuse over the whole value and a conflict is named AT THE
    # OPTION. The rebuild it replaced recursed per key and refused at an inner one (`o.name`), or
    # answered with a value.
    #
    # ★ ASSERTING THE MESSAGE, NOT THAT IT THREW: both cells THREW before the carry arm too, or
    # returned a value, and a `tryEval` cell is satisfied by any throw.
    flake.testsError.anything-carry = {
      test-two-minted-values-refused-at-the-option = {
        expr = realize {
          modules = [
            anyDecl
            {
              _file = "A";
              o = t.int;
            }
            {
              _file = "B";
              o = t.str;
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `B': <a set>\n- In `A': <a set>$";
        };
      };
      # ★★ THE TWIN COST, STATED. Two INDEPENDENT constructions of one minted type carry one digest
      # and are one identity (the control is `ci/tests/merge.nix`
      # `test-control-anything-twin-identity-and-one-value-twice`), but their closures are distinct,
      # so `==` answers false and the fold refuses the WHOLE value. The rebuild handed back a value
      # whose digest read cleanly — this cell's red. Reading only `__mint.minted` keeps the subject
      # the fold, not a conflicting closure the rebuild would have refused on demand.
      test-twin-minted-constructions-defined-twice-refused = {
        expr =
          (cfg {
            modules = [
              anyDecl
              {
                _file = "A";
                o = t.enum "e" [
                  "a"
                  "b"
                ];
              }
              {
                _file = "B";
                o = t.enum "e" [
                  "a"
                  "b"
                ];
              }
            ];
          }).o.__mint.minted;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `B': <a set>\n- In `A': <a set>$";
        };
      };
    };

    # ── the leaf fold's REFUSAL half, met DIRECTLY rather than through a type's arm
    # `mergeLeaf` is agree-or-refuse, and every cell above reaches it through `anything`'s
    # non-structural arm, which is one member of the class that rides it. These are the same fold on
    # the class's own members: `raw` is the only strategy in lib/types.nix bringing no `mergeDefs`,
    # and no gen-types checker brings one at all, so both arrive at the engine's own leaf fold. The
    # VALUE half — equal winners collapsing — is `ci/tests/merge.nix`'s `leafFold` group, which is
    # where a cell asserting a value belongs.
    #
    # ★ WHAT TURNS THESE RED IS THE COLLAPSE BEING WIDENED, NOT REMOVED — the opposite direction
    # from the value cells, which is why the surface needs both. A fold that SELECTED a winner
    # instead of demanding agreement (`prelude.last vals`, the shape since removed one
    # vocabulary over) answers both of these with a value and destroys the other definition with no
    # diagnostic on any channel.
    #
    # ★ ANCHORED `^…$`; the option path here is a bare `o` and carries no ERE metacharacter, so the
    # anchors carry the ends and nothing else needs escaping.
    flake.testsError.leaf-fold-tie = {
      test-raw-unequal-winners-refused-by-name = {
        expr = realize {
          modules = [
            { options.o = gm.mkOption { type = t.raw; }; }
            {
              _file = "A";
              o = "x";
            }
            {
              _file = "B";
              o = "y";
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `B': \"y\"\n- In `A': \"x\"$";
        };
      };
      # A gen-types `list` CHECKER, not gen-merge's `listOf` strategy: the definitions disagree and
      # the leaf fold refuses, where a concatenating fold would answer `[ 1 2 ]` and pass.
      test-leaf-list-unequal-winners-refused-rather-than-concatenated = {
        expr = realize {
          modules = [
            { options.o = gm.mkOption { type = t.list; }; }
            {
              _file = "A";
              o = [ 1 ];
            }
            {
              _file = "B";
              o = [ 2 ];
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `B': <a list>\n- In `A': <a list>$";
        };
      };
      # The refusal forces NO list element. List
      # `==` decides unequal lengths without reading an element, so `({ }).nope` — an uncatchable
      # abort at its WHNF, the shape of a definition naming an absent config attribute — is first
      # reached, if at all, inside the refusal. A renderer that forced it would replace this
      # catchable, named refusal with an `EvalError`.
      test-leaf-list-conflict-forces-no-element = {
        expr = realize {
          modules = [
            { options.o = gm.mkOption { type = t.list; }; }
            {
              _file = "A";
              o = [
                "a"
                ({ }).nope
              ];
            }
            {
              _file = "B";
              o = [ "b" ];
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `B': <a list>\n- In `A': <a list>$";
        };
      };
    };

    # ── the conflict refusal NAMES EVERY DEFINITION'S FILE (ADR-0025 item 1) ─────
    # Two sites throw it — the engine's own `mergeLeaf` and the boundary's `leafFold`, the fold a
    # gen type with none of its own publishes into a FOREIGN module system — and one cell per site
    # meets each through its own entry. The file is the name a reader acts on; before this refusal
    # listed the definitions, both sites named the option and neither file, so every conjunct but
    # the file lines was already satisfied by the state these cells exclude. A scalar value is
    # printed beside its file, which is the rest of what nixpkgs' `mergeEqualOption` lists.
    flake.testsError.conflict-names-files = {
      test-engine-leaf-fold-conflict-names-both-files = {
        expr = realize {
          modules = [
            { options.o = gm.mkOption { type = t.raw; }; }
            {
              _file = "a.nix";
              o = "x";
            }
            {
              _file = "b.nix";
              o = "y";
            }
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `b\\.nix': \"y\"\n- In `a\\.nix': \"x\"$";
        };
      };
      # The BOUNDARY site, reached the only way it is reached: a gen type bringing no fold, mounted
      # in a REAL `lib.evalModules`, which calls the exported `merge` with its own `{ file; value; }`
      # definitions.
      test-boundary-leaf-fold-conflict-names-both-files = {
        expr =
          builtins.deepSeq
            (nixpkgsLib.evalModules {
              modules = [
                {
                  options.o = nixpkgsLib.mkOption {
                    type = genMergeVocab.defineType {
                      name = "gauge";
                      verify = v: if builtins.isInt v then null else "expected an int";
                    };
                  };
                }
                {
                  _file = "a.nix";
                  o = 1;
                }
                {
                  _file = "b.nix";
                  o = 2;
                }
              ];
            }).config
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `b\\.nix': 2\n- In `a\\.nix': 1$";
        };
      };
    };

    # ── the declared default's definition NAMES ITS DECLARING FILE at the folds' refusals
    # (nixpkgs' `evalOptionValue`, `head opt.declarations`) ─────────────────────────────
    # A default beside an `mkOptionDefault` of another value is a conflict, and its text names the file
    # that declared the default, never the engine's `<default>` sentinel: the untyped fold, the leaf fold
    # of a gen type that states `verify`, and the engine's own `_module.check`, which names
    # `lib/modules.nix` as nixpkgs names its `internalModule`, redeclared or not. The type's own fold is
    # ci/tests/declared-file.nix's. RED (each site's rename removed): `In `<default>''.
    flake.testsError.declared-default-file =
      let
        conflict =
          type:
          realize {
            modules = [
              {
                _file = "decl.nix";
                options.o = gm.mkOption ({ default = 1; } // type);
              }
              {
                _file = "def.nix";
                o = gm.mkOptionDefault 2;
              }
            ];
          };
        check =
          ms:
          builtins.deepSeq
            (evalRequest {
              modules = ms ++ [
                {
                  _file = "mc.nix";
                  config._module.check = gm.mkOptionDefault false;
                }
              ];
            }).config._module.check
            null;
      in
      {
        test-untyped-default-conflict-names-the-declaring-file = {
          expr = conflict { };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `decl\\.nix': 1\n- In `def\\.nix': 2$";
          };
        };
        test-verify-leaf-default-conflict-names-the-declaring-file = {
          expr = conflict {
            type = genMergeVocab.defineType {
              name = "gauge";
              verify = v: if builtins.isInt v then null else "expected an int";
            };
          };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `decl\\.nix': 1\n- In `def\\.nix': 2$";
          };
        };
        test-module-check-default-conflict-names-lib-modules = {
          expr = check [ ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `_module\\.check' has conflicting definitions:\n- In `lib/modules\\.nix': true\n- In `mc\\.nix': false$";
          };
        };
        # A module's own `_module.<k>` is declared by that module, not the engine: its default names the module's
        # file, as nixpkgs names it. RED (the exclusion widened to every `_module.*` loc): `In `lib/modules.nix''.
        test-user-module-option-default-conflict-names-the-declaring-file = {
          expr =
            builtins.deepSeq
              (evalRequest {
                modules = [
                  {
                    _file = "decl.nix";
                    options._module.foo = nixpkgsLib.mkOption {
                      type = nixpkgsLib.types.int;
                      default = 1;
                    };
                  }
                  {
                    _file = "def.nix";
                    config._module.foo = gm.mkOptionDefault 2;
                  }
                ];
              }).options._module.foo.value
              null;
          expectedError = {
            type = "ThrownError";
            msg = "^The option `_module\\.foo' has conflicting definition values:\n- In `decl\\.nix': 1\n- In `def\\.nix': 2\nUse `lib\\.mkForce value` or `lib\\.mkDefault value` to change the priority on any of these definitions\\.\n?$";
          };
        };
        test-redeclared-module-check-default-conflict-names-lib-modules = {
          expr = check [
            {
              _file = "E";
              options._module.check = nixpkgsLib.mkOption { type = nixpkgsLib.types.bool; };
            }
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `_module\\.check' has conflicting definitions:\n- In `lib/modules\\.nix': true\n- In `mc\\.nix': false$";
          };
        };
      };

    # ── a nested evaluation's conflict NAMES THE DECLARING FILE (nixpkgs' `mergeOptionDecls`
    # → `fixupOptionType`) ──────────────────────────────────────────────────────────────────────────────
    # The evaluation a nixpkgs module-set type's merge runs is nixpkgs' own, so a conflict inside it is
    # nixpkgs' text, pinned whole. Its modules are located at the file of the declaration that carries the
    # type, an untyped declaration before it included (ci/tests/declared-file.nix). RED (the mount's
    # constant label): `In `<unknown-file>''; RED (the first declaring site's file): `In `decl.nix'' on the
    # untyped-first cell.
    flake.testsError.nested-declaring-file =
      let
        L = nixpkgsLib;
        inner = {
          options.inner = L.mkOption {
            type = L.types.int;
            default = 3;
          };
        };
        decl = f: {
          _file = f;
          options.s = L.mkOption {
            type = L.types.submodule inner;
            default = { };
          };
          options.at = L.mkOption {
            type = L.types.attrsOf (L.types.submodule inner);
            default = { };
          };
          options.ls = L.mkOption {
            type = L.types.listOf (L.types.submodule inner);
            default = [ ];
          };
        };
        conflict =
          read: ms:
          force (
            read (cfg {
              modules = ms;
            })
          );
        text =
          loc: file: def: v:
          "^The option `${loc}' has conflicting definition values:\n- In `${file}': 3\n- In `${def}': ${v}\nUse `lib\\.mkForce value` or `lib\\.mkDefault value` to change the priority on any of these definitions\\.\n?$";
      in
      {
        test-submodule-conflict-names-the-declaring-file = {
          expr = conflict (c: c.s.inner) [
            (decl "decl.nix")
            {
              _file = "nc.nix";
              config.s.inner = L.mkOptionDefault 5;
            }
          ];
          expectedError = {
            type = "ThrownError";
            msg = text "s\\.inner" "decl\\.nix" "nc\\.nix" "5";
          };
        };
        test-attrsOf-conflict-names-the-declaring-file = {
          expr = conflict (c: c.at.k.inner) [
            (decl "decl.nix")
            {
              _file = "na.nix";
              config.at.k.inner = L.mkOptionDefault 6;
            }
          ];
          expectedError = {
            type = "ThrownError";
            msg = text "at\\.k\\.inner" "decl\\.nix" "na\\.nix" "6";
          };
        };
        test-listOf-conflict-names-the-declaring-file = {
          expr = conflict (c: (builtins.head c.ls).inner) [
            (decl "decl.nix")
            {
              _file = "nl.nix";
              config.ls = [ { inner = L.mkOptionDefault 7; } ];
            }
          ];
          expectedError = {
            type = "ThrownError";
            msg = text "ls\\.\"\\[definition 1-entry 1\\]\"\\.inner" "decl\\.nix" "nl\\.nix" "7";
          };
        };
        # a gen container over the nixpkgs element: rebuilt over the located set, as nixpkgs' `attrsOf`
        # forwards it. RED (the element folded by its own merge): `In `<unknown-file>''
        test-gen-attrsOf-conflict-names-the-declaring-file = {
          expr = conflict (c: c.ga.k.inner) [
            {
              _file = "decl.nix";
              options.ga = L.mkOption {
                type = gm.types.attrsOf (L.types.submodule inner);
                default = { };
              };
            }
            {
              _file = "nc.nix";
              config.ga.k.inner = L.mkOptionDefault 5;
            }
          ];
          expectedError = {
            type = "ThrownError";
            msg = text "ga\\.k\\.inner" "decl\\.nix" "nc\\.nix" "5";
          };
        };
        test-untyped-first-conflict-names-the-typed-declaring-file = {
          expr = conflict (c: c.s.inner) [
            {
              _file = "decl.nix";
              options.s = L.mkOption { description = "untyped"; };
            }
            (decl "decl2.nix")
            {
              _file = "nc.nix";
              config.s.inner = L.mkOptionDefault 5;
            }
          ];
          expectedError = {
            type = "ThrownError";
            msg = text "s\\.inner" "decl2\\.nix" "nc\\.nix" "5";
          };
        };
      };

    # ── GEN'S OWN NESTING TYPES' REFUSALS NAME THE DECLARING FILE ──────────────────
    # The refusals inside a gen nesting type's tree, each read on both engines: `gen-…` is gen-merge's engine
    # over gen's types and `nixpkgs-…` is nixpkgs' engine over the twin, and both name `decl.nix` where the
    # nested module set states no `_file` (ci/tests/gen-nesting-declaring-file.nix reads the values). Each
    # reaches one collection of the nested tree: a conflict in an open set (the fold's collection), in a
    # closed set (the guard's own) and in a classed tree, and the removal walk's refusal over a closed and an
    # open set. The empty child's name placeholder stays `<unknown-file>` beside the located module, as
    # nixpkgs leaves its name module unlocated. RED (no root entry): `In `<unknown-file>'',
    # `Module `<unknown-file>``; RED (the placeholder located): `defined in decl.nix (2 definitions)`.
    # gen names the argument's files in the order its `_module.args` record lists them, last module first,
    # so gen's list reads `decl.nix, <unknown-file>`, as its nixpkgs twin's does.
    flake.testsError.gen-nesting-declaring-file =
      let
        on =
          gen:
          let
            L = if gen then gm else nixpkgsLib;
            T = L.types;
            ev = mods: if gen then gm.evalModuleTree { } mods else nixpkgsLib.evalModules { modules = mods; };
            treeOf =
              class: mods:
              (
                if gen then
                  gm.evalModuleTree { inherit class; } mods
                else
                  nixpkgsLib.evalModules {
                    inherit class;
                    modules = mods;
                  }
              ).type;
            open =
              { options, ... }:
              {
                options.inner = L.mkOption {
                  type = T.int;
                  default = 3;
                };
              };
            closed.options.inner = L.mkOption {
              type = T.int;
              default = 3;
            };
            mid = {
              options.d = L.mkOption {
                type = T.submodule open;
                default = { };
              };
            };
            # the option `n' declared at `decl.nix' with type `t', and `nc.nix' defining `v' at `at'
            conflict =
              n: t: at: v:
              force (
                (ev [
                  {
                    _file = "decl.nix";
                    options.${n} = L.mkOption {
                      type = t;
                      default = { };
                    };
                  }
                  {
                    _file = "nc.nix";
                    config = at (L.mkOptionDefault v);
                  }
                ]).config
              );
            badRemoval =
              m:
              force
                (ev [
                  {
                    _file = "decl.nix";
                    options.s = L.mkOption {
                      type = T.submodule {
                        imports = [
                          m
                          { disabledModules = [ { } ]; }
                        ];
                      };
                      default = { };
                    };
                  }
                ]).config.s.inner;
            named =
              { name, ... }:
              {
                config._module.args.name = L.mkOptionDefault "x";
                options.nm = L.mkOption { default = name; };
              };
          in
          {
            open = conflict "s" (T.submodule open) (x: { s.inner = x; }) 5;
            openAttrsOf = conflict "at" (T.attrsOf (T.submodule open)) (x: { at.k.inner = x; }) 6;
            tree = conflict "tr" (treeOf null [ open ]) (x: { tr.inner = x; }) 7;
            depthTwo = conflict "d2" (T.submodule mid) (x: { d2.d.inner = x; }) 8;
            closed = conflict "s" (T.submodule closed) (x: { s.inner = x; }) 5;
            closedAttrsOf = conflict "at" (T.attrsOf (T.submodule closed)) (x: { at.k.inner = x; }) 6;
            classed = conflict "s" (treeOf "x" [ open ]) (x: { s.inner = x; }) 7;
            classedClosed = conflict "s" (treeOf "x" [ closed ]) (x: { s.inner = x; }) 8;
            removalClosed = badRemoval closed;
            removalOpen = badRemoval open;
            emptyName =
              force
                (ev [
                  {
                    _file = "decl.nix";
                    options.lz = L.mkOption {
                      type = T.lazyAttrsOf (T.submodule named);
                      default = { };
                    };
                  }
                  {
                    _file = "def.nix";
                    config.lz.k = L.mkIf false { };
                  }
                ]).config.lz.k.nm;
          };
        gen = on true;
        nixpkgs = on false;
        genText =
          loc: v:
          "^gen-merge: the option `${loc}' has conflicting definitions:\n- In `decl\\.nix': 3\n- In `nc\\.nix': ${v}$";
        nixpkgsText =
          loc: v:
          "^The option `${loc}' has conflicting definition values:\n- In `decl\\.nix': 3\n- In `nc\\.nix': ${v}\nUse `lib\\.mkForce value` or `lib\\.mkDefault value` to change the priority on any of these definitions\\.\n?$";
        removalText = "Module `decl\\.nix` contains a disabledModules item that is an attribute set, presumably a module, that does not have a `key` attribute\\. This means that the module system doesn't have any means to identify the module that should be disabled\\. Make sure that you've put the correct value in disabledModules: a string path relative to modulesPath, a path value, or an attribute set with a `key` attribute\\.$";
        pair = name: loc: v: {
          "test-gen-${name}-names-the-declaring-file" = {
            expr = gen.${name};
            expectedError = {
              type = "ThrownError";
              msg = genText loc v;
            };
          };
          "test-nixpkgs-${name}-names-the-declaring-file" = {
            expr = nixpkgs.${name};
            expectedError = {
              type = "ThrownError";
              msg = nixpkgsText loc v;
            };
          };
        };
      in
      pair "open" "s\\.inner" "5"
      // pair "openAttrsOf" "at\\.k\\.inner" "6"
      // pair "tree" "tr\\.inner" "7"
      // pair "depthTwo" "d2\\.d\\.inner" "8"
      // pair "closed" "s\\.inner" "5"
      // pair "closedAttrsOf" "at\\.k\\.inner" "6"
      // pair "classed" "s\\.inner" "7"
      // pair "classedClosed" "s\\.inner" "8"
      // {
        test-gen-removalClosed-names-the-declaring-file = {
          expr = gen.removalClosed;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: " + removalText;
          };
        };
        test-nixpkgs-removalClosed-names-the-declaring-file = {
          expr = nixpkgs.removalClosed;
          expectedError = {
            type = "ThrownError";
            msg = "^" + removalText;
          };
        };
        test-gen-removalOpen-names-the-declaring-file = {
          expr = gen.removalOpen;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: " + removalText;
          };
        };
        test-nixpkgs-removalOpen-names-the-declaring-file = {
          expr = nixpkgs.removalOpen;
          expectedError = {
            type = "ThrownError";
            msg = "^" + removalText;
          };
        };
        test-gen-emptyName-leaves-the-placeholder-unlocated = {
          expr = gen.emptyName;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: module argument `name' \\(`_module\\.args\\.name'\\) is defined multiple times, and a module argument must be unique; defined in decl\\.nix, <unknown-file>$";
          };
        };
        test-nixpkgs-emptyName-leaves-the-placeholder-unlocated = {
          expr = nixpkgs.emptyName;
          expectedError = {
            type = "ThrownError";
            msg = "^The option `_module\\.args\\.name' is defined multiple times while it's expected to be unique\\.\n\nDefinition values:\n- In `decl\\.nix': \"x\"\n- In `<unknown-file>': \"‹name›\"\nUse `lib\\.mkForce value` or `lib\\.mkDefault value` to change the priority on any of these definitions\\.\n?$";
          };
        };
      };

    # A UNION merges every definition through a member that accepts it, or refuses by name. These
    # cells are the only assertion available for that refusal: the shape it replaces was an
    # INTERPRETER type error — `expected a list but found a string: "b"` — which escapes
    # `builtins.tryEval`, so before the rule there was nothing for any in-language cell to observe
    # and after it there is nothing but the message. The before/after exit-code pair those cells
    # cannot carry is `ci/bench/either-totality.sh`.
    #
    # ★ EVERY PATTERN HERE IS ANCHORED `^…$`, for the reason stated below the sub-protocol cells.
    # These messages DO carry ERE metacharacters — the parenthesised member clause and the `.` in
    # every file name — so each is escaped and the anchors are left to carry only the ends.
    flake.testsError.union-merge = {
      # The definition set the interpreter used to be handed. The message names the option and, per
      # member, the files whose definitions THAT member could not take: an author told only "the
      # definitions do not agree" still has to work out which member was in play and which file
      # broke it.
      test-mixed-definitions-refused-by-name = {
        expr = builtins.deepSeq (unionOf
          [ "x" ]
          [
            {
              file = "list.nix";
              value = [ "a" ];
            }
            {
              file = "str.nix";
              value = "b";
            }
          ]
        ) null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has definitions no single `either' member accepts \\(`listOf' rejects str\\.nix; `string' rejects list\\.nix\\)$";
        };
      };
      # `nullOr` over null BESIDE a value refuses by name, as nixpkgs' `nullOr` head-errors for it,
      # naming the option and every file that wrote a definition.
      test-a-mixed-nullOr-set-is-refused-naming-every-file = {
        expr =
          builtins.deepSeq
            (gm.evalModuleTree { } [
              { options.x = gm.mkOption { type = t.nullOr genTypes.int; }; }
              {
                _file = "a.nix";
                x = null;
              }
              {
                _file = "b.nix";
                x = 5;
              }
            ]).config.x
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is defined both null and not null \\(b\\.nix, a\\.nix\\)$";
        };
      };
      # A `oneOf` of three members is `either (either int str) bool`, and the refusal names every
      # LEAF member with the definitions it rejects, through the nested `either`.
      # Asked pointwise, the nested `either` would have rejected nothing and been named bare.
      test-a-oneOf-refusal-names-every-leaf-member = {
        expr =
          builtins.deepSeq
            (gm.evalModuleTree { } [
              {
                options.x = gm.mkOption {
                  type = t.oneOf [
                    t.int
                    t.str
                    t.bool
                  ];
                };
              }
              {
                _file = "a.nix";
                x = 1;
              }
              {
                _file = "b.nix";
                x = "s";
              }
            ]).config.x
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has definitions no single `either' member accepts \\(`int' rejects b\\.nix; `string' rejects a\\.nix; `bool' rejects b\\.nix, a\\.nix\\)$";
        };
      };
      # A member whose HEAD JUDGEMENT refuses is walked into through its judgement,
      # whatever built it, so a `nullOr` around a union names the union's leaves, and the later member
      # is named beside them. Thrown from the inner union, the refusal named `int' and `string' only.
      test-a-refusal-walks-a-nullOr-member-and-names-the-later-member = {
        expr =
          builtins.deepSeq
            (gm.evalModuleTree { } [
              { options.x = gm.mkOption { type = t.either (t.nullOr (t.either t.int t.str)) t.bool; }; }
              {
                _file = "a.nix";
                x = 1;
              }
              {
                _file = "b.nix";
                x = "s";
              }
            ]).config.x
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has definitions no single `either' member accepts \\(`int' rejects b\\.nix; `string' rejects a\\.nix; `bool' rejects b\\.nix, a\\.nix\\)$";
        };
      };
      # Null beside a value: the `nullOr` member's own judgement is the text.
      test-a-refusal-names-a-nullOr-member-holding-null-beside-a-value = {
        expr =
          builtins.deepSeq
            (gm.evalModuleTree { } [
              { options.x = gm.mkOption { type = t.either (t.nullOr t.int) t.bool; }; }
              {
                _file = "a.nix";
                x = null;
              }
              {
                _file = "b.nix";
                x = 5;
              }
            ]).config.x
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has definitions no single `either' member accepts \\(`nullOr' takes null beside a value \\(b\\.nix, a\\.nix\\); `bool' rejects b\\.nix, a\\.nix\\)$";
        };
      };
      # A refined `either` (nixpkgs' `addCheck`, which keeps the key and `choose`) whose own choice
      # takes the definitions and whose refinement rejects them is named WHOLE, with the files its
      # check rejects. Walked into, its `int' leaf would be named rejecting nothing.
      test-a-refined-either-member-rejected-by-its-refinement-is-named-whole = {
        expr =
          builtins.deepSeq
            (gm.evalModuleTree { } [
              {
                options.x = gm.mkOption {
                  type = t.either (nixpkgsLib.types.addCheck (t.either t.int t.str) (v: v != 1)) t.bool;
                };
              }
              {
                _file = "a.nix";
                x = 1;
              }
            ]).config.x
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has definitions no single `either' member accepts \\(`either' rejects a\\.nix; `bool' rejects a\\.nix\\)$";
        };
      };
      # EVERY offending definition is named, not the pair a dispatch happened to be holding. Two
      # list definitions and one string: the member that takes lists rejects one file, the member
      # that takes strings rejects two, and an author reconciling only the first collision the
      # interpreter would have reported would leave a definition set that still refuses.
      #
      # ★ THE FILE LIST IS IN DEFINITION ORDER — the order the merge is handed them, which is the
      # reverse of the authored module order and is why `two.nix` precedes `one.nix` here. It is a
      # set of files to go edit and no ordering is claimed for it; the cell pins the order anyway,
      # so a fold that starts handing definitions over differently says so here rather than in a
      # consumer's diagnostics. The declaration-merge messages above name files in AUTHORED order
      # because they read a site list, which this path does not have.
      test-refusal-names-every-definition-each-member-rejects = {
        expr = builtins.deepSeq (unionOf
          [ "x" ]
          [
            {
              file = "one.nix";
              value = [ "a" ];
            }
            {
              file = "two.nix";
              value = [ "b" ];
            }
            {
              file = "three.nix";
              value = "c";
            }
          ]
        ) null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' has definitions no single `either' member accepts \\(`listOf' rejects three\\.nix; `string' rejects two\\.nix, one\\.nix\\)$";
        };
      };
      # The path is the FULL option path. A union sitting under a nested option is where a message
      # can report the leaf name and read as correct, which sends the author looking for an option
      # called `slot`.
      test-refusal-names-the-full-option-path = {
        expr = builtins.deepSeq (unionOf
          [ "rack" "slot" ]
          [
            {
              file = "list.nix";
              value = [ "a" ];
            }
            {
              file = "str.nix";
              value = "b";
            }
          ]
        ) null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `rack\\.slot' has definitions no single `either' member accepts \\(`listOf' rejects str\\.nix; `string' rejects list\\.nix\\)$";
        };
      };
      # LIVE CONTROLS, same run, same skeleton — and a run in which these do not pass says nothing
      # about the cells above, which are equally consistent with a union that refuses everything.
      # Definitions one member takes WHOLE still merge through it, on both members: two lists merge
      # into one list through the member that accepts lists, and a lone string merges through the
      # member that accepts strings. The list value is pinned exactly, because the obligation on
      # this rule is that a definition set which merged before merges to the same bytes.
      test-homogeneous-list-definitions-still-merge-control = {
        expr =
          unionOf
            [ "x" ]
            [
              {
                file = "one.nix";
                value = [ "a" ];
              }
              {
                file = "two.nix";
                value = [ "b" ];
              }
            ];
        expected = {
          x = [
            "b"
            "a"
          ];
        };
      };
      test-string-definition-merges-through-the-other-member-control = {
        expr =
          unionOf
            [ "x" ]
            [
              {
                file = "str.nix";
                value = "b";
              }
            ];
        expected = {
          x = "b";
        };
      };
      # gen-types' `union` over a gen-merge STRUCTURAL member. A `submodule` carries `admits` and no
      # `verify`, so the union read the member's `verify` bare and aborted uncatchably with
      # `attribute 'verify' missing`, on the fold and on a nixpkgs mount alike. gen-types
      # now refuses a member that is not a checker by name; this namespace needs no change of its
      # own, only the relock onto it. The two sites are two cells because a cell carries one
      # `expectedError`; the checker-only union beside them is their control.
      test-gentypes-union-over-a-strategy-refuses-by-name = {
        expr = builtins.deepSeq (cfg {
          modules = [
            {
              options.seam = gm.mkOption {
                type = t.union [
                  (t.submodule { options.key = gm.mkOption { type = t.str; }; })
                  t.str
                ];
              };
            }
            { config.seam.key = "sateen"; }
          ];
        }) null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-types: union: member 'submodule' is not a checker";
        };
      };
      test-gentypes-union-over-a-strategy-refuses-by-name-mounted = {
        expr =
          builtins.deepSeq
            (nixpkgsLib.evalModules {
              modules = [
                {
                  options.seam = nixpkgsLib.mkOption {
                    type = t.union [
                      (t.submodule { options.key = gm.mkOption { type = t.str; }; })
                      t.str
                    ];
                  };
                }
                { config.seam.key = "sateen"; }
              ];
            }).config
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-types: union: member 'submodule' is not a checker";
        };
      };
      test-gentypes-union-over-checkers-answers-control = {
        expr =
          (cfg {
            modules = [
              {
                options.seam = gm.mkOption {
                  type = t.union [
                    t.int
                    t.str
                  ];
                };
              }
              { config.seam = "hello"; }
            ];
          }).seam;
        expected = "hello";
      };
    };

    # The sub-protocol refusal fires at CONSTRUCTION, so there is no bad intermediate to inspect and
    # nothing to assert about a value — only the message. These cells are why the second output
    # exists.
    #
    # ★ EVERY PATTERN HERE IS ANCHORED `^…$`. nix-unit SEARCHES `expectedError.msg` rather than
    # matching it whole, so an unanchored pattern pins a SUBSTRING: it would keep passing if the
    # message grew a wrong clause on either side, which is most of what a message assertion is for.
    # Neither message below contains an ERE metacharacter, so nothing needs escaping and the anchors
    # carry the whole of the exactness.
    flake.testsError.structural-sub-protocol = {
      # The refusal names the TYPE and the field it did not supply — the two things the author has
      # to know. A refusal saying only "incomplete type" would leave both to be re-derived.
      test-element-carrier-missing-one-field-refused-by-name = {
        expr = rackOf { };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the structural type `rackOf' carries an element type but does not supply `substSubModules'; a structural type may not inherit a leaf's protocol answer$";
        };
      };
      # A MODULE-SET carrier is in the domain by the other arm, and the message names EVERY missing
      # field in protocol order rather than stopping at the first.
      test-module-set-carrier-names-every-missing-field = {
        expr = gm.mkOptionType {
          name = "slotOf";
          getSubModules = [ skeleton ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the structural type `slotOf' carries a module set but does not supply `getSubOptions', `substSubModules'; a structural type may not inherit a leaf's protocol answer$";
        };
      };
      # `deferredModule` HAS a module set and it is empty, so it answers the sub-protocol itself —
      # including the rebuild. Over a NON-EMPTY set there is nothing it could build: the type carries
      # no static-module parameter, so the modules could only be dropped, and a rebuild that silently
      # discards what it was handed is the wrong value with no diagnostic. It refuses, naming the type
      # and what it cannot do with the set.
      test-deferredModule-rebuild-over-non-empty-set-refused-by-name = {
        expr = t.deferredModule.substSubModules [ skeleton ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `deferredModule' cannot be rebuilt over a module set of 1; it carries no static modules and dropping them would lose the declarations silently$";
        };
      };
      # LIVE CONTROL, same run, same type: over its OWN empty set the rebuild returns the type. This
      # is the argument nixpkgs `fixupOptionType` actually passes on a mount, so without this row the
      # refusal above is equally consistent with a `substSubModules` that refuses everything — which
      # would break every mounted `deferredModule` option rather than only the impossible rebuild.
      test-deferredModule-rebuild-over-empty-set-returns-the-type-control = {
        expr =
          let
            ty = t.deferredModule.substSubModules [ ];
          in
          {
            inherit (ty) name;
            subModules = ty.getSubModules;
          };
        expected = {
          name = "deferredModule";
          subModules = [ ];
        };
      };
      # LIVE CONTROL, same run, same skeleton: supply the third field and the SAME hand-built type
      # constructs and answers. Without it both cells above are consistent with a surface that
      # refuses every hand-built type carrying an element.
      test-element-carrier-supplying-all-three-constructs-control = {
        expr =
          let
            ty = rackOf {
              substSubModules = _m: null;
              recarry =
                c:
                rackOf {
                  substSubModules = _m: null;
                  elemType = c.element;
                };
            };
          in
          {
            inherit (ty) name;
            subOptions = ty.getSubOptions [ ];
            subModules = ty.getSubModules;
          };
        expected = {
          name = "rackOf";
          subOptions = { };
          subModules = null;
        };
      };
    };

    # ── the boundary's own refusals ───────────────────────────────────────────────────────────────
    # The rule above has TWO arms, and until now only one of them was armed. A descriptor written in
    # the foreign protocol's words is refused at the IMPORT environment and the message names the
    # foreign fields, because that is the vocabulary its author wrote in. A record built in gen's own
    # words is refused at gen's own constructor and the message names the gen formals. Both are the
    # same rule; a suite that exercised only one of them would leave the other free to rot.
    flake.testsError.interface = {
      test-gen-record-carrying-a-parameter-without-a-substructure-is-refused = {
        expr = genMergeVocab.mkType {
          name = "crate";
          carries.element = t.str;
          recarry = c: c.element;
          substructure = {
            declares = _prefix: { };
            modules = null;
          };
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the structural type `crate' carries a parameter but does not supply `rebuild'; a type that carries something answers for it rather than inheriting a leaf's answers$";
        };
      };
      # THE FOURTH CARRIED-ROLE FORMAL, and the last one that was left un-total. The boundary reads
      # `recarry` to rebuild a carrying type over another payload wherever it DERIVES the relation —
      # except where the record stated its own, which is answered by that instead — so a record
      # without it used to construct, export, and then detonate with a bare missing-attribute error the moment
      # a foreign engine applied the functor — an interpreter abort naming neither the type nor the
      # field. Every shipped carrying type supplies it, which is exactly why nothing caught this: the
      # failure was reachable only by a future author, and by then the refusal would not exist.
      test-gen-record-declaring-a-role-without-a-rebuild-is-refused = {
        expr = genMergeVocab.mkType {
          name = "crate";
          carries.element = t.str;
          substructure = {
            declares = _prefix: { };
            modules = null;
            rebuild = _m: null;
          };
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the structural type `crate' carries a parameter but does not supply `recarry'; a type that carries something answers for it rather than inheriting a leaf's answers$";
        };
      };
      # LIVE CONTROL, same run, same record: supply all four formals and it constructs. Without it the
      # two cells above are equally consistent with a constructor that refuses every record carrying a
      # role, which would fail them for a reason that has nothing to do with the missing formal.
      test-control-gen-record-supplying-all-four-formals-constructs = {
        expr =
          (genMergeVocab.mkType {
            name = "crate";
            carries.element = t.str;
            recarry = c: c.element;
            substructure = {
              declares = _prefix: { };
              modules = null;
              rebuild = _m: null;
            };
          }).name;
        expected = "crate";
      };
      # AND `deferredModule` IS THE SCOPE CONTROL: it carries a module set through its substructure
      # WITHOUT declaring a role, so it has no payload to rebuild over and owes no `recarry` — it ships
      # without one and constructs. A `recarry` requirement scoped to carrying-in-general rather than
      # to the ROLE would have broken it, and this row is what says so.
      test-control-deferredModule-carries-a-module-set-and-owes-no-recarry = {
        expr = {
          declaresNoRole = !(t.deferredModule ? carries);
          hasNoRecarry = !(t.deferredModule ? recarry);
          constructedAnyway = t.deferredModule.name;
        };
        expected = {
          declaresNoRole = true;
          hasNoRecarry = true;
          constructedAnyway = "deferredModule";
        };
      };

      # A RELATION IS REQUIRED TO CROSS, and the refusal says why rather than producing a type whose
      # foreign type-merge pair was invented at the boundary. A default chosen here would be a merge
      # rule nobody in the vocabulary picked, answering for types whose author never said whether they
      # merge — which is the silent-decision shape this library refuses everywhere else.
      test-exporting-a-record-with-no-relation-is-refused = {
        expr = interface.exportType { name = "unrelated"; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the type `unrelated' cannot be exported: it declares no type-merge relation, so the foreign protocol's `typeMerge'/`functor' pair has no gen datum to be derived from\\. Build it through the vocabulary's own constructor, which states the relation$";
        };
      };
      # LIVE CONTROL: the same record through the vocabulary's constructor, which states the relation,
      # exports and answers. The refusal is about the missing relation, not about hand-built records.
      test-control-the-same-record-through-the-constructor-exports = {
        expr = (interface.exportType (genMergeVocab.mkType { name = "unrelated"; })).name;
        expected = "unrelated";
      };

      # THE IMPORT ENVIRONMENT IS PARTIAL AND ITS REFUSAL IS NAMED. A value that is not a record, and
      # a record that answers neither vocabulary, are both things the boundary cannot translate — and
      # saying so is what keeps `mkOptionType` from silently constructing a type out of an attrset
      # that was never one.
      test-importing-a-non-record-is-refused = {
        expr = gm.mkOptionType [ "not a type" ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: cannot import an option type from a list; the boundary translates records, not values$";
        };
      };
      test-importing-a-record-that-answers-neither-vocabulary-is-refused = {
        expr = gm.mkOptionType { colour = "red"; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: cannot import `colour' as an option type; it answers neither this library's vocabulary nor any field of the foreign protocol$";
        };
      };
      # LIVE CONTROL: a record answering ONE field of the foreign protocol is imported, so the refusal
      # above is about answering nothing rather than about being small.
      test-control-a-record-answering-one-protocol-field-imports = {
        expr =
          (gm.mkOptionType {
            name = "tiny";
            check = builtins.isString;
          }).name;
        expected = "tiny";
      };

      # ── A STATED RELATION, AND THE TWO WAYS IT CAN FAIL TO CROSS ─────────────────────────────────
      # ★★★ THE RELATION IS NO LONGER LOST, WHICH IS WHY THESE CELLS NO LONGER SAY IT IS. `functor` is
      # an export field, so it comes off with the rest of the protocol's names — and `importType` now
      # RETAINS the author's own pair under a gen name, installs their relation, and republishes their
      # functor with its name intact. A consumer stating its parameter the nixpkgs way, BARE, is
      # therefore ADMITTED: the parameter is still in a spelling this boundary does not read, and that
      # has not changed — what changed is the CONSEQUENCE, because the relation that discriminates on
      # it is the author's own and is applied unread rather than discarded. The last cell in this
      # group is what says so, and it is the same synthetic container that used to be refused here.
      # ADR-0025 §1's rule — a value or a NAMED refusal, never a silent downgrade — is met by
      # construction on this arm instead of by refusal.
      #
      # WHAT SURVIVES AS A REFUSAL is the pair of shapes where a retained relation could not answer,
      # and the two PARTITION "supplies a functor" on `binOp`, so neither can fire for one record:
      #   · `binOp` stated and left EMPTY beside a parameter this boundary cannot read — something to
      #     discriminate on, nothing stated to discriminate with, and the type would fall back to
      #     merging on its NAME ALONE;
      #   · `binOp` stated with a functor that cannot ANSWER for it — no `name`, or no `type` to
      #     rebuild the merged parameter with. The protocol's own default reads both off the functor
      #     directly, so a gap there is an interpreter abort at a merge site far from the record that
      #     caused it — which is the refusal-shaped hole this group exists to keep closed.
      # The three controls below say the domain is exactly those two and not "supplies a functor".
      test-importing-a-functor-whose-relation-slot-is-empty-is-refused = {
        expr = gm.mkOptionType {
          name = "emptyRel";
          functor = {
            name = "emptyRel";
            # BARE, the nixpkgs convention this boundary does not read — so there IS a parameter,
            # and the `binOp` beside it that would have discriminated on it is empty.
            payload = t.str;
            binOp = null;
            type = _p: null;
          };
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option type `emptyRel' states a parameter in its `functor' but leaves `functor\\.binOp' empty, so nothing it states can discriminate on that parameter and `emptyRel' would merge on its NAME ALONE — accepting two operands the parameter tells apart\\. State the relation in `functor\\.binOp', or drop the `functor' if merging on the name alone is what this type means$";
        };
      };
      # ★★ LIVE CONTROL, AND IT IS THE ONE THAT KEEPS THE REFUSAL PRECISE RATHER THAN MERELY LOUD. A
      # functor carrying a `binOp` but stating NO parameter — no payload, no `wrapped` — is what a
      # metadata decoration supplies, and gen-schema's `refined` (its `lib/refined.nix`) is exactly
      # this shape and is CORRECT as it stands: with nothing to discriminate on, the foreign
      # `defaultTypeMerge` IS name equality and so is the nullary relation, so no information is lost
      # and there is nothing to refuse. Every nullary foreign leaf arrives this way too. A predicate
      # keyed on "supplies a functor" instead of "states a parameter it then loses" would refuse all
      # of them, which is why this row is not optional.
      test-control-a-functor-with-no-parameter-to-discriminate-on-imports = {
        expr =
          (gm.mkOptionType {
            name = "plain";
            check = builtins.isString;
            functor = {
              name = "plain";
              payload = null;
              wrapped = null;
              binOp = _a: _b: null;
              type = null;
            };
          }).name;
        expected = "plain";
      };
      # ★ AND THE SECOND CONTROL SEPARATES THE TWO REFUSALS. A payload is what a type offers to MERGE
      # on and never what it carries, so the carried-role requirement is reached by a record stating
      # its element in the CARRYING spelling and no relation to answer for it — a different refusal
      # with a different message. Asserting that message here is what proves the two refusals are not
      # one loud predicate wearing two names.
      test-control-a-stated-element-with-no-relation-reaches-the-owed-relation-refusal = {
        expr = gm.mkOptionType {
          name = "boxOf";
          nestedTypes.elemType = t.str;
          getSubOptions = _p: { };
          getSubModules = null;
          substSubModules = _m: null;
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the structural type `boxOf' carries an element type but states no merge relation for it; state one in `functor\\.binOp' \\(with `functor\\.name' and `functor\\.type'\\), since a type that carries something answers for how two of it merge$";
        };
      };
      # An unroled `nestedTypes` key the role's own spelling would publish: the element stated at
      # the top level, `nestedTypes.elemType` holding an option record. One of the two would be lost
      # at export, so the import refuses by name.
      test-an-unroled-key-the-role-would-publish-is-refused-by-name = {
        expr = gm.mkOptionType {
          name = "boxOf";
          check = _: true;
          elemType = t.int;
          nestedTypes.elemType = {
            _type = "option";
            type = t.str;
          };
          getSubOptions = _p: { };
          getSubModules = null;
          substSubModules = _m: null;
          functor = {
            name = "boxOf";
            payload = null;
            binOp = _a: _b: null;
            type = _p: null;
          };
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option type `boxOf' states its element in its top-level spelling, and its `nestedTypes' holds `elemType' as something that is not that element; a crossing publishes the element under that key, so one of the two would be lost. Rename the `nestedTypes' key, or state the element there$";
        };
      };
      # ★★★ THE OTHER HALF OF THE PARTITION, AND IT IS A HAZARD THE RETENTION ITSELF CREATED. A
      # retained relation is applied through the protocol's own default, which reads `name' and `type'
      # off the author's functor and APPLIES `type' to the merged parameter. Nothing in the foreign
      # protocol makes an author write either, so a functor stating `binOp' and omitting `type'
      # constructs, exports, and then dies inside the boundary with `attribute 'type' missing' —
      # naming neither the type nor the field, at a merge site the author never wrote. Refusing at
      # import is what makes the retention total: the record that cannot be answered for never enters
      # the library, so the state the abort needs cannot form. The refusal names the FIELD, because
      # the author's remedy is to write it.
      test-importing-a-stated-relation-its-functor-cannot-answer-is-refused = {
        expr = gm.mkOptionType {
          name = "gapBox";
          functor = {
            name = "gapBox";
            payload.elemType = t.str;
            binOp = a: _b: a;
          };
          getSubOptions = _p: { };
          getSubModules = null;
          substSubModules = _m: null;
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option type `gapBox' states a merge relation in `functor\\.binOp' but its `functor' does not answer `type'; the relation is retained verbatim and applied by the protocol's own default, which reads them off it\\. Supply them, or drop `functor\\.binOp' if merging on the name alone is what this type means$";
        };
      };
      # ★★ LIVE CONTROL FOR THAT REFUSAL, AND IT IS THE ROW THAT PROVES THE RELAXATION IT GUARDS. The
      # same record with `type' supplied and STILL no `recarry': it imports, and it merges with a
      # partner its own `binOp` accepts. Without this row the refusal above is equally consistent with
      # a boundary that refuses every carrying record stating a relation — which is the pre-relaxation
      # behaviour, and would silently undo the thing the retention exists to do.
      test-control-a-complete-stated-relation-imports-and-merges-without-recarry = {
        expr =
          let
            box =
              elem:
              gm.mkOptionType {
                name = "okBox";
                functor = {
                  name = "okBox";
                  payload.elemType = elem;
                  binOp = a: _b: a;
                  type = pl: box pl.elemType;
                };
                getSubOptions = _p: { };
                getSubModules = null;
                substSubModules = _m: null;
              };
          in
          ((box t.str).typeMerge (box t.str).functor).name;
        expected = "okBox";
      };
      # ★★ AND THE ADMITTED SUBJECT ANSWERS FOR ITSELF. `foreignRelationRootWith` — the synthetic
      # foreign-relation container, above — is the shape this group used to refuse.
      # It now crosses, and these two rows are what says the admission is not a silent downgrade: its
      # own `binOp` refuses two containers over DIFFERENT elements and reconciles two over the same
      # one. That is the property the old refusal existed to protect, now held by construction. Both
      # rows in one cell because either alone is consistent with a relation that answers constantly.
      test-control-the-admitted-subject-merges-by-its-own-relation = {
        expr = {
          differingParameters = (foreignRelationRootWith t.str).typeMerge (foreignRelationRootWith t.int)
            .functor;
          equalParameters =
            ((foreignRelationRootWith t.str).typeMerge (foreignRelationRootWith t.str).functor).name;
        };
        expected = {
          differingParameters = null;
          equalParameters = "aspectsRoot";
        };
      };
      # ★ THE THIRD CONTROL IS ALREADY ABOVE AND IS NOT REPEATED HERE:
      # `test-control-a-record-answering-one-protocol-field-imports` is a descriptor with NO functor
      # at all, in this same run, and it imports. Together the four say the refusals' domain is
      # exactly "stated a parameter and lost it" and "stated a relation that cannot answer".

      # ── the PUBLISH path, which is a different site from `mkOptionType` ──────────────────────────
      # ★★★ THE REFUSAL HAS TO SURVIVE THE NAMESPACE ASSEMBLY, and it did not. `lib/default.nix`
      # computed the import environment's refusal for every entry of the injected leaf vocabulary and
      # then DISCARDED it, publishing the raw record into `lib.types` — where a mounting consumer dies
      # inside the foreign engine on a missing attribute, uncatchably and naming nothing. Measured at
      # the pre-boundary tree the same roster THREW, so it was a regression rather than a standing gap:
      # a computed refusal thrown away is worse than one never computed.
      #
      # THE PATH IS REACHED ONLY THROUGH A SUPPLIED VOCABULARY. The shipped roster does not trip the
      # rule — measured, empty — so a cell over `genMerge` could not exercise this at any strength;
      # `genMergeWith` hands the assembly a roster it did not choose, which is the input class
      # `lib/default.nix` names as supported ("in compat mode a foreign one") and the one the import
      # environment exists to be total over. The two cells here are DIFFERENT from the `mkOptionType`
      # cells above: same rule, same message, a site that had its own way of losing it.
      test-publishing-a-protocol-incomplete-leaf-is-refused-by-name = {
        expr =
          (genMergeWith (
            genTypes
            // {
              rogueOf = {
                name = "rogueOf";
                elemType = genTypes.str;
              };
            }
          )).types.rogueOf;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the structural type `rogueOf' carries an element type but does not supply `getSubOptions', `getSubModules', `substSubModules'; a structural type may not inherit a leaf's protocol answer$";
        };
      };
      # LIVE CONTROL, same roster shape, same run: the un-offending twin answers all three and
      # publishes PROTOCOL-COMPLETE, and an ordinary shipped leaf beside it still does too. Without
      # both halves the cell above is equally consistent with a namespace that refuses everything, or
      # with one poisoned wholesale by a single bad entry — and per-name laziness is exactly what makes
      # the refusal usable rather than fatal to the whole vocabulary.
      test-control-the-un-offending-twin-publishes-protocol-complete = {
        expr =
          let
            published =
              (genMergeWith (
                genTypes
                // {
                  politeOf = {
                    name = "politeOf";
                    elemType = genTypes.str;
                    getSubOptions = _p: { };
                    getSubModules = null;
                    substSubModules = _m: null;
                    functor = {
                      name = "politeOf";
                      payload = null;
                      type = null;
                      binOp = a: _b: a;
                    };
                  };
                }
              )).types;
            protocolFields = [
              "_type"
              "name"
              "description"
              "descriptionClass"
              "deprecationMessage"
              "check"
              "merge"
              "emptyValue"
              "getSubOptions"
              "getSubModules"
              "substSubModules"
              "typeMerge"
              "nestedTypes"
              "functor"
            ];
            missing = ty: builtins.filter (f: !(ty ? ${f})) protocolFields;
          in
          {
            twinMissing = missing published.politeOf;
            shippedLeafMissing = missing published.str;
          };
        expected = {
          twinMissing = [ ];
          shippedLeafMissing = [ ];
        };
      };
    };

    # ── THE TREE-AS-A-TYPE MOUNTS ─────────────────────────
    # `(evalModuleTree …).type` is an option type built at the crossing site under nixpkgs' name for
    # a module-set type, `submodule`, so a real `lib.evalModules` mounts it, bare and inside every
    # member-taking combinator. The cells below pin the 180-cell family one cell per mount: a SERVED
    # cell against nixpkgs' fold of the same construction over nixpkgs' own `(evalModules …).type`,
    # and a REFUSED one, which nixpkgs refuses too, by its message. Every refused cell is a string
    # definition: inside a container it reaches the tree's own fold, whose domain guard refuses it
    # before the nested evaluation, naming the position; under `nullOr` alone nixpkgs'
    # check refuses it first. `ci/tests/nixpkgs-protocol.nix` pins the same family's parity in gen's
    # own evaluation.
    flake.testsError.tree-type =
      let
        family = import ./tests/_fixtures/tree-union-family.nix {
          inherit evalRequest;
          genMerge = gm;
          inherit nixpkgsLib;
        };
        T = family.T;
        table = builtins.fromJSON (builtins.readFile ./tests/_fixtures/tree-union-mount-table.json);
        riderRefusal =
          loc: file: "^gen-merge: option `${loc}' has definitions `submodule' cannot consume \\(${file}\\)$";
        calledFoldRefusal = "^gen-merge: `submodule' at option `s': its called `mergeDefs' does not evaluate the nested tree: a nested tree is a child of the one evaluation that holds it [(]`evalModuleTree'[)], read through its fold's threaded sibling, and no second evaluation is made for it$";
        # A caller composite over `el`, its `recarry` rebuilding through `rec_`: `good` rebuilds
        # itself, `bad` rebuilds a `listOf`.
        mkWrap =
          rec_: el:
          t.defineType {
            name = "wrap";
            carries.element = el;
            recarry = c: rec_ c.element;
            admits = _: true;
            mergeDefs = loc: defs: gm.mergeDefs loc el defs;
            substructure = {
              declares = _: { };
              modules = null;
              rebuild = _: null;
            };
          };
        good = el: mkWrap good el;
        bad = mkWrap (el: t.listOf el);
        subOf =
          type:
          t.submodule {
            options.s = gm.mkOption { inherit type; };
          };
        # A refused cell's position: one segment per container the construction nests the tree in.
        # A construction of `nullOr` alone never reaches the tree's fold: nixpkgs' own
        # check refuses the string first. A `listOf` names its element by nixpkgs `listOf`'s
        # segment.
        mountCell =
          c:
          let
            parts = builtins.filter builtins.isString (builtins.split "\\." c.construction);
            segment =
              f:
              if f == "listOf" then
                [ ''"\[definition 1-entry 1\]"'' ]
              else if f == "attrsOf" || f == "lazyAttrsOf" then
                [ "k" ]
              else
                [ ];
            # `postFold` adds no step and no check of its own, so it is transparent here as `nullOr` is
            nullableOnly = builtins.all (f: f == "nullOr" || f == "postFold") parts;
            recorded = table.${c.construction}.${c.definition};
          in
          {
            name = "test-mount-${builtins.replaceStrings [ "." ] [ "-" ] c.construction}-${c.definition}";
            value = {
              expr = family.foreign c.gen c.value;
            }
            // (
              if recorded == "SERVED" then
                { expected = family.foreign c.reference c.value; }
              else
                {
                  expectedError = {
                    type = "ThrownError";
                    msg =
                      if nullableOnly then
                        "^A definition for option `s' is not of type `${nixpkgsLib.escapeRegex c.reference.description}'\\. TypeError: Definition values:"
                      else
                        riderRefusal (builtins.concatStringsSep "\\." (
                          [ "s" ] ++ builtins.concatMap segment parts
                        )) "<unknown-file>";
                  };
                }
            );
          };
      in
      builtins.listToAttrs (map mountCell family.cells)
      // {
        # THE BOUNDARY CELL: a real nixpkgs `lib.evalModules` mounts a bare tree-type and reads its
        # value, a declared default included.
        test-a-bare-tree-mounts-in-nixpkgs = {
          expr =
            let
              tree = gm.evalModuleTree { } [
                {
                  options.a = gm.mkOption {
                    type = t.str;
                    default = "x";
                  };
                }
              ];
            in
            (nixpkgsLib.evalModules {
              modules = [
                {
                  options.x = nixpkgsLib.mkOption { type = tree.type; };
                  config.x = { };
                }
              ];
            }).config.x;
          expected = {
            a = "x";
          };
        };
        # The docs read answers: the tree's declarations under the prefix a foreign engine hands it,
        # each stamped with its `loc`.
        test-protocol-read-answers-the-field = {
          expr = builtins.mapAttrs (_: o: o.loc) (
            builtins.removeAttrs (
              (gm.evalModuleTree { } [ { options.a = gm.mkOption { type = t.str; }; } ]).type.getSubOptions
                [
                  "x"
                ]
            ) [ "_module" ]
          );
          expected = {
            a = [
              "x"
              "a"
            ];
          };
        };
        # The published option record answers nixpkgs' evaluated keys (`lib/modules.nix`
        # `serveOptions`; `ci/tests/option-record-keys.nix`); `valueMeta` at a gen type it refuses BY
        # NAME, never as an absent attribute its reader could not catch. The other positions are the
        # `option-record-keys` group.
        test-valueMeta-is-refused-by-name = {
          expr =
            ((gm.evalModuleTree { } [ { options.a = gm.mkOption { type = t.str; }; } ]).type.getSubOptions [
              "x"
            ]).a.valueMeta;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `x.a' does not answer `valueMeta': its type `[^']*' is gen-merge's own, which states no v2-merge metadata$";
          };
        };
        test-every-evaluated-option-key-is-present = {
          expr =
            let
              o =
                ((gm.evalModuleTree { } [ { options.a = gm.mkOption { type = t.str; }; } ]).type.getSubOptions [
                  "x"
                ]).a;
            in
            builtins.filter (k: !(o ? ${k})) [
              "value"
              "isDefined"
              "definitions"
              "definitionsWithLocations"
              "files"
              "highestPrio"
              "declarationPositions"
              "options"
              "valueMeta"
              "loc"
              "declarations"
              "__toString"
            ];
          expected = [ ];
        };
        # LIVE CONTROLS, same run: a completed leaf mounts, and the tree's own nesting still merges.
        #
        # (1) A protocol-COMPLETED gen-merge type mounts in a real `lib.evalModules` and its value
        # comes back.
        test-completed-leaf-still-mounts-control = {
          expr =
            (nixpkgsLib.evalModules {
              modules = [
                {
                  options.x = nixpkgsLib.mkOption { type = t.str; };
                  config.x = "ok";
                }
              ];
            }).config.x;
          expected = "ok";
        };
        # (2) The seam itself still merges: a parent tree nests a child through the child's `.type`.
        test-tree-still-nests-in-gen-merge-control = {
          expr =
            let
              child = gm.evalModuleTree { } [
                {
                  options.a = gm.mkOption {
                    type = t.str;
                    default = "x";
                  };
                }
              ];
            in
            cfg {
              modules = [
                { options.inner = gm.mkOption { type = child.type; }; }
                {
                  config.inner = {
                    a = "set";
                  };
                }
              ];
            };
          expected = {
            inner = {
              a = "set";
            };
          };
        };

        # The family is the class, and the class is enumerated by EVALUATION: every name in `types`
        # applied to a type at arity 0, 1 and 2 and to a list of types, kept when the result carries a
        # member other than a module set. A new member-taking combinator reds this cell until the
        # family covers it. `submodule` carries `moduleSet` and is the membership boundary itself.
        #
        # The five names skipped abort UNCATCHABLY on an arity misfit (`builtins.tryEval` cannot hold
        # a type error), and none takes a member: measured one process per name and arity, none
        # carries at any arity. A new name that aborts the same way reds this cell by its abort.
        test-the-family-covers-the-member-taking-census = {
          expr =
            let
              ap = f: x: if builtins.isFunction f then f x else null;
              carrying = v: builtins.isAttrs v && v ? carries && !(v.carries ? moduleSet);
              # The list arity first, so a list-taking combinator is never applied to a single type.
              arities = f: [
                (ap f [
                  t.str
                  t.str
                ])
                f
                (ap f t.str)
                (ap (ap f t.str) t.str)
              ];
              hit =
                v:
                let
                  r = builtins.tryEval (carrying v);
                in
                r.success && r.value;
              unappliable = [
                "defaultOnError"
                "defineType"
                "formatErrors"
                "mkOption"
                "mkType"
              ];
            in
            builtins.filter (n: !(builtins.elem n unappliable) && builtins.any hit (arities t.${n})) (
              builtins.attrNames t
            );
          expected = lib.unique (lib.sort lib.lessThan (map (f: f.of) (builtins.attrValues family.forms)));
        };

        # An undeclared key under a union is refused by name, as at a container element: the union
        # reaches the tree through its called fold, which is the strict one and carries no report.
        test-an-undeclared-key-under-a-union-is-refused-by-name = {
          expr = family.gen (t.either T t.str) {
            a = 1;
            zz = 2;
          };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `s\\.zz' is not declared by the nested tree that owns it \\(defined in <unknown-file>\\); the tree at `s' is merged where no undeclared report is carried$";
          };
        };

        # THE RIDER: the tree's fold refuses a definition outside its domain before the nested eval
        # runs, naming the option, where the loader used to refuse it as a module it could not load.
        test-a-bare-tree-refuses-a-string-before-its-nested-eval = {
          expr = family.gen T "hello";
          expectedError = {
            type = "ThrownError";
            msg = riderRefusal "s" "<unknown-file>";
          };
        };
        # …and it guards each arm of the fold, never the record: the fold stays a functor carrying
        # `.reported`, which the rich fold selects on, so the bare tree still reports what it drops.
        test-the-rider-keeps-the-fold-a-reporting-functor = {
          expr = {
            reported = T ? mergeDefs.reported;
            functor = T.mergeDefs ? __functor;
            undeclared =
              map (u: u.path)
                (gm.evalModuleTree { } [
                  { options.s = gm.mkOption { type = T; }; }
                  {
                    config.s = {
                      a = 1;
                      zz = 2;
                    };
                  }
                ]).undeclared;
          };
          expected = {
            reported = true;
            functor = true;
            undeclared = [
              [
                "s"
                "zz"
              ]
            ];
          };
        };

        # THE KEEP-SET: foreign mounts that fold only through gen's own evals stay values. A
        # `submodule`'s fold IS gen's `evalModuleTree`, the eval boundary, so a union inside one is
        # membership however the submodule is mounted; a fence that propagated a foreign mode into
        # nested gen evals would red the submodule rows.
        test-a-union-choosing-its-string-member-first-still-mounts = {
          expr = family.foreign (t.either t.str T) "hello";
          expected = "hello";
        };
        test-a-submodule-over-the-tree-still-mounts = {
          expr = family.foreign (subOf T) { s.a = 5; };
          expected = {
            s.a = 5;
          };
        };
        test-a-container-of-submodules-over-the-tree-still-mounts = {
          expr = family.foreign (t.attrsOf (subOf T)) { k.s.a = 5; };
          expected = {
            k.s.a = 5;
          };
        };
        test-a-submodule-over-a-string-first-union-still-mounts = {
          expr = family.foreign (subOf (t.either t.str T)) { s = "hello"; };
          expected = {
            s = "hello";
          };
        };
        test-a-deferred-module-still-mounts = {
          expr =
            (nixpkgsLib.evalModules {
              modules = [
                {
                  options.a = nixpkgsLib.mkOption { type = nixpkgsLib.types.int; };
                }
                (family.foreign t.deferredModule { a = 5; })
              ];
            }).config.a;
          expected = 5;
        };
        # A submodule-wrapped union over the tree, mounted, yields what gen's own eval yields for it:
        # the union is folded by the submodule's inner eval, which is gen's own.
        test-a-submodule-wrapped-union-mounts-a-module = {
          expr = family.foreign (subOf (t.either T t.str)) { s.a = 5; };
          expected = {
            s.a = 5;
          };
        };
        test-a-submodule-wrapped-union-mounts-a-string = {
          expr = family.foreign (subOf (t.either T t.str)) { s = "hello"; };
          expected = {
            s = "hello";
          };
        };

        # A caller composite whose `recarry` rebuilds ANOTHER type: no foreign fold rebuilds a type
        # through `recarry` (the export publishes the type's own fold), so abroad it folds its member
        # through the member's called fold, and the tree refuses by name, as in gen's own eval below.
        test-a-recarry-rebuilding-another-type-meets-the-called-fold-refusal-abroad = {
          expr = family.foreign (bad (t.either T t.str)) { a = 5; };
          expectedError = {
            type = "ThrownError";
            msg = calledFoldRefusal;
          };
        };
        # In gen's own eval the same composite folds its element by the called fold, since it carries
        # no `threaded` sibling, and the tree refuses: "A container that
        # does not thread it is REFUSED BY NAME — never a silent standalone evaluation". It yielded
        # `{ a = 5; }` before the switch. What carries it forward is a composite that threads the
        # sibling: `mergeDefs = { __functor = …; threaded = ev: …; }`, folding its element through `ev`.
        test-a-recarry-rebuilding-another-type-still-folds-in-gen = {
          expr = force (family.gen (bad (t.either T t.str)) { a = 5; });
          expectedError = {
            type = "ThrownError";
            msg = calledFoldRefusal;
          };
        };
        test-a-lawful-caller-composite-meets-the-called-fold-refusal-abroad = {
          expr = family.foreign (good (t.either T t.str)) { a = 5; };
          expectedError = {
            type = "ThrownError";
            msg = calledFoldRefusal;
          };
        };
        # A law-breaking composite over a leaf mounts with its own fold.
        test-a-law-breaking-composite-over-a-leaf-still-mounts = {
          expr = family.foreign (bad t.str) "hello";
          expected = "hello";
        };
        # …and so does one over a composite with no tree in it: its `recarry` is never read abroad.
        test-a-law-breaking-composite-over-a-composite-mounts-with-its-own-fold = {
          expr = family.foreign (bad (t.listOf t.str)) [ "x" ];
          expected = [ "x" ];
        };
        # The law, over the class: each combinator's `recarry` rebuilds a type of its own name.
        test-every-member-taking-combinator-recarries-to-itself = {
          expr = builtins.filter (
            n:
            let
              k = family.forms.${n}.mk t t.str;
            in
            (k.recarry (
              builtins.mapAttrs (_: c: if builtins.isList c then map (_: t.int) c else t.int) k.carries
            )).name != k.name
          ) (builtins.attrNames family.forms);
          expected = [ ];
        };

        # WHAT THE FENCE DOES NOT REACH, pinned so a change to either is a decision on the record.
        #
        # A foreign container over a gen union holding the tree: the STOCK one (nixpkgs `attrsOf`) is
        # re-homed in gen's eval as gen's own and folds (`ci/tests/nesting-threaded.nix`,
        # `nesting-threaded-fence`). An UNRECOGNISED one — a
        # non-default `placeholder` puts nixpkgs' `attrsWith` outside the six — threads through its
        # own `substSubModules` rebuild and gives nixpkgs' value.
        test-an-unrecognised-foreign-container-over-a-gen-union-threads-in-gen = {
          expr = family.gen (nixpkgsLib.types.attrsWith {
            elemType = t.either T t.str;
            placeholder = "host";
          }) { k.a = 5; };
          expected = {
            k.a = 5;
          };
        };
        # A caller fold closing over a union LEXICALLY carries no member, so no face of it is
        # rebuilt, and it calls the union's called fold, whose tree member refuses by name: the
        # called fold of a nesting type does not evaluate its tree.
        # It yielded `{ a = 5; }` before the switch. What carries the capability forward is the
        # threaded route: a caller fold states `mergeDefs.threaded = ev: …` and folds its union
        # through `ev` (the engine's threaded twin), so its tree is a child of the evaluation.
        test-a-lexical-closure-over-a-union-folds-abroad = {
          expr = force (
            family.foreign (t.defineType {
              name = "w";
              admits = _: true;
              mergeDefs = loc: defs: gm.mergeDefs loc (t.either T t.str) defs;
            }) { a = 5; }
          );
          expectedError = {
            type = "ThrownError";
            msg = calledFoldRefusal;
          };
        };
        # Control, same run: the same closure calling the union's PUBLISHED fold serves, at nixpkgs'
        # value.
        test-a-closure-over-a-unions-published-fold-is-served-abroad = {
          expr = family.foreign (t.defineType {
            name = "w";
            admits = _: true;
            mergeDefs = loc: defs: (t.either T t.str).merge loc defs;
          }) { a = 5; };
          expected = {
            a = 5;
          };
        };
      };

    # The shape-directed default-merge law's terminal arm. ci/tests/parity-surface.nix asserts THAT
    # it refuses and that the refusal is catchable; only this output can assert WHAT IT SAYS, and a
    # law whose whole contract is "a value or a NAMED refusal" (ADR-0025 §1) owes the name.
    # The text is `showConflict`'s, the ONE conflict text, naming every definition's file.
    # ★ Both patterns are anchored `^…$` — nix-unit SEARCHES `expectedError.msg`, so an unanchored
    # one pins a substring and would keep passing if the message grew a wrong clause on either side.
    # The one ERE metacharacter the messages carry, the `.` of the option path, is escaped.
    flake.testsError.default-merge-law = {
      # DIFFERING INTS are one of exactly two inputs that reach this arm — differing bools are OR'd
      # and differing strings are concatenated, so "scalars refuse" would be the wrong reading and
      # this cell is half of what fences it.
      test-differing-ints-refuse-by-name = {
        expr =
          gm.mergeDefaultOption
            [ "svc" "port" ]
            [
              {
                file = "<a>";
                value = 1;
              }
              {
                file = "<b>";
                value = 2;
              }
            ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `svc\\.port' has conflicting definitions:\\n- In `<a>': 1\\n- In `<b>': 2$";
        };
      };
      # A TYPE-HETEROGENEOUS definition list is the other one, and it reaches the same refusal by a
      # different route — no shape predicate holds of the list at all.
      test-heterogeneous-defs-refuse-by-name = {
        expr =
          gm.mergeDefaultOption
            [ "svc" "port" ]
            [
              {
                file = "<a>";
                value = 1;
              }
              {
                file = "<b>";
                value = "two";
              }
            ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `svc\\.port' has conflicting definitions:\\n- In `<a>': 1\\n- In `<b>': \"two\"$";
        };
      };
      # LIVE CONTROL, same run: the same law on the same option path with definitions that DO
      # combine. Without it both cells above are consistent with a law that refuses everything —
      # and the whole point of the ruled arm is that most shapes do not refuse.
      test-control-the-same-law-combines-rather-than-refusing = {
        expr =
          gm.mergeDefaultOption
            [ "svc" "port" ]
            [
              {
                file = "<a>";
                value = [ 1 ];
              }
              {
                file = "<b>";
                value = [ 2 ];
              }
            ];
        expected = [
          1
          2
        ];
      };
    };

    # THE UNTYPED OPTION'S REFUSALS. An option stating no `type` folds as nixpkgs'
    # `types.unspecified` at the four combining shapes and by the leaf fold elsewhere
    # (`mergeUntyped`); every refusal is the ONE conflict text, naming every definition's file
    # (ADR-0025 item 1). Three cells are green at gen-merge 8db2b9f, whose untyped fold was
    # agree-or-refuse and refused them by the same text: they pin that the text survives the new
    # fold. The shared-key cell carries its `mkoptiontype-default-merge` twin's text, which names the
    # key, so the two move together. RED for each was driven by a planted mutant,
    # recorded per cell.
    flake.testsError.untyped-default-merge =
      let
        heddle =
          a: b:
          (genMerge.evalModuleTree { } [
            { options.heddle = genMerge.mkOption { }; }
            {
              _file = "/demo/warp.nix";
              heddle = a;
            }
            {
              _file = "/demo/weft.nix";
              heddle = b;
            }
          ]).config.heddle;
      in
      {
        # nixpkgs' own law refuses here too. RED (a fold serving the last definition): ❌, a value and
        # no error.
        test-differing-ints-refuse-naming-files = {
          expr = heddle 1 2;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': 2\\n- In `/demo/warp\\.nix': 1$";
          };
        };
        # THE CARVE-OUT (parity criterion, owner 2026-09-25): nixpkgs' shallow `//` keeps warp's
        # `{ a = 1; }` and drops weft's without a word. The fold decides the key where it is read, so
        # the refusal names `heddle.a`. RED (the untyped fold as `mergeDefaultOption` unmodified): ❌,
        # a value and no error; (agree-or-refuse, 8db2b9f): ❌, the whole option refused unnamed.
        test-differing-values-at-a-shared-attrset-key-refuse-naming-files = {
          expr = heddle { a = 1; } { a = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `heddle\\.a' has conflicting definitions:\\n- In `/demo/weft\\.nix': 2\\n- In `/demo/warp\\.nix': 1$";
          };
        };
        # nixpkgs applies functions pointwise and then aborts uncatchably or silently unwraps a
        # `{ value = …; }` result, so there is no value to take. RED (the untyped fold as
        # `mergeDefaultOption` unmodified): ❌, a function and no error.
        test-functions-refuse-naming-files = {
          expr = heddle (x: [ x ]) (x: [ (x + 1) ]);
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a lambda>\\n- In `/demo/warp\\.nix': <a lambda>$";
          };
        };
        # Mixed shapes: nixpkgs' law refuses too. RED (a fold serving the last definition): ❌, a value
        # and no error.
        test-a-string-beside-an-int-refuses-naming-files = {
          expr = heddle "warp" 1;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': 1\\n- In `/demo/warp\\.nix': \"warp\"$";
          };
        };
      };

    # The REFUSING arms of a check-only `mkOptionType`'s default fold (lib/interface.nix
    # `importDescriptor`; the combining arms are ci/tests/parity-surface.nix's). Each refusal is the
    # ONE conflict text, naming every definition's file (ADR-0025 item 1). An attrset disagreement is
    # refused where its key is read (`unionAgreeing`), so its text is at the key's path (`heddle.a`)
    # and shows the definers' values at that key; the whole-option refusals (scalars, functions) stay
    # at `heddle`. Each RED was driven by a planted mutant, recorded per cell. Both patterns anchor
    # `^…$` and carry the whole multi-line message.
    flake.testsError.mkoptiontype-default-merge =
      let
        heddle =
          descriptor: a: b:
          (genMerge.evalModuleTree { } [
            { options.heddle = genMerge.mkOption { type = genMerge.mkOptionType descriptor; }; }
            {
              _file = "/demo/warp.nix";
              heddle = a;
            }
            {
              _file = "/demo/weft.nix";
              heddle = b;
            }
          ]).config.heddle;
        thread = {
          name = "thread";
          check = v: v != null;
        };
      in
      {
        # nixpkgs' own law refuses here too. RED (the default without the rider — `mergeDefaultOption`
        # refusing by its old text): ❌, the message named no file.
        test-differing-ints-refuse-naming-files = {
          expr = heddle thread 1 2;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': 2\\n- In `/demo/warp\\.nix': 1$";
          };
        };
        # THE CARVE-OUT (parity criterion, owner 2026-09-25): nixpkgs' shallow `//` keeps `{ a = 1; }`
        # (warp's, the first file's) and drops weft's without a word, so this fold keeps a named refusal. RED (the
        # default as nixpkgs' law unmodified): ☢, a value and no error.
        test-differing-values-at-a-shared-attrset-key-refuse-naming-files = {
          expr = heddle thread { a = 1; } { a = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `heddle\\.a' has conflicting definitions:\\n- In `/demo/weft\\.nix': 2\\n- In `/demo/warp\\.nix': 1$";
          };
        };
        # nixpkgs' function arm aborts uncatchably, or silently unwraps a `{ value = …; }` result, so
        # there is no value to take and the refusal stays (as for `anything`). RED (the
        # default as nixpkgs' law unmodified): ☢, a function and no error.
        test-functions-refuse-naming-files = {
          expr = heddle thread (x: [ x ]) (x: [ (x + 1) ]);
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a lambda>\\n- In `/demo/warp\\.nix': <a lambda>$";
          };
        };
        # A `setFunctionArgs` wrapper is a function to nixpkgs' `lib.isFunction`, so one wrapper
        # written twice takes that same refusal; the conflict text renders it as the
        # attrset it is. RED (the builtin `isFunction` at this site): ❌ NOERROR, a value served.
        test-one-functor-written-twice-refuses-naming-files =
          let
            f = nixpkgsLib.setFunctionArgs (x: [ x ]) { };
          in
          {
            expr = heddle thread f f;
            expectedError = {
              type = "ThrownError";
              msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a set>\\n- In `/demo/warp\\.nix': <a set>$";
            };
          };
        # A shared key compares each definer's own value slot (`slotsDiffer`), and identity is
        # sound only while DISTINCT closures stay unequal: two closures of one lambda over different
        # environments, and two function literals, refuse on all three evaluators. RED (a fold that
        # calls every shared function equal): ☢, a value and no error, ×3.
        test-distinct-closures-of-one-lambda-refuse-naming-files = {
          expr =
            let
              mkF = _: x: x;
            in
            heddle thread { a = mkF 1; } { a = mkF 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `heddle\\.a' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a lambda>\\n- In `/demo/warp\\.nix': <a lambda>$";
          };
        };
        test-two-function-literals-refuse-naming-files = {
          expr = heddle thread { a = y: y; } { a = y: y; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `heddle\\.a' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a lambda>\\n- In `/demo/warp\\.nix': <a lambda>$";
          };
        };
        # A NESTED disagreement: nixpkgs' shallow `//` keeps `{ p = 1; }` (warp's) and drops weft's `q`
        # without a word, so it is refused, at the top key the definitions disagree on. RED (the fold
        # deciding every shared key before it returns the set): ❌, the refusal named `heddle'.
        test-a-nested-disagreement-refuses-at-the-top-key = {
          expr = heddle thread { a.p = 1; } { a.q = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `heddle\\.a' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a set>\\n- In `/demo/warp\\.nix': <a set>$";
          };
        };
        # R-4's FENCE: a descriptor stating `verify` is a gen leaf, whose no-fold default stays
        # `mergeLeaf` — lists that nixpkgs' law would concatenate are still refused. RED (the
        # `verify` guard struck from `importDescriptor`): ☢, a value and no error.
        test-control-a-verify-descriptor-keeps-agree-or-refuse = {
          expr = heddle {
            name = "thread";
            verify = _: null;
          } [ "warp" ] [ "weft" ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a list>\\n- In `/demo/warp\\.nix': <a list>$";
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

    # ── THE EVALUATOR DOOR AND THE DECLARATION FOLD, by their MESSAGES ────────────────────────
    # `tryEval` discards message text, so the containment readings in `ci/tests/one-evaluator.nix`
    # say THAT these refuse and never WHICH refusal was raised — and "it threw" passes on any
    # combinator carrying one refusal anywhere in it. These cells read the text.
    flake.testsError.one-evaluator = {
      # ★ THE DOOR NAMES THE TERMS IT DID NOT FIND, at the CONSTRUCTION call, instead of letting a
      # non-evaluator through to die as `attribute 'mkRoots' missing` somewhere inside the knot —
      # an interpreter error naming a gen-merge line, uncatchable by the caller and silent about
      # which of its dependencies was wrong. The refusal is a value the door RETURNS and the
      # construction raises, which is what makes the text assertable at all.
      test-a-scope-missing-its-evaluator-terms-refuses-naming-them = {
        expr = builtins.deepSeq (genMergeWithScope { eval = x: x; }).evalModuleTree null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: declares a `scope' with no mkRoots, graph.node, mkKinds, mkKind, mintNtaId, decodeNta, graph.empty — the evaluator terms this engine drives the module-tree knot through$";
        };
      };
      # A NESTED term is a path, named as gen-scope publishes it: the real evaluator with one graph
      # constructor taken out of its namespace is refused for that path alone, not for `graph`.
      test-a-scope-missing-a-nested-term-refuses-naming-its-path = {
        expr =
          builtins.deepSeq
            (genMergeWithScope (genScope // { graph = removeAttrs genScope.graph [ "node" ]; })).evalModuleTree
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: declares a `scope' with no graph.node — the evaluator terms this engine drives the module-tree knot through$";
        };
      };
      # A path through a value that is not a record is absent, every term under it named.
      test-a-scope-whose-graph-is-no-record-refuses-naming-the-terms-under-it = {
        expr = builtins.deepSeq (genMergeWithScope (genScope // { graph = 5; })).evalModuleTree null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: declares a `scope' with no graph.node, graph.empty — the evaluator terms this engine drives the module-tree knot through$";
        };
      };
      # The minting knot's terms are the door's too: without them the root evaluation aborted inside
      # the knot (`attribute 'mkKinds' missing`), uncatchably.
      test-a-scope-missing-a-minting-term-refuses-naming-it = {
        expr =
          builtins.deepSeq (genMergeWithScope (removeAttrs genScope [ "mkKinds" ])).evalModuleTree
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: declares a `scope' with no mkKinds — the evaluator terms this engine drives the module-tree knot through$";
        };
      };
      # The `null` arm is separate because it is the one a caller reaches by wiring a dependency
      # that did not resolve, and the reason it deserves is about the consolidation rather than
      # about a field list: there is no second driver left to fall back to.
      test-a-null-scope-refuses-saying-there-is-no-second-driver = {
        expr = builtins.deepSeq (genMergeWithScope null).evalModuleTree null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: declares no `scope' — the module tree is evaluated on the one universal graph evaluator, and there is no second driver to fall back to$";
        };
      };
      # ★ THE FOLD NAMES WHAT WAS DEMANDED AND WHERE THE REPAIR IS. A refusal saying only "this
      # module is inadmissible" would leave the author to re-derive which of the two planes they
      # crossed, over a module set the engine has already walked. At `3aa6dac` this shape read
      # `infinite recursion encountered`, which names neither the module, the plane, nor a repair.
      test-a-config-dependent-option-key-set-refuses-at-the-fold = {
        expr = realize {
          modules = [
            (
              { config, ... }:
              {
                options = {
                  flag = gm.mkOption {
                    type = t.bool;
                    default = true;
                  };
                }
                // (if config.flag then { extra = gm.mkOption { type = t.int; }; } else { });
              }
            )
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a module read `config' while its own declarations were being folded, .*Declare the option unconditionally and gate its `config' instead, or compose the modules before evaluation rather than through `imports = \\[ config\\.… \\]'$";
        };
      };
      # ★ THE GUARD'S DEPTH. The same read, two groups down: the key set at `g.h.k` is reached only
      # by the guard's own recursion into groups, which is a descent of its own rather than
      # `declLeafEntries`'s, so nothing else in the suites pins how far it goes. A walk that stops
      # at the top level is cheaper and green on every other cell, and this module then reads
      # `infinite recursion encountered` — uncatchable and unnamed — instead of the refusal.
      test-a-config-dependent-key-set-three-groups-down-refuses-at-the-fold = {
        expr = realize {
          modules = [
            (
              { config, ... }:
              {
                options.flag = gm.mkOption {
                  type = t.bool;
                  default = true;
                };
                options.g.h.k =
                  if config.flag then
                    {
                      leaf = gm.mkOption {
                        type = t.str;
                        default = "d";
                      };
                    }
                  else
                    { };
              }
            )
          ];
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a module read `config' while its own declarations were being folded, .*Declare the option unconditionally and gate its `config' instead, or compose the modules before evaluation rather than through `imports = \\[ config\\.… \\]'$";
        };
      };
      # LIVE CONTROL, same run: the same reader over a module set that crosses no plane evaluates.
      # Without it the four cells above are consistent with a door and a fold that refuse
      # everything, which is a broken library passing its own oracle.
      test-the-door-and-the-fold-admit-an-ordinary-module-control = {
        expr = cfg {
          modules = [
            {
              options.ordinary = gm.mkOption {
                type = t.str;
                default = "d";
              };
            }
          ];
        };
        expected = {
          ordinary = "d";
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
      };

    # ── `withArgs`'s reserved keys ────────────────────────────────────────────────────────────
    # The inlet refuses a key a submodule's own evaluation would write over, AT THE MOMENT THE
    # CALLER STATES IT, and names the key. Refusing at the eval sites instead would be too late in
    # two ways: the loss would already have happened, and the caller's name for it would be gone.
    #
    # ★ THERE ARE THREE. `config`, `options` and `prefix` are injected by the ENGINE, at both strata
    # (`lib/modules.nix` `declArgs` and `baseArgs`), and the supplied set, on the RIGHT of `//` as in
    # nixpkgs' `doCollect`, may not state them. The engine refuses those three itself (`engine-reserved-args` below), but
    # only when a module is applied; the inlet answers when the caller states the key. `name` is not
    # one: `submodule` states it as a `_module.args` definition, which the caller's outranks
    # (`nixpkgs-protocol` `test-submodule-name-caller-specialArgs-wins`).
    #
    # Each cell reads the TEXT, not merely that it threw: `tryEval` discards the message, and "it
    # threw" passes on any refusal anywhere in the construction.
    # ── THE `name` REFUSAL NAMES ITS FILES IN THE RECORD'S ORDER ──────────────────────
    # A positioned child's `name` defined twice at one priority refuses as a module argument defined twice. gen's
    # `_module.args` record already lists the definitions in nixpkgs' order (`moduleOwn.definitions`), and the
    # refusal enumerates the same definitions, so it names their files in that order: one option, one definition
    # order. The refusal's TEXT is no parity claim (2026-10-20: ADR-0039 bounds a refusal to its
    # class), so each cell pins gen's own text, and its nixpkgs twin beside it pins nixpkgs' definition order.
    # The construction is `tests/_fixtures/published-module-set.nix`, read on gen's engine (`gm`), on the export
    # bridge (`bx`) and on nixpkgs (`np`), at the sites where the position meets a stated `name`: the type reused
    # (`again`), the child, `extendModules { prefix; }` and the type's `getSubOptions` (`docs`, where the
    # placeholder meets a type module's). `edge`: a type module stating a plain `name` beside a definition and the
    # position, with the type declared once (`located`) and twice (`redecl`, so gen holds no root).
    # RED before the landing: every gen cell, which listed the fold order and labelled the position
    # `<position>` (`againNm` of `shNamePlain` read `cfg.nix, <unknown-file>, <position>`).
    flake.testsError.published-module-set =
      let
        fx = import ./tests/_fixtures/published-module-set.nix {
          gm = genMerge;
          np = nixpkgsLib;
        };
        genText =
          files:
          "^gen-merge: module argument `name' \\(`_module\\.args\\.name'\\) is defined multiple times, and a module argument must be unique; defined in ${builtins.concatStringsSep ", " files}$";
        npText =
          loc: defs:
          "^The option `${loc}\\._module\\.args\\.name' is defined multiple times while it's expected to be unique\\.\n\nDefinition values:\n${
            builtins.concatStringsSep "" (
              map (d: "- In `${builtins.elemAt d 0}': \"${builtins.elemAt d 1}\"\n") defs
            )
          }Use `lib\\.mkForce value` or `lib\\.mkDefault value` to change the priority on any of these definitions\\.\n?$";
        # one row: the cell read on each arm, gen's two against gen's text and nixpkgs' against its own
        row = cell: read: loc: defs: {
          "test-gm-${cell}-names-the-record-order" = {
            expr = read "gm";
            expectedError = {
              type = "ThrownError";
              msg = genText (map builtins.head defs);
            };
          };
          "test-bx-${cell}-names-the-record-order" = {
            expr = read "bx";
            expectedError = {
              type = "ThrownError";
              msg = genText (map builtins.head defs);
            };
          };
          "test-np-${cell}-names-the-record-order" = {
            expr = read "np";
            expectedError = {
              type = "ThrownError";
              msg = npText loc defs;
            };
          };
        };
        raw =
          v: k: a:
          force (fx.raw a v k);
        edge = shape: a: force (fx.edge a shape);
        defName = name: [
          name
          "def-name"
        ];
        sub = [
          "type\\.nix"
          "sub"
        ];
        again = [
          "<unknown-file>"
          "again"
        ];
      in
      row "namePlain-again" (raw "namePlain" "againNm") "sub\\.again" [
        (defName "def\\.nix")
        sub
        again
      ]
      // row "shNamePlain-again" (raw "shNamePlain" "againNm") "sub\\.again" [
        (defName "cfg\\.nix")
        sub
        again
      ]
      // row "sh-again" (raw "sh" "againNm") "sub\\.again" [
        sub
        again
      ]
      // row "tmOD-again" (raw "tmOD" "againNm") "sub\\.again" [
        sub
        again
      ]
      // row "namePlain-child" (raw "namePlain" "childNm") "sub" [
        (defName "def\\.nix")
        [
          "<unknown-file>"
          "sub"
        ]
      ]
      // row "namePlain-extP" (raw "namePlain" "extPNm") "elsewhere" [
        (defName "def\\.nix")
        [
          "<unknown-file>"
          "sub"
        ]
      ]
      // row "tmOD-docs" (raw "tmOD" "docsNm") "p" [
        [
          "tn\\.nix"
          "tn"
        ]
        [
          "<unknown-file>"
          "‹name›"
        ]
      ]
      // row "edge-located" (edge "located") "s" [
        (defName "cfg\\.nix")
        [
          "tm\\.nix"
          "tm"
        ]
        [
          "<unknown-file>"
          "s"
        ]
      ]
      // row "edge-redecl" (edge "redecl") "s" [
        (defName "cfg\\.nix")
        [
          "tm\\.nix"
          "tm"
        ]
        [
          "<unknown-file>"
          "s"
        ]
      ];

    # ── AN EVALUATION ITS IMPORTER LOCATES IS NAMED ─────────────────────────────────────
    # The published module set locates the type's own modules by the evaluation's `root` and places the name
    # modules around them (`typeOver`), which needs the evaluation to be positioned or closed by the name
    # placeholder. Every `root` the engine passes is such a child; an evaluation located by a root and neither
    # refuses by name when its set is read, where it would publish its modules unlocated. The engine's rule record
    # is reached through the published `scope` formal (`_fixtures/scope-probe.nix`), with every child's `result`
    # reporting its knot as neither positioned nor closed. A `submodule` option's closed child is the located
    # evaluation production builds (a non-null group `root`); its module arguments read the guard at both of its
    # sites: `moduleType` through `typeOver`, `extendModules` through the extension's own set.
    # RED before the landing: the set was served, one module long.
    flake.testsError.located-evaluation-is-named =
      let
        probe = import ./tests/_fixtures/scope-probe.nix { inherit genScope genMergeWithScope; };
        unheld =
          attributes:
          attributes
          // {
            result =
              self: id:
              let
                v = attributes.result self id;
              in
              if id != "module-tree" && builtins.isAttrs v && v ? _own then
                v
                // {
                  _own = v._own // {
                    holds = false;
                  };
                }
              else
                v;
          };
        located =
          wrap:
          let
            pm = probe.probeWith wrap;
          in
          (pm.evalModuleTree { } [
            {
              options.s = pm.mkOption {
                type = pm.types.submodule (
                  { moduleType, extendModules, ... }:
                  {
                    options.typeSet = pm.mkOption { default = builtins.length moduleType.getSubModules; };
                    options.extended = pm.mkOption { default = builtins.attrNames (extendModules { }).config; };
                  }
                );
              };
            }
          ]).config.s;
        unnamed = {
          type = "ThrownError";
          msg = "^gen-merge: an evaluation located by its importer \\(`root'\\) is neither positioned nor closed by the name placeholder, so its module set has no place for the name modules and is not published$";
        };
      in
      {
        # Control: the held child publishes its set (two modules) and extends.
        test-a-located-child-not-held-refuses-its-module-type = {
          expr = withControl (located (a: a)).typeSet 2 (located unheld).typeSet;
          expectedError = unnamed;
        };
        test-a-located-child-not-held-refuses-its-extension = {
          expr = withControl (located (a: a)).extended [ "extended" "typeSet" ] (located unheld).extended;
          expectedError = unnamed;
        };
      };

    # ── THE TWO COLLECTIONS OF ONE MODULE SET AGREE, NODE BY NODE ──────────────────────────
    # A graph reader pairs the merge path's entries with the identity-keyed closure by index (`alignedGraph`), so
    # every index is checked first. The `positions` rule is handed a collection whose nodes 1 and 2 are swapped,
    # through the published `scope` formal: an anonymous pair isolates the shape comparison, a pair of `key`-stated
    # modules the key comparison. Control: the identity permutation refuses nothing.
    flake.testsError.module-family-agreement =
      let
        probe = import ./tests/_fixtures/scope-probe.nix { inherit genScope genMergeWithScope; };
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

    # ── A TREE CLOSED BY THE NAME PLACEHOLDER SAYS SO WHEN IT IS BUILT ─────────────────────
    # Which of a tree's modules is the engine's name placeholder is stated by the binding that appends it
    # (`closedTree`), as nixpkgs' `submoduleWith` knows its placeholder because it placed it; no module is compared
    # to find out. A published extension module is read by no one, so its `name`, defined nowhere at the top level
    # (home-manager's `specialisation`), is never forced, and a user's module equal to the placeholder stays the
    # user's. RED before the landing: the first refused "module argument `name' is not defined" (a deep `==`
    # reaching `content` under every symbol order), and the second read the name module first and dropped the
    # user's.
    flake.testsError.closed-by-the-name-placeholder =
      let
        published =
          ext:
          (gm.evalModuleTree { } [
            (
              { name, extendModules, ... }:
              {
                options.s = gm.mkOption {
                  type = (extendModules { modules = [ (ext name) ]; }).type;
                  default = { };
                };
              }
            )
          ]).options.s.type.getSubModules;
        argsOf =
          m:
          if !builtins.isAttrs m then
            builtins.typeOf m
          else if m ? imports then
            map argsOf m.imports
          else
            builtins.attrNames m;
      in
      {
        # every pair the old test compared but `content` is the placeholder's, so it forced `name` in every order
        test-an-extension-reading-an-undefined-name-is-published-unread = {
          expr = builtins.length (
            published (name: {
              _file = "<unknown-file>";
              _module.args.name = gm.mkOptionDefault name;
            })
          );
          expected = 2;
        };
        # nixpkgs' order: the evaluation's own module, then the user's
        test-a-module-equal-to-the-placeholder-stays-the-users = {
          expr = map argsOf (
            published (_: {
              _file = "<unknown-file>";
              _module.args.name = gm.mkOptionDefault "‹name›";
            })
          );
          expected = [
            [ "lambda" ]
            [
              [
                "_file"
                "_module"
              ]
            ]
          ];
        };
      };

    # ── `submodule`'s `name`: WHICH refusal fires ──────────────────────────────
    # The value plane (`nixpkgs-protocol` `test-submodule-name-*`) holds THAT nixpkgs and gen both
    # refuse; these hold WHY, so a refusal for an unrelated reason cannot pass. Two definitions of
    # `name` at one priority refuse as a module argument defined twice, naming both files in the record's
    # order: with definitions the position (`<unknown-file>`, as the record and nixpkgs label it) is the
    # second, over none the `‹name›` placeholder is (an anonymous module, so the two read as one file's two
    # definitions).
    # A module reading `name` on the DECLARATION plane (`imports`, an option key) refuses by name as
    # any value-stratum argument does there (ADR-0033); nixpkgs overflows (infinite recursion) and
    # gen served the position's step before the name became a definition.
    flake.testsError.submodule-name =
      let
        reader =
          { name, ... }:
          {
            options.a = gm.mkOption {
              type = t.str;
              default = name;
            };
          };
        under =
          type: defs:
          (gm.evalModuleTree { } [
            { options.s = gm.mkOption { inherit type; }; }
            { s = defs; }
          ]).config.s;
        twice = files: {
          type = "ThrownError";
          msg = "^gen-merge: module argument `name' \\(`_module\\.args\\.name'\\) is defined multiple times, and a module argument must be unique; defined in ${files}$";
        };
        declRead = {
          type = "ThrownError";
          msg = "^gen-merge: a module read the module argument `name' while its own declarations were being folded.*";
        };
      in
      {
        test-a-plain-definition-and-the-position-are-defined-twice = {
          expr =
            (under (t.attrsOf (
              t.submodule [
                reader
                { _module.args.name = "plain"; }
              ]
            )) { x = { }; }).x.a;
          expectedError = twice "<unknown-file> \\(2 definitions\\)";
        };
        test-an-option-default-ties-the-placeholder = {
          expr =
            (under (t.submodule [
              reader
              { _module.args.name = gm.mkOptionDefault "od"; }
            ]) (gm.mkIf false { })).a;
          expectedError = twice "<unknown-file> \\(2 definitions\\)";
        };
        test-a-declaration-reading-name-in-imports-refuses-by-name = {
          expr =
            (under (t.attrsOf (
              t.submodule (
                { name, ... }:
                {
                  imports = if name == "x" then [ { options.a = gm.mkOption { default = "ix"; }; } ] else [ ];
                }
              )
            )) { x = { }; }).x;
          expectedError = declRead;
        };
        test-a-declaration-reading-name-as-an-option-key-refuses-by-name = {
          expr =
            (under (t.attrsOf (
              t.submodule (
                { name, ... }:
                {
                  options.${name} = gm.mkOption { default = "k"; };
                }
              )
            )) { x = { }; }).x;
          expectedError = declRead;
        };
        # LIVE CONTROL, same run: a caller's `name` is served on the declaration plane, as nixpkgs'
        # `specialArgs` are, so the two cells above refuse the position's name and not the read.
        test-control-a-callers-name-is-served-on-the-declaration-plane = {
          expr =
            (under (t.attrsOf (
              (t.submodule (
                { name, ... }:
                {
                  options.${name} = gm.mkOption { default = "k"; };
                }
              )).withArgs
                { name = "caller"; }
            )) { x = { }; }).x;
          expected.caller = "k";
        };
      };

    # ── the engine's reserved keys ──────────────────────────────────────────────────────────────
    # `evalModuleTree`/`declaredOptions { specialArgs }` put the caller's set on the RIGHT of the
    # engine's `config`/`options`/`prefix`, as nixpkgs' `evalModules` does, so a caller key among those
    # three is what a module reading it receives (ADR-0039). The module takes no
    # formals and reads its key only in an option default, so the declaration guard never forces
    # `declArgs` and the `evalModuleTree` answers come from `baseArgs`; the `declaredOptions` answers
    # come from `declArgs`.
    flake.testsError.engine-reserved-args =
      let
        reads = k: args: {
          options.sel = gm.mkOption {
            type = t.raw;
            default = args.${k};
          };
        };
        engine = sa: k: (gm.evalModuleTree { specialArgs = sa; } [ (reads k) ]).options.sel.default;
        declared = sa: k: (gm.declaredOptions { specialArgs = sa; } [ (reads k) ]).sel.default;
        # One answer per key, per door: REFUSED, the caller's value, or LOST (the engine's won).
        answer =
          e:
          let
            r = builtins.tryEval e;
          in
          if !r.success then
            "REFUSED"
          else if r.value == "CALLER" then
            "CALLER"
          else
            "LOST";
        viaWithArgs = k: answer ((t.submodule [ { } ]).withArgs { ${k} = "CALLER"; }).specialArgs.${k};
        one = k: { ${k} = "CALLER"; };
      in
      {
        # `withArgs` and the engine's two strata are separate inlets, so this cell holds them to one
        # answer per key. `name`, `lib` and
        # `anArg` are the controls: every door admits them. Each answer comes through `tryEval`, so this
        # cell is also the catchability oracle.
        test-withArgs-and-both-engine-strata-agree-per-key = {
          expr = builtins.listToAttrs (
            map
              (k: {
                name = k;
                value = {
                  withArgs = viaWithArgs k;
                  engine = answer (engine (one k) k);
                  declared = answer (declared (one k) k);
                };
              })
              [
                "config"
                "options"
                "prefix"
                "name"
                "lib"
                "anArg"
              ]
          );
          expected =
            let
              all3 = v: {
                withArgs = v;
                engine = v;
                declared = v;
              };
            in
            {
              config = all3 "CALLER";
              options = all3 "CALLER";
              prefix = all3 "CALLER";
              name = all3 "CALLER";
              lib = all3 "CALLER";
              anArg = all3 "CALLER";
            };
        };
      };

    # ── AN ENGINE INSTANTIATED WITH `lib = null` NAMES THE NULL INSTANCE WHERE A MODULE READS IT ──
    # The value plane (`tests/lib-instantiation.nix`) asserts that the read is refused; this pins which
    # refusal fired, so a null instance never reads as an engine built with no `lib`.
    flake.testsError.lib-instantiation = {
      test-a-given-null-lib-is-refused-by-name-where-read = {
        expr =
          let
            E = genMergeWithLib null;
          in
          builtins.seq
            (E.evalModuleTree { } [
              { options.weft = E.mkOption { type = E.types.str; }; }
              ({ lib, ... }: { config.weft = builtins.seq lib "read"; })
            ]).config.weft
            null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a module read the module argument `lib', and this engine was instantiated with `lib = null', a null instance the module system it replaces refuses: instantiate it with a library set, or omit `lib' for an engine that hands its modules none$";
        };
      };
    };

    # ── A DECLARING MODULE READING AN UNSERVED ARGUMENT IS POINTED AT `specialArgs` ──────────────
    # `genMerge` is instantiated with no `lib`, so a `{ lib, ... }:` module reading `lib` while declaring
    # options reads an argument nothing serves (den #766). The refusal keeps the declaration-guard class
    # prefix and names the remedy, `specialArgs`, and the missing instantiating `lib`.
    flake.testsError.unserved-declaration-argument = {
      test-lib-on-a-no-lib-engine-points-at-specialArgs = {
        expr =
          force
            (gm.evalModuleTree { } [
              (
                { lib, ... }:
                {
                  options = builtins.seq lib { weft = gm.mkOption { type = t.str; }; };
                }
              )
            ]).options;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a module read the module argument `lib' while its own declarations were being folded.*instantiated without a `lib'.*`specialArgs'.*";
        };
      };
    };

    # ── WHICH REFUSAL FIRED WHEN A FOREIGN SELF-MERGE IS DECLINED ───────────────────────────────
    # The containment itself is a boolean and is asserted on the value plane
    # (`tests/nixpkgs-protocol.nix`). WHICH refusal fired is a claim about the message, which
    # `tryEval` discards — so it belongs here, the same split `union-merge` above makes.
    #
    # At HEAD these cells did not fail, they killed the runner: nixpkgs' `either.typeMerge` unfolds
    # `types.json` forever and dies with an interpreter error rather than a `throw`. The message
    # below only exists because the boundary declines to make the call at all.
    flake.testsError.foreign-selfmerge = {
      # The pair the message names is `nullOr'/`nullOr' because that is `types.json`'s own `.name` —
      # the pre-existing spelling the throw site interpolates, not something the guard introduces.
      # Without the reason clause the message would read as an ordinary name mismatch between two
      # identically-named types, which is a different defect with a different fix.
      test-undecidable-foreign-selfmerge-refused-by-name = {
        expr = declaredTwice nixpkgsLib.types.json nixpkgsLib.types.json;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(`nullOr' and `nullOr', whose structure does not bottom out within the boundary's type-walk fuel \\(32\\)\\); declared in a\\.nix, b\\.nix$";
        };
      };
      # The CLASS, not the two names. `serializableValueWith` is a public constructor and every
      # container over an undecidable type is undecidable too, so a guard keyed on `json`/`toml` by
      # name would let both through to the same abort. `listOf json` is the nesting; the message is
      # the container's, and the reason still names the ceiling that was reached.
      test-a-container-over-an-undecidable-type-is-refused-too = {
        expr = declaredTwice (nixpkgsLib.types.listOf nixpkgsLib.types.json) (
          nixpkgsLib.types.listOf nixpkgsLib.types.json
        );
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(`listOf' and `listOf', whose structure does not bottom out within the boundary's type-walk fuel \\(32\\)\\); declared in a\\.nix, b\\.nix$";
        };
      };
      # LIVE CONTROL, same run, and it is wrapped in `tryEval` ON PURPOSE: an `expectedError` cell
      # whose control is left to throw would throw the very message the cells above pin, and a
      # boundary that refused EVERY foreign pair would score green on all three. Reading the control
      # as a VALUE is what makes that impossible — a decidable foreign pair still reaches nixpkgs'
      # own `typeMerge` and comes back with a real merged type.
      test-a-decidable-foreign-pair-still-merges-control = {
        expr = (builtins.tryEval (declaredTwice nixpkgsLib.types.number nixpkgsLib.types.number));
        expected = {
          success = true;
          value = "either";
        };
      };
    };
    # ── WHICH REFUSAL FIRES ON A CYCLIC TYPE ──────────────────────────────────
    # The containment is asserted on the value plane (`tests/cyclic-types.nix`); these pin the
    # message. Before the spine and the relation took the fuel, each cyclic cell aborted uncatchably
    # (`infinite recursion encountered`, `max-call-depth exceeded`) instead of refusing, and the
    # finite chain was answered.
    flake.testsError.cyclic-types =
      let
        spine = gm.types.nullOr (gm.types.listOf spine);
        # the same cycle through a copy stating no module set: the spine asks a container's own
        # `getSubModules = null` only once the rest of its chain is shown to bottom out, so the cycle still spends the
        # fuel and refuses by name; asking it first would re-enter the record's own walk, uncatchably
        spineNulled = gm.types.nullOr (gm.types.listOf spineNulled // { getSubModules = null; });
        json = gm.types.nullOr (
          gm.types.oneOf [
            gm.types.int
            (gm.types.attrsOf json)
            (gm.types.listOf json)
          ]
        );
        nest =
          n: c: x:
          if n == 0 then x else c (nest (n - 1) c x);
        sub = gm.types.submodule { options.y = gm.mkOption { type = gm.types.int; }; };
        spent =
          field:
          "^gen-merge: cannot read `${field}' of the option type `listOf': its element chain forwards through more containers than the walk's fuel \\(32\\), as a cycle through containers alone does and as a finite chain nested that deep does\\. Close a cycle through a union \\(either, oneOf\\) or a submodule, which answer for themselves; nest a finite chain less deeply$";
      in
      {
        test-a-container-only-cycle-refuses-getSubModules-by-name = {
          expr = spine.getSubModules;
          expectedError = {
            type = "ThrownError";
            msg = spent "getSubModules";
          };
        };
        test-a-container-only-cycle-through-a-nulled-copy-refuses-getSubModules-by-name = {
          expr = spineNulled.getSubModules;
          expectedError = {
            type = "ThrownError";
            msg = spent "getSubModules";
          };
        };
        test-a-container-only-cycle-refuses-getSubOptions-by-name = {
          expr = spine.getSubOptions [ ];
          expectedError = {
            type = "ThrownError";
            msg = spent "getSubOptions";
          };
        };
        # The same text serves a FINITE chain past the fuel, the price's other cause: 34 nested
        # containers over a submodule.
        test-a-finite-chain-past-the-fuel-refuses-getSubModules-by-name = {
          expr = (nest 34 gm.types.listOf sub).getSubModules;
          expectedError = {
            type = "ThrownError";
            msg = spent "getSubModules";
          };
        };
        test-a-cyclic-type-declared-twice-refuses-by-name = {
          expr = declaredTwice json json;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `x' is declared with types that do not merge \\(`nullOr' and `nullOr', whose structure does not bottom out within the boundary's type-walk fuel \\(32\\)\\); declared in a\\.nix, b\\.nix$";
          };
        };
        # LIVE CONTROL, read as a value for the reason `foreign-selfmerge` gives: a guard refusing
        # every pair would score green on the three above.
        test-control-a-union-closed-cycle-answers-its-spine = {
          expr = builtins.tryEval json.getSubModules;
          expected = {
            success = true;
            value = null;
          };
        };
      };
    # File threading (ci/tests/file-thread.nix): the refusal TEXT names the file a wrapped
    # declaration came from, at top level and inside a `submodule` def (`lib/types.nix`
    # `defToModule` wraps each def with `setDefaultModuleLocation`). Each wrapped arm has a
    # direct-`_file` control carrying the same message.
    flake.testsError.file-thread =
      let
        F = "/real/F.nix";
        sdml = file: m: {
          _file = file;
          imports = [ m ];
        };
        declA = {
          _file = "/real/A.nix";
          options.a = gm.mkOption { type = t.int; };
        };
        redeclare =
          m:
          (gm.evalModuleTree { } [
            declA
            m
          ]).options.a.type.name;
        strA = {
          options.a = gm.mkOption { type = t.str; };
        };
        freeformA = {
          _file = "/real/A.nix";
          freeformType = t.int;
        };
        freeform =
          m:
          builtins.deepSeq (cfg {
            modules = [
              freeformA
              m
            ];
          }) null;
        declaredMsg = "^gen-merge: option `a' is declared with types that do not merge \\(`int' and `string'\\); declared in /real/A\\.nix, /real/F\\.nix$";
        freeformMsg = "^gen-merge: the freeform type is defined with types that do not merge \\(`int' and `string'\\); defined in /real/A\\.nix, /real/F\\.nix$";
      in
      {
        test-declared-in-names-wrapped-file = {
          expr = redeclare (sdml F strA);
          expectedError = {
            type = "ThrownError";
            msg = declaredMsg;
          };
        };
        test-declared-in-direct-file-control = {
          expr = redeclare (strA // { _file = F; });
          expectedError = {
            type = "ThrownError";
            msg = declaredMsg;
          };
        };
        test-declared-in-inside-submodule-names-def-file = {
          expr =
            (gm.evalModuleTree { } [
              {
                options.s = gm.mkOption {
                  type = t.submodule {
                    _file = "/real/SUB.nix";
                    options.a = gm.mkOption { type = t.int; };
                  };
                };
              }
              # A FUNCTION def: a submodule reads an attrset def as config, and only a module
              # can declare an option.
              {
                _file = F;
                config.s = _: strA;
              }
            ]).config.s.a;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `s\\.a' is declared with types that do not merge \\(`int' and `string'\\); declared in /real/SUB\\.nix, /real/F\\.nix$";
          };
        };
        test-freeform-defined-in-names-wrapped-file = {
          expr = freeform (sdml F { freeformType = t.str; });
          expectedError = {
            type = "ThrownError";
            msg = freeformMsg;
          };
        };
        test-freeform-defined-in-direct-file-control = {
          expr = freeform {
            _file = F;
            freeformType = t.str;
          };
          expectedError = {
            type = "ThrownError";
            msg = freeformMsg;
          };
        };
      };

    # A FOREIGN TYPE'S `check` IS APPLIED BEFORE ITS FOLD (`../tests/foreign-leaf-check.nix` holds the
    # class table). The refusal names the option, the type's description and the failing file; the
    # two further cells are the ones whose stock arm was not a catchable refusal at all — a hybrid
    # descriptor's own `mergeDefs` fed a non-list, and a gen `listOf` round-tripped through
    # `mkOptionType`, each of which aborted in a raw builtin.
    flake.testsError.foreign-leaf-check =
      let
        read =
          T: defs:
          builtins.deepSeq
            (gm.evalModuleTree { } ([ { options.p = gm.mkOption { type = T; }; } ] ++ defs)).config.p
            null;
        bad = v: [
          {
            _file = "bad.nix";
            p = v;
          }
        ];
      in
      {
        test-foreign-type-refusal-names-option-type-file = {
          expr = read nixpkgsLib.types.str (bad 1);
          expectedError = {
            type = "ThrownError";
            msg = "option `p'.*not of type `string'.*`bad\\.nix'";
          };
        };
        test-hybrid-descriptor-checks-before-its-own-mergeDefs = {
          expr = read (gm.mkOptionType {
            name = "h";
            check = builtins.isList;
            mergeDefs = _loc: defs: builtins.concatLists (map (d: d.value) defs);
          }) (bad 1);
          expectedError = {
            type = "ThrownError";
            msg = "option `p'.*not of type `h'.*`bad\\.nix'";
          };
        };
        test-v2-headError-refusal-names-its-reason = {
          expr =
            read
              (
                nixpkgsLib.types.attrsOf nixpkgsLib.types.int
                // {
                  merge = {
                    __functor =
                      self: loc: defs:
                      (self.v2 { inherit loc defs; }).value;
                    v2 = _: {
                      headError.message = "boom";
                      value = { };
                      valueMeta = { };
                    };
                  };
                }
              )
              (bad {
                a = 1;
              });
          expectedError = {
            type = "ThrownError";
            msg = "option `p'.*not of type.*TypeError: boom";
          };
        };
        test-v2-answer-without-headError-aborts-as-nixpkgs-does = {
          expr =
            read
              (
                nixpkgsLib.types.attrsOf nixpkgsLib.types.int
                // {
                  merge = {
                    __functor =
                      self: loc: defs:
                      (self.v2 { inherit loc defs; }).value;
                    v2 = _: {
                      value = { };
                      valueMeta = { };
                    };
                  };
                }
              )
              (bad {
                a = 1;
              });
          expectedError = {
            type = "TypeError";
            msg = "called without required argument 'headError'";
          };
        };
        # an ad-hoc override over a submodule-bearing v2 type is enforced: what it
        # rejects is refused by the checked fold, naming the option and the file
        test-submodule-bearing-adhoc-check-override-refuses-what-it-rejects-by-name = {
          expr =
            read
              (
                nixpkgsLib.types.submodule { options.q = nixpkgsLib.mkOption { type = nixpkgsLib.types.int; }; }
                // {
                  check = v: builtins.isAttrs v && v.q != 1;
                }
              )
              (bad {
                q = 1;
              });
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `p' is not of type `submodule', in `bad[.]nix'$";
          };
        };
        test-v2-adhoc-check-override-refused-by-name = {
          expr = read (nixpkgsLib.types.attrsOf nixpkgsLib.types.int // { check = builtins.isAttrs; }) (bad {
            a = 1;
          });
          expectedError = {
            type = "ThrownError";
            msg = "option `p'.*ad-hoc";
          };
        };
        test-round-tripped-structural-type-refuses-by-name = {
          expr = read (gm.mkOptionType (t.listOf t.int)) (bad 1);
          expectedError = {
            type = "ThrownError";
            msg = "option `p'.*not of type `.*`bad\\.nix'";
          };
        };
      }
      # A foreign base carrying a `// { verify }` copy keeps its own `check` over each definition. At
      # both doors a value outside the base is refused with the base's own message, the no-copy
      # control's; the last two cells pin gen-merge's own wording, which is not nixpkgs'. Without the
      # check these bases' raw merges abort uncatchably (`{ } // 5`, `concatStrings`).
      // (
        let
          np = nixpkgsLib.types;
          copy = T: T // { verify = _: null; };
          refusedAt = loc: T: {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `${loc}' is not of type `${nixpkgsLib.escapeRegex T.description}', in `bad[.]nix'$";
          };
          bases = {
            attrs = np.attrs;
            submodule = np.submodule { options.a = nixpkgsLib.mkOption { type = np.int; }; };
            lines = np.lines;
            attrTag = np.attrTag { x = nixpkgsLib.mkOption { type = np.int; }; };
          };
          doors = {
            raw = T: T;
            mkOptionType = gm.mkOptionType;
          };
        in
        builtins.listToAttrs (
          builtins.concatMap (
            bn:
            [
              {
                name = "test-a-foreign-${bn}-control-refuses-by-name";
                value = {
                  expr = read bases.${bn} (bad 5);
                  expectedError = refusedAt "p" bases.${bn};
                };
              }
            ]
            ++ map (dn: {
              name = "test-a-verify-copy-of-a-foreign-${bn}-at-the-${dn}-door-refuses-as-its-base";
              value = {
                expr = read (doors.${dn} (copy bases.${bn})) (bad 5);
                expectedError = refusedAt "p" bases.${bn};
              };
            }) (builtins.attrNames doors)
          ) (builtins.attrNames bases)
        )
        // {
          # The copy's `verify` judges the merged value, so it widens no foreign base: nixpkgs refuses
          # this value, and so does the copy.
          test-a-verify-copy-of-a-foreign-int-widens-nothing = {
            expr = read (copy np.int) (bad "s");
            expectedError = refusedAt "p" np.int;
          };
          test-a-verify-copy-of-a-foreign-attrs-under-a-foreign-attrsOf-refuses-as-its-base = {
            expr = read (np.attrsOf (copy np.attrs)) (bad {
              k = 5;
            });
            expectedError = refusedAt "p.k" np.attrs;
          };
        }
        # A `verify` written for the values its record's check admits is never handed one the check
        # rejected: the string is refused with the base's message, declared once and beside its base,
        # where calling that `verify` would abort uncatchably (`cannot compare`). The last cell is its
        # domain's controls: a value the check admits and the `verify` rejects names the `verify`'s reason,
        # declared once and beside its base. Beside its base the copy is met, and the met record states its
        # owed `verify` where a fold asks membership, in the v2 protocol's `headError`, so
        # gen's engine names both through that protocol: the rejected definition, or the `verify`'s reason.
        // (
          let
            vInt = np.int // {
              verify = v: if v > 3 then "greater than 3" else null;
            };
            beside =
              T: defs:
              builtins.deepSeq
                (gm.evalModuleTree { } (
                  [
                    { options.p = gm.mkOption { type = T; }; }
                    { options.p = gm.mkOption { type = np.int; }; }
                  ]
                  ++ defs
                )).config.p
                null;
          in
          {
            test-a-verify-copy-is-not-read-on-a-value-its-check-rejects = {
              expr = read vInt (bad "x");
              expectedError = refusedAt "p" np.int;
            };
            test-a-verify-copy-beside-its-base-is-not-read-on-a-value-its-check-rejects = {
              expr = beside vInt (bad "x");
              expectedError = {
                type = "ThrownError";
                msg = "^gen-merge: a definition for option `p' is not of type `signed integer'[.] TypeError: Definition values:\n- In `bad[.]nix': \"x\"$";
              };
            };
            test-a-verify-copy-beside-its-base-names-its-reason-in-its-domain = {
              expr = beside vInt (bad 5);
              expectedError = {
                type = "ThrownError";
                msg = "^gen-merge: a definition for option `p' is not of type `signed integer'[.] TypeError: greater than 3$";
              };
            };
            test-a-verify-copy-names-its-reason-in-its-domain = {
              expr = read vInt (bad 5);
              expectedError = {
                type = "ThrownError";
                msg = "^gen-merge: a definition for option `p' is not of the expected type: greater than 3$";
              };
            };
          }
        )
      );

    # THE MODULE READER IS THE REFERENCE'S `unifyModuleSyntax`. A structured module (one carrying
    # `config` or `options`) with any other key outside the module keys is refused BY NAME, naming
    # the key and the file, on each door's first read of a module — every config read, every
    # declaration-only read, and every reader that treats a value as a module: top level,
    # `check = false`, `types.submodule`, `types.deferredModule` and `lint`. `disabledModules` is a
    # module key in both module forms, read by the collection (the `disabled-modules` group, and
    # `./tests/disabled-modules.nix`). The reference's third
    # arm, a module FUNCTION whose result is not an attribute set, is refused at the same reads
    # EXCEPT `lint`: lint never applies a function module (it is function-opaque by design), so no
    # function result reaches it.
    flake.testsError.module-reader = {
      # The third arm, at an `imports` element: `readerSelfFn` returns itself, so the result is a
      # function.
      test-function-result-not-a-module-refused-top-level = {
        expr =
          withControl
            (viaTop (_: {
              a = 5;
            })).a
            5
            (builtins.deepSeq (viaTop (_: readerSelfFn)) null);
        expectedError = {
          type = "ThrownError";
          msg = fnResultMsg "/real/M\\.nix" "lambda";
        };
      };
      # The declaration-only reads refuse it too, where they once answered silently (`[ "a" "foo" ]`).
      test-function-result-not-a-module-refused-on-the-options-read = {
        expr = withControl (readerOptionNames (_: {
          a = 5;
        })) [ "_module" "a" "foo" ] (readerOptionNames (_: readerSelfFn));
        expectedError = {
          type = "ThrownError";
          msg = fnResultMsg "<unknown-file>" "lambda";
        };
      };
      test-function-result-not-a-module-refused-by-declared-options = {
        expr = withControl (readerDeclaredNames (_: {
          a = 5;
        })) [ "_module" "a" "foo" ] (readerDeclaredNames (_: readerSelfFn));
        expectedError = {
          type = "ThrownError";
          msg = fnResultMsg "<unknown-file>" "lambda";
        };
      };
      # A path module is attributed to its own file. Control: a path module that is an attrset.
      test-function-result-not-a-module-names-its-file = {
        expr = withControl (readerPathA ./tests/_fixtures/def-reading-a5.nix) 5 (
          builtins.deepSeq (readerPathA ./tests/_fixtures/fn-returns-fn.nix) null
        );
        expectedError = {
          type = "ThrownError";
          msg = fnResultMsg "/[^']*/_fixtures/fn-returns-fn\\.nix" "lambda";
        };
      };
      test-surplus-key-refused-top-level = {
        expr = withControl (viaTop readerC0).a 2 (builtins.deepSeq (viaTop readerBad) null);
        expectedError = {
          type = "ThrownError";
          msg = surplusMsg "/real/M\\.nix";
        };
      };
      # Not gated by `check`: a lax eval does not report the key on `.undeclared`, it refuses.
      test-surplus-key-refused-with-check-false = {
        expr = withControl (viaTopLax readerC0) [ ] (viaTopLax (readerBad // { _file = "/real/X.nix"; }));
        expectedError = {
          type = "ThrownError";
          msg = surplusMsg "/real/X\\.nix";
        };
      };
      # A FUNCTION def, because a submodule reads an attrset def as config (`types.submodule`), so
      # the module reader applies to its function and path defs.
      test-surplus-key-refused-in-a-submodule-def = {
        expr = withControl (viaSubmodule (_: readerC0)).a 2 (
          builtins.deepSeq (viaSubmodule (_: readerBad)) null
        );
        expectedError = {
          type = "ThrownError";
          msg = surplusMsg "/real/S\\.nix";
        };
      };
      test-surplus-key-refused-in-a-deferred-module-def = {
        expr = withControl (viaDeferred readerC0).a 2 (builtins.deepSeq (viaDeferred readerBad) null);
        expectedError = {
          type = "ThrownError";
          msg = surplusMsg "/real/D\\.nix, via option d";
        };
      };
      # `lint` reads through the same reader: without it, lint called a module the engine refuses
      # "portable" (`[ ]`).
      test-surplus-key-refused-by-lint = {
        expr = withControl (viaLint readerC0) [ ] (viaLint {
          bogus = gm.mkAfter [ 1 ];
          config.a = 2;
        });
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: module `/real/L\\.nix' has an unsupported attribute `bogus'\\. .*";
        };
      };
      # S5, shorthand: `foo = 1` beside `disabledModules` was once read as structured and `foo`
      # dropped. It stays config, and the module's removal applies beside it: `R`'s `a` is gone.
      test-disabled-modules-on-a-shorthand-module-is-a-module-key = {
        expr = cfg {
          modules = [
            readerDecl
            {
              key = "R";
              config.a = 5;
            }
            {
              _file = "/real/DM.nix";
              foo = 1;
              disabledModules = [ { key = "R"; } ];
            }
          ];
        };
        expected = {
          a = 0;
          foo = 1;
        };
      };
      # S5b, structured: the key was once admitted and ignored on the cold path. Its config and its
      # removal both apply.
      test-disabled-modules-on-a-structured-module-is-a-module-key = {
        expr = cfg {
          modules = [
            readerDecl
            {
              key = "R";
              config.a = 5;
            }
            {
              _file = "/real/DS.nix";
              config.foo = 2;
              disabledModules = [ { key = "R"; } ];
            }
          ];
        };
        expected = {
          a = 0;
          foo = 2;
        };
      };
      # ORDER: `disabledModules` is a structured module's key, as in the reference, so a module
      # carrying it beside a surplus key gets the surplus refusal, naming that key.
      test-disabled-modules-beside-a-surplus-key-gets-the-surplus-refusal = {
        expr = withControl (viaTop readerC0).a 2 (
          builtins.deepSeq (viaTop {
            _file = "/real/DO.nix";
            config.a = 2;
            bogus = 1;
            disabledModules = [ ];
          }) null
        );
        expectedError = {
          type = "ThrownError";
          msg = surplusMsg "/real/DO\\.nix";
        };
      };
      # `lint` reads `disabledModules` as the module key it is, the empty list included: the module
      # is portable (`[ ]`), as its control is.
      test-disabled-modules-is-a-module-key-to-lint = {
        expr = {
          control = viaLint readerC0;
          stated = viaLint {
            config.a = 2;
            disabledModules = [ ];
          };
        };
        expected = {
          control = [ ];
          stated = [ ];
        };
      };

      # THE DECLARATION-ONLY READS. The refusals fire on each door's first read of a module, which is
      # the declaration stratum's, so a read that forces no config refuses as a config read does.
      # Before, the typo's declaration `c` vanished from these answers without a word (`[ "b" ]`),
      # where the reference refuses the module.
      test-declaration-only-read-of-a-typo-key-refused-by-name = {
        expr = withControl (builtins.attrNames (gm.declaredOptions { } [ readerRight ])) [
          "_module"
          "b"
          "c"
        ] (builtins.attrNames (gm.declaredOptions { } [ readerTypo ]));
        expectedError = {
          type = "ThrownError";
          msg = surplusKeyMsg "/real/T\\.nix" "option";
        };
      };
      test-declaration-only-options-read-of-a-typo-key-refused-by-name = {
        expr =
          builtins.attrNames
            (gm.evalModuleTree { } [
              readerDecl
              readerTypo
            ]).options;
        expectedError = {
          type = "ThrownError";
          msg = surplusKeyMsg "/real/T\\.nix" "option";
        };
      };
      test-substructure-declares-of-a-typo-key-refused-by-name = {
        expr = withControl (readerDeclares readerRight) [
          "_module"
          "b"
          "c"
        ] (readerDeclares readerTypo);
        expectedError = {
          type = "ThrownError";
          msg = surplusKeyMsg "/real/T\\.nix" "option";
        };
      };
      # The declaration read once answered `[ "x" ]` where the reference REMOVES `x`. It omits the
      # removed module's declarations, as the config read does and the reference does.
      test-declaration-only-read-omits-a-removed-module = {
        expr = {
          control = builtins.attrNames (gm.declaredOptions { } [ readerKeyed ]);
          removed = builtins.attrNames (
            gm.declaredOptions { } [
              readerKeyed
              {
                _file = "/real/DK.nix";
                disabledModules = [ { key = "B"; } ];
              }
            ]
          );
        };
        expected = {
          control = [
            "_module"
            "x"
          ];
          removed = [ "_module" ];
        };
      };
    };

    # MODULE REMOVAL'S REFUSALS (`disabledModules`, `lib/modules.nix` `removal`). The
    # three item refusals carry the reference's sentences after `gen-merge: `; a removed module, and
    # a module that loses its key to another, are loaded as the reference loads them, so their
    # surplus-key and class refusals fire though nothing reads them. The reference refuses every
    # shape here too (`./tests/disabled-modules.nix`,
    # `test-the-reference-refuses-the-error-plane-shapes`), except `readsconfig`, where it recurses
    # infinitely, and `notlist`, whose list type error is no `throw` to catch.
    #
    # RED, evaluated at gen-merge e3e1305: the item cells refuse with the presence refusal;
    # `dedup-surplus` and `dedup-class` serve `[ "k1" ]`. `removed-surplus` and `removed-class`
    # serve `[ ]` against a removal that skips the load checks.
    flake.testsError.disabled-modules =
      let
        fx = ./tests/_fixtures/disabled-modules;
        b = fx + "/b.nix";
        decl = {
          options.x = gm.mkOption {
            type = t.listOf t.str;
            default = [ ];
          };
        };
        x =
          args: ms:
          (gm.evalModuleTree (
            {
              specialArgs.modulesPath = fx;
            }
            // args
          ) ([ decl ] ++ ms)).config.x;
        itemMsg = "^gen-merge: Module `<unknown-file>` contains a disabledModules item that is ";
        classMsg =
          file:
          "^gen-merge: The module `${file}` \\(class: \"darwin\"\\) cannot be imported into a module evaluation that expects class \"nixos\"\\.$";
      in
      {
        test-a-removed-module-is-loaded-so-its-surplus-key-refuses = {
          expr = x { } [
            (fx + "/bad.nix")
            { disabledModules = [ (fx + "/bad.nix") ]; }
          ];
          expectedError = {
            type = "ThrownError";
            msg = surplusKeyMsg ".*/bad\\.nix" "foo";
          };
        };
        test-a-removed-module-is-loaded-so-its-class-refuses = {
          expr = x { class = "nixos"; } [
            (fx + "/cls.nix")
            { disabledModules = [ (fx + "/cls.nix") ]; }
          ];
          expectedError = {
            type = "ThrownError";
            msg = classMsg ".*/cls\\.nix";
          };
        };
        # a caller's `specialArgs._class` is the `_class` argument, never the class a removed or
        # losing module is held to: the reference's `checkModule` reads the evaluation's `class` alone.
        # RED, evaluated at gen-merge eb5a2b5: both serve `[ ]` / `[ "k1" ]`.
        test-a-removed-module-is-held-to-the-evaluations-class-not-the-callers = {
          expr =
            x
              {
                class = "nixos";
                specialArgs = {
                  modulesPath = fx;
                  _class = "darwin";
                };
              }
              [
                (fx + "/cls.nix")
                { disabledModules = [ (fx + "/cls.nix") ]; }
              ];
          expectedError = {
            type = "ThrownError";
            msg = classMsg ".*/cls\\.nix";
          };
        };
        test-a-module-losing-its-key-is-held-to-the-evaluations-class-not-the-callers = {
          expr =
            x
              {
                class = "nixos";
                specialArgs = {
                  modulesPath = fx;
                  _class = "darwin";
                };
              }
              [
                {
                  key = "K";
                  x = [ "k1" ];
                }
                {
                  key = "K";
                  _class = "darwin";
                  x = [ "k2" ];
                }
              ];
          expectedError = {
            type = "ThrownError";
            msg = classMsg "<unknown-file>";
          };
        };
        # a caller's `_class = null` turns no check off. RED, evaluated at gen-merge eb5a2b5: both
        # serve `[ ]` / `[ "k1" ]`.
        test-a-callers-null-class-checks-a-removed-module-still = {
          expr =
            x
              {
                class = "nixos";
                specialArgs = {
                  modulesPath = fx;
                  _class = null;
                };
              }
              [
                (fx + "/cls.nix")
                { disabledModules = [ (fx + "/cls.nix") ]; }
              ];
          expectedError = {
            type = "ThrownError";
            msg = classMsg ".*/cls\\.nix";
          };
        };
        test-a-callers-null-class-checks-a-module-losing-its-key-still = {
          expr =
            x
              {
                class = "nixos";
                specialArgs = {
                  modulesPath = fx;
                  _class = null;
                };
              }
              [
                {
                  key = "K";
                  x = [ "k1" ];
                }
                {
                  key = "K";
                  _class = "darwin";
                  x = [ "k2" ];
                }
              ];
          expectedError = {
            type = "ThrownError";
            msg = classMsg "<unknown-file>";
          };
        };
        # the control: the same module kept
        test-a-kept-module-of-another-class-refuses = {
          expr = x { class = "nixos"; } [ (fx + "/cls.nix") ];
          expectedError = {
            type = "ThrownError";
            msg = classMsg ".*/cls\\.nix";
          };
        };
        test-a-module-losing-its-key-is-loaded-so-its-surplus-key-refuses = {
          expr = x { } [
            {
              key = "K";
              x = [ "k1" ];
            }
            {
              key = "K";
              config = { };
              foo = 1;
            }
          ];
          expectedError = {
            type = "ThrownError";
            msg = surplusKeyMsg "<unknown-file>" "foo";
          };
        };
        test-a-module-losing-its-key-is-loaded-so-its-class-refuses = {
          expr = x { class = "nixos"; } [
            {
              key = "K";
              x = [ "k1" ];
            }
            {
              key = "K";
              _class = "darwin";
              x = [ "k2" ];
            }
          ];
          expectedError = {
            type = "ThrownError";
            msg = classMsg "<unknown-file>";
          };
        };
        # the control: the same module under its own key
        test-a-module-under-its-own-key-with-a-surplus-key-refuses = {
          expr = x { } [
            {
              key = "K";
              x = [ "k1" ];
            }
            {
              key = "K2";
              config = { };
              foo = 1;
            }
          ];
          expectedError = {
            type = "ThrownError";
            msg = surplusKeyMsg "<unknown-file>" "foo";
          };
        };
        test-an-item-of-an-unsupported-type-refuses = {
          expr = x { } [
            b
            { disabledModules = [ (v: v) ]; }
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: Each disabledModules item must be a path, string, or a attribute set with a key attribute, or a value supported by toString\\. However, one of the disabledModules items in `<unknown-file>` is none of that, but is of type lambda\\.$";
          };
        };
        test-a-convertible-item-whose-key-differs-refuses = {
          expr = x { } [
            b
            {
              disabledModules = [
                {
                  outPath = b;
                  key = "other";
                }
              ];
            }
          ];
          expectedError = {
            type = "ThrownError";
            msg =
              itemMsg
              + "an attribute set that can be converted to a string \\(.*/b\\.nix\\) but also has a `\\.key` attribute \\(other\\) with a different value\\. This makes it ambiguous which module should be disabled\\.$";
          };
        };
        test-an-unkeyed-set-item-refuses = {
          expr = x { } [
            b
            { disabledModules = [ { y = 1; } ]; }
          ];
          expectedError = {
            type = "ThrownError";
            msg = itemMsg + "an attribute set, presumably a module, that does not have a `key` attribute\\. .*";
          };
        };
        test-a-list-that-is-not-a-list-refuses = {
          expr = x { } [
            b
            { disabledModules = b; }
          ];
          expectedError = {
            type = "TypeError";
            msg = "expected a list but found a path";
          };
        };
        # The list is read where `imports` is expanded, so reading `config` refuses as an `imports`
        # that reads it does (the reference recurses infinitely).
        test-a-list-reading-config-refuses-by-name = {
          expr = x { } [
            b
            ({ config, ... }: { disabledModules = if config.x == [ ] then [ ] else [ b ]; })
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a module read `config' while its own declarations were being folded.*";
          };
        };
      };

    # EACH NESTING TYPE READS A DEFINITION AS ITS REFERENCE DOES (`defsAsModules`, nixpkgs'
    # `allModules` flag for flag), and a value that is not a module is refused by name. The values
    # these readings produce are `./tests/def-reading.nix`; these are the refusals. The tree type
    # reads every def as a module, so a mixed def meets the module reader; `types.submodule` reads an
    # attrset def as config, so a module key in one is an undeclared option.
    flake.testsError.def-reading =
      let
        tree = (gm.evalModuleTree { } [ { options.a = int0; } ]).type;
        sub = t.submodule { options.a = int0; };
        int0 = gm.mkOption {
          type = t.int;
          default = 0;
        };
        valueAt =
          type: def:
          (cfg {
            modules = [
              { options.t = gm.mkOption { inherit type; }; }
              {
                _file = "/real/F.nix";
                config.t = def;
              }
            ];
          }).t;
        notModuleMsg = "^gen-merge: a module must be a path, a function or an attribute set, and this one is string \\(an `imports' element, or a nesting type's definition read as a module\\)$";
        undeclaredMsg =
          key: rest:
          "^The option `t\\.${key}' does not exist\\. Definition values:\n- In `/real/F.nix'${nixpkgsLib.escapeRegex rest}$";
        # An option named `imports', so the def `{ imports = [ "x" ]; }` is a value at `submodule`
        # and a module whose import is not a module at the tree type.
        importsTree =
          (gm.evalModuleTree { } [ { options.imports = gm.mkOption { type = t.listOf t.str; }; } ]).type;
      in
      {
        # Uncatchable at the tree type before the landing: the def was read as config.
        test-tree-function-def-with-surplus-key-refused = {
          expr = builtins.deepSeq (valueAt tree (
            { ... }:
            {
              bogus = 1;
              config.a = 2;
            }
          )) null;
          expectedError = {
            type = "ThrownError";
            msg = surplusMsg "/real/F\\.nix";
          };
        };
        test-tree-mixed-def-refused-by-the-module-reader = {
          expr = builtins.deepSeq (valueAt tree {
            bogus = 1;
            config.a = 2;
          }) null;
          expectedError = {
            type = "ThrownError";
            msg = surplusMsg "/real/F\\.nix";
          };
        };
        # `lint` refuses a value that is not a module as the engine does, where it answered "no
        # findings" (`[ ]`) for a module set the engine refuses. The path-literal control is collected.
        test-lint-module-that-is-not-a-module-refused = {
          expr = withControl (builtins.length (gm.lint [ ./tests/_fixtures/lint-options-arg.nix ])) 1 (
            builtins.deepSeq (gm.lint [ "m.nix" ]) null
          );
          expectedError = {
            type = "ThrownError";
            msg = notModuleMsg;
          };
        };
        test-tree-import-that-is-not-a-module-refused = {
          expr = builtins.deepSeq (valueAt importsTree { imports = [ "x" ]; }) null;
          expectedError = {
            type = "ThrownError";
            msg = notModuleMsg;
          };
        };
        test-submodule-config-key-is-an-undeclared-option = {
          expr = builtins.deepSeq (valueAt sub { config.a = 2; }) null;
          expectedError = {
            type = "ThrownError";
            msg = undeclaredMsg "config" ":\n    {\n      a = 2;\n    }\n\nDid you mean `t.a'?";
          };
        };
        test-submodule-imports-key-is-an-undeclared-option = {
          expr = builtins.deepSeq (valueAt sub { imports = [ { a = 4; } ]; }) null;
          expectedError = {
            type = "ThrownError";
            msg = undeclaredMsg "imports" ":\n    [\n      {\n        a = 4;\n      }\n    ]\n\nDid you mean `t.a'?";
          };
        };
        test-submodule-functor-key-is-an-undeclared-option = {
          expr = builtins.deepSeq (valueAt sub { __functor = _: { ... }: { a = 6; }; }) null;
          expectedError = {
            type = "ThrownError";
            msg = undeclaredMsg "__functor" ": <function>\n\nDid you mean `t.a'?";
          };
        };
        # The top level: nixpkgs aborts on `import "x"`; this refuses by name.
        test-top-level-import-that-is-not-a-module-refused = {
          expr = builtins.deepSeq (cfg {
            modules = [
              { options.imports = gm.mkOption { type = t.listOf t.str; }; }
              { imports = [ "x" ]; }
            ];
          }) null;
          expectedError = {
            type = "ThrownError";
            msg = notModuleMsg;
          };
        };
      };
    flake.testsError.empty-definitions =
      let
        t = genMerge.types;
        sub = t.submodule {
          options.a = genMerge.mkOption { type = t.int; };
        };
      in
      {
        test-submodule-empty-value-refuses-an-undefined-sub-option = {
          expr =
            (genMerge.evalModuleTree { } [
              { options.o = genMerge.mkOption { type = sub; }; }
              { config.o = genMerge.mkIf false { a = 1; }; }
            ]).config.o.a;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `a' is used but not defined$";
          };
        };
      };
    # A freeform key's priority meets its own key's error and nothing else: a throwing
    # condition or value throws from `priority` and `priorityState`, never reading as absence, while its
    # `defs` and a sibling's priority still answer (the value cells are ./tests/freeform-priority.nix). The
    # sibling refusal is the demand control's: the value the priority read never forced throws when read.
    flake.testsError.freeformPriority =
      let
        ff =
          mods:
          gm.evalModuleTree { } (
            [ { freeformType = t.attrsOf t.anything; } ] ++ map (m: { _file = "e.nix"; } // m) mods
          );
        cond = ff [ { x = gm.mkIf (throw "COND") 1; } ];
        val = ff [ { x = throw "VAL"; } ];
        sibling = ff [
          {
            a = gm.mkForce 1;
            b = throw "SIBLING-FORCED";
          }
        ];
      in
      {
        test-a-throwing-condition-throws-from-the-priority = {
          expr = cond.provenance.x.priority;
          expectedError = {
            type = "ThrownError";
            msg = "^COND$";
          };
        };
        test-a-throwing-condition-throws-from-the-state = {
          expr = cond.provenance.x.priorityState;
          expectedError = {
            type = "ThrownError";
            msg = "^COND$";
          };
        };
        test-a-throwing-value-throws-from-the-priority = {
          expr = val.provenance.x.priority;
          expectedError = {
            type = "ThrownError";
            msg = "^VAL$";
          };
        };
        test-the-unforced-sibling-throws-when-read = {
          expr = sibling.config.b;
          expectedError = {
            type = "ThrownError";
            msg = "^SIBLING-FORCED$";
          };
        };
      };
    # An `mkIf` whose condition is not a Boolean is refused with nixpkgs' `dischargeProperties` text, on the value
    # path and on its path-carrying twin; the tryEval and value cells are ./tests/mkif-condition.nix.
    flake.testsError.mkifCondition =
      let
        priority = import ../lib/priority.nix { inherit prelude; };
      in
      {
        test-a-non-boolean-condition-is-refused-by-name = {
          expr =
            (gm.evalModuleTree { } [
              {
                options.x = gm.mkOption {
                  type = t.int;
                  default = 0;
                };
              }
              { config.x = gm.mkIf "yes" 1; }
            ]).config.x;
          expectedError = {
            type = "ThrownError";
            msg = "^‘mkIf’ called with a non-Boolean condition$";
          };
        };
        test-module-args-a-read-argument-is-refused-by-name = {
          expr =
            (gm.evalModuleTree { } [
              {
                options.x = gm.mkOption {
                  type = t.int;
                  default = 0;
                };
              }
              { _module.args = gm.mkIf "yes" (gm.mkForce { foo = 1; }); }
              ({ foo, ... }: { config.x = foo; })
            ]).config.x;
          expectedError = {
            type = "ThrownError";
            msg = "^‘mkIf’ called with a non-Boolean condition$";
          };
        };
        test-module-args-the-priority-fold-refuses-by-name = {
          expr =
            (gm.evalModuleTree { } [
              {
                options.x = gm.mkOption {
                  type = t.int;
                  default = 0;
                };
              }
              { _module.args = gm.mkForce { bar = 2; }; }
              { _module.args = gm.mkIf "yes" (gm.mkForce { foo = 1; }); }
              ({ foo, ... }: { config.x = foo; })
            ]).config.x;
          expectedError = {
            type = "ThrownError";
            msg = "^‘mkIf’ called with a non-Boolean condition$";
          };
        };
        test-the-path-twin-refuses-by-name = {
          expr = force (priority.dischargePropertiesAt (gm.mkIf "yes" 1));
          expectedError = {
            type = "ThrownError";
            msg = "^‘mkIf’ called with a non-Boolean condition$";
          };
        };
      };
    # `bandedLeaves`' refusals, and the values its records never force. The
    # value cells are ./tests/bands.nix.
    flake.testsError.bands =
      let
        decl = {
          options.x = gm.mkOption { type = t.str; };
        };
        undefined = gm.evalModuleTree { } [ decl ];
        # `x` IS defined by the third module; the second module's own error is raised while `x`'s
        # definitions are collected.
        userError = gm.evalModuleTree { } [
          decl
          { config = throw "USER-ERROR"; }
          { x = "v"; }
        ];
        planted = gm.evalModuleTree { } [
          {
            options.x = gm.mkOption {
              type = t.str;
              default = throw "PLANTED";
            };
          }
        ];
      in
      {
        # The provenance record became total; the value did not.
        test-an-undefined-leaf-value-still-refuses = {
          expr = undefined.config.x;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `x' is used but not defined$";
          };
        };
        test-a-user-error-reads-as-itself-in-the-value = {
          expr = userError.config.x;
          expectedError = {
            type = "ThrownError";
            msg = "^USER-ERROR$";
          };
        };
        # ...and in the band: the defined leaf is never recorded as "unset: no definition".
        test-a-user-error-propagates-from-the-band-never-reads-as-unset = {
          expr = (gm.bandedLeaves "u" userError).x.reason;
          expectedError = {
            type = "ThrownError";
            msg = "^USER-ERROR$";
          };
        };
        # The error above fires where the provenance KEY SET is computed, before any leaf is
        # classified. This one is local to `x`'s own definition: the key set reads, and only the
        # classification of `x` meets it, which is where a `tryEval` would have read "no definition".
        test-a-user-error-in-the-leafs-own-definition-propagates-from-its-band = {
          expr =
            (gm.bandedLeaves "u" (
              gm.evalModuleTree { } [
                decl
                { x = gm.mkIf (throw "USER-ERROR") "v"; }
              ]
            )).x.reason;
          expectedError = {
            type = "ThrownError";
            msg = "^USER-ERROR$";
          };
        };
        # The control for `test-a-conflicting-leaf-bands-without-forcing-its-value`: the same leaf's
        # value refuses, so a band read that forced it would refuse too.
        test-a-conflicting-leaf-value-refuses-where-its-band-reads = {
          expr =
            (gm.evalModuleTree { } [
              decl
              { x = "a"; }
              { x = "b"; }
            ]).config.x;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `x' has conflicting definitions:";
          };
        };
        # The control for `test-every-unset-reason`: the planted default the band never forces.
        test-the-planted-default-fires-when-the-value-is-read = {
          expr = planted.config.x;
          expectedError = {
            type = "ThrownError";
            msg = "^PLANTED$";
          };
        };
        test-a-freeform-priority-is-no-band = {
          expr = gm.priorityBand null;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge[.]priorityBand: the priority is a null, not an override number$";
          };
        };
        test-a-scope-that-is-not-a-string-is-refused = {
          expr = builtins.attrNames (gm.bandedLeaves null undefined);
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge[.]bandedLeaves: `scope' is a null, not the contributor's scope id$";
          };
        };
        test-a-result-that-is-not-an-evaluation-is-refused = {
          expr = builtins.attrNames (gm.bandedLeaves "u" undefined.config);
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge[.]bandedLeaves: `result' is not an `evalModuleTree' result [(]it needs `options', `provenance' and `config'[)]$";
          };
        };
      };
    # A tree merged as a container element carries no undeclared report, so it refuses a
    # key its own level does not declare, by name, with the element's location and the def's file.
    flake.testsError.container-element =
      let
        el =
          (gm.evalModuleTree { check = false; } [
            {
              options.known = gm.mkOption {
                type = t.str;
                default = "k";
              };
            }
          ]).type;
        cx =
          ty: def:
          (gm.evalModuleTree { check = false; } [
            { options.x = gm.mkOption { type = ty; }; }
            {
              _file = "/real/F.nix";
              config.x = def;
            }
          ]).config.x;
        bad = {
          known = "v";
          bogus = 1;
        };
        msg =
          path: at:
          "^gen-merge: option `${path}' is not declared by the nested tree that owns it \\(defined in /real/F\\.nix\\); the tree at `${at}' is merged where no undeclared report is carried$";
      in
      {
        test-attrsof-element-refuses-deep = {
          expr = builtins.deepSeq (cx (t.attrsOf el) { a = bad; }) null;
          expectedError = {
            type = "ThrownError";
            msg = msg "x\\.a\\.bogus" "x\\.a";
          };
        };
        test-attrsof-element-refuses-at-element-whnf = {
          expr = builtins.seq (cx (t.attrsOf el) { a = bad; }).a null;
          expectedError = {
            type = "ThrownError";
            msg = msg "x\\.a\\.bogus" "x\\.a";
          };
        };
        # The element's segment is nixpkgs `listOf`'s, quoted as nixpkgs' `showOption` quotes it.
        test-listof-element-refuses = {
          expr = builtins.deepSeq (cx (t.listOf el) [ bad ]) null;
          expectedError = {
            type = "ThrownError";
            msg = msg ''x\."\[definition 1-entry 1\]"\.bogus'' ''x\."\[definition 1-entry 1\]"'';
          };
        };
        # The empty-value site rule, the non-reporting half: an element whose every def is discharged takes the
        # tree's `whenEmpty`, the strict fold over no definitions, and the tree's own undeclared
        # `zz` is refused rather than dropped (nixpkgs at `check = false` drops it: the P1 boundary).
        test-an-empty-element-tree-refuses-its-own-finding = {
          expr =
            let
              zzTree =
                (gm.evalModuleTree { check = false; } [
                  {
                    options.b = gm.mkOption {
                      type = t.int;
                      default = 7;
                    };
                  }
                  { config.zz = 1; }
                ]).type;
            in
            builtins.deepSeq (cx (t.lazyAttrsOf zzTree) { a = gm.mkIf false { b = 9; }; }).a.b null;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `zz' is not declared by the nested tree that owns it \\(defined in <unknown-file>\\); the tree is merged where no undeclared report is carried$";
          };
        };
        test-nullor-element-refuses = {
          expr = builtins.deepSeq (cx (t.nullOr el) bad) null;
          expectedError = {
            type = "ThrownError";
            msg = msg "x\\.bogus" "x";
          };
        };
      };

    # At the bare site a finding is refused at its OWNER's level, in the owner's regime:
    # a strict nested tree refuses its own key as an option that does not exist.
    flake.testsError.bare-site =
      let
        t2 =
          (gm.evalModuleTree { check = true; } [
            {
              options.k = gm.mkOption {
                type = t.str;
                default = "d";
              };
            }
          ]).type;
        t1 = (gm.evalModuleTree { check = true; } [ { options.sub = gm.mkOption { type = t2; }; } ]).type;
      in
      {
        test-a-strict-nested-tree-refuses-its-own-finding-in-its-own-words = {
          expr = realize {
            check = false;
            modules = [
              { options.x = gm.mkOption { type = t1; }; }
              {
                _file = "/real/F.nix";
                config.x.sub = {
                  k = "s";
                  bogus = 1;
                };
              }
            ];
          };
          expectedError = {
            type = "ThrownError";
            msg = "^The option `x\\.sub\\.bogus' does not exist\\. Definition values:\n- In `/real/F.nix': 1\n\nDid you mean `x.sub.k'\\?$";
          };
        };
      };

    # AN OPERAND WHOSE NAME IS NOT A STRING, at each refusal site in lib/ that names a merge operand —
    # the six relations in lib/types.nix, the two parametric-leaf refusals in lib/default.nix,
    # `foreignRel` in lib/interface.nix and the two declaration-plane reasons in lib/modules.nix — all
    # of which now name it through `interface.nameOf`. Before that reader existed, every one of these
    # aborted with a coercion error — class `TypeError`, which `tryEval` does not contain — so the
    # declaration plane's own refusal never got to speak. `type = "ThrownError"` is therefore the
    # discriminating half of each cell: against the old tree nix-unit reds it and names the class it
    # actually met, and the message pins which site answered.
    flake.testsError.partner-name-not-a-string =
      let
        badlyNamed = {
          name = 7;
        };
        # A caller's foreign-protocol type that STATES its relation, so the boundary retains it as
        # `foreignRel` rather than supplying the nullary one.
        foreignStating = gm.mkOptionType {
          name = "foreign";
          check = _: true;
          merge = _loc: defs: (builtins.head defs).value;
          functor = {
            name = "foreign";
            type = _: foreignStating;
            payload = null;
            wrapped = null;
            binOp = _: _: null;
          };
        };
        # Raw records with no relation of their own, so the declaration plane's reasons speak: one
        # nested past the boundary's type-walk fuel, one that bottoms out at once.
        nested =
          n:
          if n == 0 then
            { name = "leaf"; }
          else
            {
              name = "deep";
              nestedTypes.elemType = nested (n - 1);
            };
        declaredTwice =
          a: b:
          realize {
            modules = [
              { options.x = gm.mkOption { type = a; }; }
              { options.x = gm.mkOption { type = b; }; }
            ];
          };
        refuses = pair: {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(${pair}\\); declared in <unknown-file>, <unknown-file>$";
        };
      in
      {
        test-nullary-relation-names-the-partner-name-type = {
          expr = declaredTwice t.bool badlyNamed;
          expectedError = refuses "`bool' and `<a name of type int>'";
        };
        test-element-relation-names-the-partner-name-type = {
          expr = declaredTwice (t.attrsOf t.int) badlyNamed;
          expectedError = refuses "`attrsOf' and `<a name of type int>'";
        };
        test-element-relation-names-the-partner-element-name-type = {
          expr = declaredTwice (t.attrsOf t.int) (t.attrsOf badlyNamed);
          expectedError = refuses "`attrsOf' over `int' and `attrsOf' over `<a name of type int>', whose element types do not merge: `int' and `<a name of type int>'";
        };
        test-submodule-relation-names-the-partner-name-type = {
          expr = declaredTwice (t.submodule { }) badlyNamed;
          expectedError = refuses "`submodule' and `<a name of type int>'";
        };
        test-attrs-relation-names-the-partner-name-type = {
          expr = declaredTwice t.attrs badlyNamed;
          expectedError = refuses "`attrs' and `<a name of type int>'";
        };
        test-either-relation-names-the-partner-name-type = {
          expr = declaredTwice (t.either t.int t.str) badlyNamed;
          expectedError = refuses "`either' and `<a name of type int>'";
        };
        # an `enum' over a path, which the encoder refuses: a parametric leaf with no mint (a
        # `refined' over a caller lambda now mints, with the lambda a sealed component)
        test-unminted-parametric-leaf-names-the-partner-name-type = {
          expr = declaredTwice (t.enum "e" [ /x ]) badlyNamed;
          expectedError = refuses "`e' and `<a name of type int>', whose parameters live behind their own predicate and cannot be compared";
        };
        test-minted-parametric-leaf-names-the-partner-name-type = {
          expr = declaredTwice (t.union [ t.str ]) badlyNamed;
          expectedError = refuses "`union<string>' and `<a name of type int>', which mint to different constructions and carry no readable component values to reconcile";
        };
        test-stated-foreign-relation-names-the-partner-name-type = {
          expr = declaredTwice foreignStating badlyNamed;
          expectedError = refuses "`foreign' and `<a name of type int>', which the first type's own `functor' does not reconcile";
        };
        test-undecidable-pair-names-the-operand-name-type = {
          expr = declaredTwice (nested 40) badlyNamed;
          expectedError = refuses "`<a name of type int>' and `deep', whose structure does not bottom out within the boundary's type-walk fuel \\(32\\)";
        };
        test-reasonless-pair-names-the-operand-name-type = {
          expr = declaredTwice { name = "plain"; } badlyNamed;
          expectedError = refuses "`plain' and `<a name of type int>'";
        };
      };

    # A TYPE'S OWN NAME (or a member's) that is not a string, at each refusal site in lib/ that
    # names the type it is about rather than its merge partner. Each of these interpolated the name
    # directly and aborted with a coercion error — class `TypeError`, which `tryEval` does not
    # contain. They now read it through `interface.nameOf`, so `type = "ThrownError"` is the
    # discriminating half of every cell and the message pins which site answered. The last two
    # cells pin the one wording change the reader brings: an UNNAMED record is `<unnamed>' at every
    # site, where these sites used to say `raw' or `?'.
    flake.testsError.own-name-not-a-string =
      let
        bad = 7;
        declaredTwice =
          a: b:
          realize {
            modules = [
              { options.x = gm.mkOption { type = a; }; }
              { options.x = gm.mkOption { type = b; }; }
            ];
          };
        definedTwice =
          a: b:
          realize {
            modules = [
              { options.x = gm.mkOption { type = a; }; }
              { options.x = gm.mkOption { type = b; }; }
              { x = "v"; }
            ];
          };
        refuses = pair: {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(${pair}\\); declared in <unknown-file>, <unknown-file>$";
        };
        thrown = msg: {
          type = "ThrownError";
          inherit msg;
        };
        leafProtocol = {
          getSubOptions = _: { };
          getSubModules = null;
          substSubModules = _: null;
          recarry = x: x;
        };
        noRelation = {
          name = "f";
          type = null;
          payload = null;
          binOp = _: _: null;
        };
        # Two raw records with no gen relation, whose own `typeMerge' joins to a record named `j' that
        # states no `merge', which each operand states: not a type the step can apply, so it is named.
        renamingJoin = name: {
          inherit name;
          check = _: true;
          merge = _: defs: (builtins.head defs).value;
          typeMerge = _: {
            name = "j";
            check = _: true;
          };
          functor = noRelation;
        };
      in
      {
        test-nullary-relation-names-its-own-name-type = {
          expr = declaredTwice (t.mkType { name = bad; }) t.str;
          expectedError = refuses "`<a name of type int>' and `string'";
        };
        test-either-names-its-member-name-type = {
          expr = realize {
            modules = [
              {
                options.x = gm.mkOption {
                  type = t.either (t.mkType {
                    name = bad;
                    admits = _: false;
                  }) t.int;
                };
              }
              { config.x = "no"; }
            ];
          };
          expectedError = thrown "^gen-merge: option `x' has definitions no single `either' member accepts \\(`<a name of type int>' rejects <unknown-file>; `int' rejects <unknown-file>\\)$";
        };
        test-stated-foreign-relation-names-its-own-name-type = {
          expr = declaredTwice (gm.mkOptionType {
            name = bad;
            check = _: true;
            functor = noRelation;
          }) t.str;
          expectedError = refuses "`<a name of type int>' and `string', which the first type's own `functor' \\(named `f'\\) does not reconcile with the second's \\(named `str'\\)";
        };
        test-bare-type-declaration-names-its-name-type = {
          expr = realize {
            modules = [
              {
                options.x = {
                  _type = "option-type";
                  name = bad;
                };
              }
            ];
          };
          expectedError = thrown "^gen-merge: option `x' is declared as a bare type \\(`<a name of type int>'\\), not a declaration; ";
        };
        test-structural-type-missing-its-sub-protocol-names-its-name-type = {
          expr =
            (t.mkType {
              name = bad;
              carries.element = t.str;
            }).typeMergeRel;
          expectedError = thrown "^gen-merge: the structural type `<a name of type int>' carries a parameter but does not supply ";
        };
        test-checked-fold-names-its-name-type = {
          expr = realize {
            modules = [
              {
                options.x = gm.mkOption {
                  type = gm.mkOptionType {
                    name = bad;
                    check = _: false;
                  };
                };
              }
              { config.x = 1; }
            ];
          };
          expectedError = thrown "^gen-merge: a definition for option `x' is not of type `<a name of type int>', in `<unknown-file>'$";
        };
        test-two-carried-roles-names-its-name-type = {
          expr =
            (gm.mkOptionType (
              leafProtocol
              // {
                name = bad;
                check = _: true;
                carries = {
                  a = t.str;
                  b = t.str;
                };
              }
            )).functor;
          expectedError = thrown "^gen-merge: the type `<a name of type int>' declares 2 carried roles ";
        };
        test-unspelled-carried-role-names-its-name-type = {
          expr =
            (gm.mkOptionType (
              leafProtocol
              // {
                name = bad;
                check = _: true;
                carries.zz = t.str;
              }
            )).functor;
          expectedError = thrown "^gen-merge: the type `<a name of type int>' carries the role `zz', ";
        };
        # Imported through `mkOptionType` the pair merges on `foreignRel`, which names a join it cannot
        # apply, and that refusal renders the operands' names. The option is DEFINED, so the cell reads
        # the refusal where the value is merged, not an unused declaration.
        test-renaming-foreign-join-names-the-operand-name-type = {
          expr = definedTwice (gm.mkOptionType (renamingJoin "b")) (gm.mkOptionType (renamingJoin bad));
          expectedError = refuses "`b' and `<a name of type int>', which the first type's own `functor' joins to a value that is not a type the step can apply: it lacks the `check' or the `merge' an operand states";
        };
        test-carrier-refusal-names-its-name-type = {
          expr = gm.mkOptionType {
            name = bad;
            nestedTypes.elemType = t.str;
          };
          expectedError = thrown "^gen-merge: the structural type `<a name of type int>' carries an element type but does not supply ";
        };
        test-unreadable-functor-names-its-name-type = {
          expr = gm.mkOptionType {
            name = bad;
            functor = {
              name = "f";
              binOp = null;
              payload.x = 1;
            };
          };
          expectedError = thrown "^gen-merge: the option type `<a name of type int>' states a parameter in its `functor' but leaves ";
        };
        test-unanswerable-relation-names-its-name-type = {
          expr = gm.mkOptionType {
            name = bad;
            functor = {
              binOp = a: _: a;
              payload = null;
            };
          };
          expectedError = thrown "^gen-merge: the option type `<a name of type int>' states a merge relation in `functor\\.binOp' ";
        };
        # The join's own name is no longer rendered: a stated relation's join that is not a type is
        # named as that, so a non-string name on it cannot reach the text. DEFINED, as above.
        test-stated-relation-join-that-is-not-a-type-is-named = {
          expr = definedTwice (gm.mkOptionType {
            name = "fr";
            check = _: true;
            functor = noRelation;
            typeMerge = _: { name = bad; };
          }) t.str;
          expectedError = refuses "`fr' and `string', which the first type's own `functor' joins to a value that is not a type the step can apply: it lacks the `check' or the `merge' an operand states";
        };
        # The raw path names the same join (`importedMergeReason`), in both orders: declared raw, the
        # first operand's own `typeMerge' decides.
        test-raw-join-that-is-not-a-type-is-named = {
          expr = definedTwice (renamingJoin "b") (renamingJoin "c");
          expectedError = refuses "`c' and `b', which their own relation joins to a value that is not a type the step can apply: it lacks the `check' or the `merge' an operand states";
        };
        test-raw-join-that-is-not-a-type-is-named-reversed = {
          expr = definedTwice (renamingJoin "c") (renamingJoin "b");
          expectedError = refuses "`b' and `c', which their own relation joins to a value that is not a type the step can apply: it lacks the `check' or the `merge' an operand states";
        };
        test-rebuilt-type-without-a-relation-names-its-name-type = {
          expr =
            (gm.mkOptionType (
              leafProtocol
              // {
                name = "box";
                check = _: true;
                nestedTypes.elemType = t.str;
                recarry = _: { name = bad; };
              }
            )).functor.type
              { elemType = t.int; };
          expectedError = thrown "^gen-merge: the type `<a name of type int>' cannot be exported: it declares no type-merge relation";
        };
        test-an-unnamed-type-is-named-unnamed = {
          expr = declaredTwice (t.mkType { }) t.str;
          expectedError = refuses "`<unnamed>' and `string'";
        };
        test-an-unnamed-bare-type-declaration-is-named-unnamed = {
          expr = realize { modules = [ { options.x._type = "option-type"; } ]; };
          expectedError = thrown "^gen-merge: option `x' is declared as a bare type \\(`<unnamed>'\\), not a declaration; ";
        };
      };

    # THE REFUSAL NAMES THE NAME THAT GOVERNED. The foreign protocol keys a redeclaration on the
    # FUNCTOR name; a derivation keeps its base's TYPE name and distinguishes only the functor. So
    # the pair `int' and `int' refuses, and a message naming only type names reads as a
    # self-contradiction. Both sites that spell the pair now name the two functor names where they
    # differ: `foreignRel' (a stated relation) and the declaration plane's null-reason fallback (two
    # raw foreign records). The control keeps a functor-name clause out where the names agree.
    flake.testsError.refusal-names-the-functor-names =
      let
        declaredTwice =
          a: b:
          realize {
            modules = [
              { options.x = gm.mkOption { type = a; }; }
              { options.x = gm.mkOption { type = b; }; }
            ];
          };
        refuses = pair: {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(${pair}\\); declared in <unknown-file>, <unknown-file>$";
        };
        derivedInt =
          fname:
          gm.mkOptionType {
            name = "int";
            check = builtins.isInt;
            functor = {
              name = fname;
              type = null;
              payload = null;
              binOp = _: _: null;
            };
          };
        rawOf = fname: {
          name = "int";
          check = builtins.isInt;
          merge = _: defs: (builtins.head defs).value;
          functor = {
            name = fname;
            type = null;
            payload = null;
            binOp = _: _: null;
          };
          typeMerge = f: if f.name == fname then rawOf fname else null;
        };
      in
      {
        test-a-stated-relation-refusal-names-both-functor-names = {
          expr = declaredTwice (derivedInt "refined") t.int;
          expectedError = refuses "`int' and `int', which the first type's own `functor' \\(named `refined'\\) does not reconcile with the second's \\(named `int'\\)";
        };
        test-a-reasonless-refusal-names-both-functor-names = {
          expr = declaredTwice (rawOf "refined") (rawOf "int");
          expectedError = refuses "`int' and `int', whose functors are named `refined' and `int'";
        };
        test-control-agreeing-functor-names-are-not-named = {
          expr = declaredTwice (derivedInt "refined") (derivedInt "refined");
          expectedError = refuses "`int' and `int', which the first type's own `functor' does not reconcile";
        };
      };

    # THE NAMESPACE ASSEMBLY'S REFUSALS OVER A SUPPLIED VOCABULARY. Each names
    # what is wrong in the caller's terms; `tryEval` would discard which.
    flake.testsError.linkset-vocabulary = {
      # Owned staleness: an allowlist entry naming nothing the RIGHT side exports refuses, and the
      # message says it is judged against the side the allowlist decides for.
      test-stale-entry-names-the-side-it-is-judged-against = {
        expr =
          (genLinkset.mergeExports {
            left = {
              library = "l";
              exports = { };
            };
            right = {
              library = "gen-merge";
              exports.x = 1;
            };
            allow.nosuch.ground = "names a name the right side does not export";
          }).exports;
        expectedError = {
          type = "ThrownError";
          msg = "^linkset: allowlist entry 'nosuch' names no export of 'gen-merge', the side the allowlist decides in favour of\\.";
        };
      };
      # A non-attrset vocabulary refuses by name, catchably — it used to abort `mapAttrs`.
      test-null-vocabulary-refuses-by-name = {
        expr = builtins.attrNames (genMergeWith null).types;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: declares a `types' that is a null rather than a leaf vocabulary record \\(an attribute set\\)$";
        };
      };
      test-list-vocabulary-refuses-by-name = {
        expr = builtins.attrNames (genMergeWith [ ]).types;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: declares a `types' that is a list rather than a leaf vocabulary record \\(an attribute set\\)$";
        };
      };
      # The honest wiring mistake: the gen-types FLAKE passed where its `lib` belongs. Admitted, its
      # `narHash`/`inputs`/… published as types and `types.str` aborted uncatchably.
      test-flake-passed-as-vocabulary-refuses-by-name = {
        expr = (genMergeWith genTypesFlake).types.str;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: declares a `types' that is a tagged `flake' value rather than a leaf vocabulary record — a flake's outputs; its vocabulary is the flake's `lib'$";
        };
      };
      # Any other tagged value — here one type passed where a namespace of them belongs.
      test-single-type-passed-as-vocabulary-refuses-by-name = {
        expr = builtins.attrNames (genMergeWith nixpkgsLib.types.str).types;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: declares a `types' that is a tagged `option-type' value rather than a leaf vocabulary record$";
        };
      };
      # The undeclared refusal names the supplied vocabulary neutrally — this library cannot know
      # whose it is — and names the one name demanded, not the namespace's whole undecided set.
      test-undeclared-collision-names-the-supplied-vocabulary = {
        expr =
          (genMergeWith (
            nixpkgsLib.types // { inherit (genTypes) rewritesCheck witnessRecord witnessedCheck; }
          )).types.submodule;
        expectedError = {
          type = "ThrownError";
          msg = "^linkset: undeclared export collision between 'the supplied `types` vocabulary' and 'gen-merge' at name 'submodule'\\.";
        };
      };
      # The per-name refusal is a named, catchable refusal at the name, over a vocabulary that
      # shares only that name undeclared; `tests/linkset.nix` pins that the rest publishes.
      test-undeclared-collision-refuses-at-its-name = {
        expr =
          (genMergeWith {
            inherit (nixpkgsLib.types) str nullOr;
            inherit (genTypes) rewritesCheck witnessRecord witnessedCheck;
          }).types.nullOr;
        expectedError = {
          type = "ThrownError";
          msg = "^linkset: undeclared export collision between 'the supplied `types` vocabulary' and 'gen-merge' at name 'nullOr'\\.";
        };
      };
      # A declared shadow over a LIVE left value refuses by name, whatever the allowlist says:
      # the left serves `checkedAttrs` at `attrs`, and a planted entry declares it.
      test-a-shadow-over-a-live-value-refuses-by-name = {
        expr =
          (genLinkset.link {
            left = {
              library = "the supplied `types` vocabulary";
              exports.attrs = genTypes.checkedAttrs;
            };
            right = {
              library = "gen-merge";
              exports.attrs = genMerge.types.attrs;
            };
            allow.attrs.ground = "a planted entry: the right side wins here";
          }).attrs;
        expectedError = {
          type = "ThrownError";
          msg = "^linkset: 'gen-merge' shadows a live value of 'the supplied `types` vocabulary' at name 'attrs'\\.";
        };
      };
      # With the shipped (empty) allowlist the same vocabulary's `attrs` is an undeclared collision.
      test-a-vocabulary-name-shared-with-a-strategy-is-undeclared = {
        expr = (genMergeWith (genTypes // { attrs = genTypes.checkedAttrs; })).types.attrs;
        expectedError = {
          type = "ThrownError";
          msg = "^linkset: undeclared export collision between 'the supplied `types` vocabulary' and 'gen-merge' at name 'attrs'\\.";
        };
      };
    };

    # THE `types` FORMAL IS THE gen-types LIBRARY, AND THE DOOR SAYS SO. The core
    # builds every export through gen-types' check-witness protocol, so a `types` without it, or with
    # one the per-fold sites' inline test disagrees with, is refused at construction: each cell
    # demands `evalModuleTree`, which never touches the namespace, so the refusal is the core's. The
    # live control is every other cell in this repository, built over the shipped gen-types.
    flake.testsError.check-witness-protocol =
      let
        withoutProtocol =
          n:
          "^gen-merge: declares a `types' with no ${n} — the `types' formal is the gen-types library, whose check-witness protocol every type this library exports is built and read through \\(a gen-types older than that protocol lacks them\\)$";
        disagrees =
          what:
          "^gen-merge: declares a `types' whose check-witness protocol disagrees with the test this library restates inline at its per-fold sites: ${what}\\. The two spellings must say the same thing, so a gen-types whose witness changed needs a gen-merge restating the changed test$";
        record = fn: {
          __functor = self: self._fn;
          _fn = fn;
        };
        # DRIFT 1, a renamed field: gen-types' two functions agree with each other on a witness field
        # the inline test does not read, so the inline test would read every rewritten `check' as
        # the type's own.
        renamed = genTypes // {
          witnessedCheck =
            fn:
            let
              check = record fn;
            in
            {
              inherit check;
              _checkWitnessMoved = check;
            };
          rewritesCheck = t: t ? _checkWitnessMoved && t ? check && t.check != t._checkWitnessMoved;
        };
        # DRIFT 2, the same field holding something else: the inline test would read every own
        # `check' as rewritten.
        reshaped = genTypes // {
          witnessedCheck =
            fn:
            let
              check = record fn;
            in
            {
              inherit check;
              _checkWitness = { inherit check; };
            };
          rewritesCheck = t: t ? _checkWitness && t ? check && t.check != t._checkWitness.check;
        };
        # DRIFT 3, a field beyond the two: both tests still agree on the pair, but gen-merge
        # re-publishes the pair by its two names, so every exported type would lose the third and
        # gen-types' own test would read each as its own.
        widened = genTypes // {
          witnessedCheck =
            fn:
            let
              check = record fn;
            in
            {
              inherit check;
              _checkWitness = check;
              _witnessTag = true;
            };
          rewritesCheck = t: t ? _witnessTag && t ? _checkWitness && t ? check && t.check != t._checkWitness;
        };
        # DRIFT 4, a test answering other than a boolean: an `if` over its answer aborts
        # uncatchably at the first fold that asks, so the door names it first.
        notBool = genTypes // {
          rewritesCheck = _: null;
        };
        # DRIFT 5, the pair this library spells: `witnessRecord`'s record
        # shaped otherwise than the one `witnessedCheck` publishes, so `exportType`'s pair is not
        # `witnessedCheck`'s.
        reshapedRecord = genTypes // {
          witnessRecord = fn: genTypes.witnessRecord fn // { _witnessTag = true; };
        };
        # ...or no record at all: a bare function, as the published `check` was before it was a record.
        bareRecord = genTypes // {
          witnessRecord = fn: fn;
        };
        # ...or shaped alike, but a record gen-types' own test does not read as a witness.
        unrecognisedRecord = genTypes // {
          witnessRecord = _: record null;
          rewritesCheck = t: genTypes.rewritesCheck t || (t ? check && t.check ? _fn && t.check._fn == null);
        };
      in
      {
        test-nixpkgs-types-as-the-vocabulary-refuses-by-name = {
          expr = (genMergeWith nixpkgsLib.types).evalModuleTree;
          expectedError = {
            type = "ThrownError";
            msg = withoutProtocol "`rewritesCheck', `witnessRecord', `witnessedCheck'";
          };
        };
        test-a-vocabulary-missing-one-protocol-name-names-it = {
          expr = (genMergeWith (removeAttrs genTypes [ "witnessedCheck" ])).evalModuleTree;
          expectedError = {
            type = "ThrownError";
            msg = withoutProtocol "`witnessedCheck'";
          };
        };
        test-a-protocol-name-that-cannot-be-applied-is-refused = {
          expr = (genMergeWith (genTypes // { rewritesCheck = true; })).evalModuleTree;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: declares a `types' whose `rewritesCheck' cannot be applied — the check-witness protocol every type this library exports is built and read through$";
          };
        };
        test-a-renamed-witness-field-is-refused-by-the-agreement-door = {
          expr = (genMergeWith renamed).evalModuleTree;
          expectedError = {
            type = "ThrownError";
            msg = disagrees "the inline test reads that pair with its `check' replaced as its own; the inline test's negation reads that pair with its `check' replaced as its own";
          };
        };
        test-a-witness-field-holding-something-else-is-refused-by-the-agreement-door = {
          expr = (genMergeWith reshaped).evalModuleTree;
          expectedError = {
            type = "ThrownError";
            msg = disagrees "the inline test reads the pair `witnessedCheck' built as rewritten; the inline test's negation reads the pair `witnessedCheck' built as rewritten";
          };
        };
        test-a-witness-pair-with-a-field-beyond-the-two-is-refused = {
          expr = (genMergeWith widened).evalModuleTree;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: declares a `types' whose `witnessedCheck' builds the fields `_checkWitness', `_witnessTag', `check' rather than exactly `check' and `_checkWitness', the two this library publishes on every exported type, so a field beyond them would be lost from each$";
          };
        };
        test-a-vocabulary-without-witnessRecord-names-it = {
          expr = (genMergeWith (removeAttrs genTypes [ "witnessRecord" ])).evalModuleTree;
          expectedError = {
            type = "ThrownError";
            msg = withoutProtocol "`witnessRecord'";
          };
        };
        test-a-test-answering-other-than-a-boolean-is-refused-by-name = {
          expr = (genMergeWith notBool).evalModuleTree;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: declares a `types' whose check-witness protocol answers other than a boolean: gen-types' `rewritesCheck' answers a null over the pair `witnessedCheck' built; gen-types' `rewritesCheck' answers a null over the pair `witnessedCheck' built with its `check' replaced\\. Its test is a predicate$";
          };
        };
        test-a-witness-record-shaped-otherwise-is-refused = {
          expr = (genMergeWith reshapedRecord).evalModuleTree;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: declares a `types' whose `witnessRecord' builds a record with the fields `__functor', `_fn', `_witnessTag' where the record `witnessedCheck' publishes has `__functor', `_fn', so the pair this library spells from it on every exported type is not the pair `witnessedCheck' builds$";
          };
        };
        test-a-witness-record-that-is-not-a-record-is-refused = {
          expr = (genMergeWith bareRecord).evalModuleTree;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: declares a `types' whose `witnessRecord' builds a lambda, where the check witness this library publishes under both fields of every exported type must be a record$";
          };
        };
        test-a-spelled-pair-the-test-reads-otherwise-is-refused = {
          expr = (genMergeWith unrecognisedRecord).evalModuleTree;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: declares a `types' whose check-witness protocol reads the pair this library spells from `witnessRecord' otherwise than the pair `witnessedCheck' builds: gen-types' `rewritesCheck' reads the pair this library spells from `witnessRecord' as rewritten\\. Every exported type publishes the spelled pair, so its witness would be misread$";
          };
        };
      };

    # A DECLARED `type` THAT IS NOT A TYPE IS REFUSED BY NAME WHERE THE FOLD DEMANDS IT (ADR-0025
    # item 1; `interface.typeDefect`). Each vocabulary member below publishes — the namespace judges
    # only what this library demands of it — and was accepted silently at the option, the definition
    # returned unchecked. One cell per arm of the predicate, and the freeform fold beside it.
    flake.testsError.declared-type =
      let
        T =
          (genMergeWith (
            genTypes
            // {
              bad5 = 5;
              badFn = _: 5;
              badPattern = { a }: genTypes.str;
              badTag = {
                _type = "option";
                type = genTypes.str;
                description = "d";
              };
            }
          )).types;
        read =
          type: v:
          realize {
            modules = [
              { options.p = gm.mkOption { inherit type; }; }
              { p = v; }
            ];
          };
        readCfg =
          type: v:
          (cfg {
            modules = [
              { options.p = gm.mkOption { inherit type; }; }
              { p = v; }
            ];
          }).p;
        refused = reason: {
          type = "ThrownError";
          msg = "^gen-merge: option `p' declares a `type' that ${reason}$";
        };
        notAType = kind: "is a value of type `${kind}', not a type";
        fnReason = "is a function, not a type \\(a type constructor must be applied\\)";
        freeform =
          type:
          realize {
            modules = [
              { freeformType = type; }
              { q = "a"; }
            ];
          };
      in
      {
        test-a-scalar-member-as-a-type-is-refused = {
          expr = read T.bad5 "a";
          expectedError = refused (notAType "int");
        };
        test-a-bare-constructor-as-a-type-is-refused = {
          expr = read T.enum "a";
          expectedError = refused fnReason;
        };
        test-an-under-applied-constructor-is-refused = {
          expr = read (T.enum "e") "a";
          expectedError = refused fnReason;
        };
        test-a-constructor-returning-a-non-type-is-refused = {
          expr = read (T.badFn 1) "a";
          expectedError = refused (notAType "int");
        };
        test-a-namespace-as-a-type-is-refused = {
          expr = read T.refinements "a";
          expectedError = refused "answers neither this library's type vocabulary nor any field of the foreign protocol";
        };
        test-a-tagged-non-type-is-refused = {
          expr = read T.badTag "a";
          expectedError = refused "is a tagged `option' value, not a type";
        };
        # An ABSENT `type` is the untyped option (the control below); a `type` stated as `null` is a
        # value in type position. nixpkgs refuses it too, uncatchably.
        test-a-null-type-is-refused = {
          expr = read null "a";
          expectedError = refused (notAType "null");
        };
        # Reached through the default alone: the fold demands the type there too.
        test-a-defaulted-option-with-a-non-type-is-refused = {
          expr = realize {
            modules = [
              {
                options.p = gm.mkOption {
                  type = T.bad5;
                  default = "d";
                };
              }
            ];
          };
          expectedError = refused (notAType "int");
        };
        # FALSIFIER, not a door: a pattern formal given the wrong set aborts inside the application,
        # before any value exists to be judged. Pinned so the door is never read as covering it.
        test-a-misapplied-pattern-constructor-aborts-before-the-door = {
          expr = read (T.badPattern { }) "a";
          expectedError = {
            type = "TypeError";
            msg = "called without required argument 'a'";
          };
        };
        test-a-non-type-freeform-is-refused = {
          expr = freeform T.bad5;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the freeform type is a value of type `int', not a type$";
          };
        };
        test-a-bare-constructor-freeform-is-refused = {
          expr = freeform T.enum;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the freeform type ${fnReason}$";
          };
        };
        # LIVE CONTROLS, same run. A leaf still refuses a bad definition with its own message and
        # admits a good one; the untyped option stays untyped; the fold's own vocabulary is admitted
        # (a type answering by `mergeDefs` alone, and the bare `mkType { }`); and the namespace door
        # is not widened — the scalar member still publishes.
        test-a-leaf-still-refuses-a-bad-definition-by-its-own-message = {
          expr = read T.str 1;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `p' is not of the expected type: ";
          };
        };
        test-controls-admitted = {
          expr = {
            str = readCfg T.str "a";
            untyped =
              (cfg {
                modules = [
                  { options.p = gm.mkOption { }; }
                  { p = "a"; }
                ];
              }).p;
            foldOnly = readCfg (T.mkType { mergeDefs = _loc: _defs: "folded"; }) "a";
            bareMkType = readCfg (T.mkType { }) "a";
            published = T ? bad5;
            freeform =
              (cfg {
                modules = [
                  { freeformType = T.attrsOf T.str; }
                  { q = "a"; }
                ];
              }).q;
          };
          expected = {
            str = "a";
            untyped = "a";
            foldOnly = "folded";
            bareMkType = "a";
            published = true;
            freeform = "a";
          };
        };
      };

    # A NON-TYPE IN AN ELEMENT POSITION IS REFUSED BY NAME WHERE A FOLD DEMANDS THE ELEMENT (ADR-0025
    # item 1). Every container demands its element through the published `mergeDefs`
    # (`lib/modules.nix` `mergeDefsWith`), and so does the freeform plane; each read below used to
    # return the definition unchecked. An element no fold demands is not judged (the controls).
    flake.testsError.element-type =
      let
        L = nixpkgsLib.types;
        read =
          type: v:
          realize {
            modules = [
              { options.p = gm.mkOption { inherit type; }; }
              { p = v; }
            ];
          };
        readCfg =
          type: v:
          (cfg {
            modules = [
              { options.p = gm.mkOption { inherit type; }; }
              { p = v; }
            ];
          }).p;
        refused = loc: reason: {
          type = "ThrownError";
          msg = "^gen-merge: option `${loc}' is folded through an element type that ${reason}$";
        };
        notAType = kind: "is a value of type `${kind}', not a type";
        freeform =
          type:
          cfg {
            modules = [
              { freeformType = type; }
              { x = "a"; }
            ];
          };
        direct =
          type:
          gm.mergeDefs [ "o" ] type [
            {
              file = "f";
              value = "a";
            }
          ];
      in
      {
        test-attrsOf-a-scalar-is-refused = {
          expr = read (t.attrsOf 5) { x = "a"; };
          expectedError = refused "p.x" (notAType "int");
        };
        # The element's segment is nixpkgs `listOf`'s, quoted as nixpkgs' `showOption` quotes it.
        test-listOf-a-scalar-is-refused = {
          expr = read (t.listOf 5) [ "a" ];
          expectedError = refused ''p\."\[definition 1-entry 1\]"'' (notAType "int");
        };
        test-nullOr-a-scalar-is-refused = {
          expr = read (t.nullOr 5) "a";
          expectedError = refused "p" (notAType "int");
        };
        test-either-a-scalar-first-is-refused = {
          expr = read (t.either 5 t.str) "a";
          expectedError = refused "p" (notAType "int");
        };
        # Nested: each level re-enters the same fold, and the loc names the concrete position, the
        # list element by nixpkgs `listOf`'s segment.
        test-a-nested-scalar-element-is-refused-at-its-position = {
          expr = read (t.attrsOf (t.listOf 5)) { x = [ "a" ]; };
          expectedError = refused ''p\.x\."\[definition 1-entry 1\]"'' (notAType "int");
        };
        test-attrsOf-a-bare-constructor-is-refused = {
          expr = read (t.attrsOf t.enum) { x = "a"; };
          expectedError = refused "p.x" "is a function, not a type \\(a type constructor must be applied\\)";
        };
        test-attrsOf-null-is-refused = {
          expr = read (t.attrsOf null) { x = "a"; };
          expectedError = refused "p.x" (notAType "null");
        };
        # The first member refuses the value, so the non-type member is the one chosen.
        test-either-a-scalar-reached-as-the-chosen-member-is-refused = {
          expr = read (t.either t.str 5) 1;
          expectedError = refused "p" (notAType "int");
        };
        # The published fold itself: `null` is a value in type position here too, never "untyped".
        test-the-published-mergeDefs-refuses-a-null-type = {
          expr = direct null;
          expectedError = refused "o" (notAType "null");
        };
        # The freeform plane folds its undeclared keys through the freeform type's own element.
        test-a-freeform-element-that-is-not-a-type-is-refused = {
          expr = builtins.deepSeq (freeform (t.attrsOf 5)) null;
          expectedError = refused "x" (notAType "int");
        };
        # LIVE CONTROLS, same run. The leaf still refuses a bad definition by its own message.
        test-an-element-leaf-still-refuses-a-bad-definition-by-its-own-message = {
          expr = read (t.attrsOf t.str) { x = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `p.x' is not of the expected type: ";
          };
        };
        # Legitimate elements admit, over both vocabularies, and an element no fold demands is not
        # judged.
        test-element-controls-admitted = {
          expr = {
            str = readCfg (t.attrsOf t.str) { x = "a"; };
            raw = readCfg (t.attrsOf t.raw) { x = "a"; };
            bareMkType = readCfg (t.attrsOf (t.mkType { })) { x = "a"; };
            foldOnly = readCfg (t.attrsOf (t.mkType { mergeDefs = _loc: _defs: "folded"; })) { x = "a"; };
            submodule = readCfg (t.attrsOf (t.submodule { options.q = gm.mkOption { type = t.str; }; })) {
              x.q = "a";
            };
            nullOr = readCfg (t.nullOr t.str) "a";
            either = readCfg (t.either t.int t.str) "a";
            foreignContainer = readCfg (L.attrsOf t.str) { x = "a"; };
            foreignElement = readCfg (t.attrsOf L.str) { x = "a"; };
            directRaw = direct t.raw;
            freeform = (freeform (t.attrsOf t.str)).x;
            emptyAttrsOf = readCfg (t.attrsOf 5) { };
            nullNullOr = readCfg (t.nullOr 5) null;
            firstMember = readCfg (t.either t.str 5) "a";
          };
          expected = {
            str.x = "a";
            raw.x = "a";
            bareMkType.x = "a";
            foldOnly.x = "folded";
            submodule.x.q = "a";
            nullOr = "a";
            either = "a";
            foreignContainer.x = "a";
            foreignElement.x = "a";
            directRaw = "a";
            freeform = "a";
            emptyAttrsOf = { };
            nullNullOr = null;
            firstMember = "a";
          };
        };
        # THE LAZINESS CONTRACT: the element is judged at its fold and never before it. Reading the
        # keys forces no element, and an element type bound through the config is read at the fold,
        # where a judgement at the container's construction would force it early.
        test-reading-the-keys-forces-no-element = {
          expr = builtins.attrNames (readCfg (t.attrsOf 5) { x = "a"; });
          expected = [ "x" ];
        };
        test-a-config-derived-element-type-is-read-at-the-fold = {
          expr =
            (cfg {
              modules = [
                (
                  { config, ... }:
                  {
                    options.t = gm.mkOption {
                      type = t.raw;
                      default = t.raw;
                    };
                    options.p = gm.mkOption { type = t.attrsOf config.t; };
                  }
                )
                { p.x = "a"; }
              ];
            }).p;
          expected.x = "a";
        };
      };

    # The nesting declaration's two refusals. `declaresNesting` at fuel
    # exhaustion (S2, RULED (i)) names the fuel and the remedy, on nixpkgs' `types.json` shape; a
    # `declaresNesting` marker other than `false` is refused at `mkOptionType`, naming the field.
    # `ci/tests/nesting-declaration.nix` pins that each is catchable and holds the opt-out's arm.
    flake.testsError.nesting-declaration =
      let
        np = nixpkgsLib.types;
        # `ci/tests/nesting-declaration.nix`'s stand-in, stating no `getSubModules`, and its record offering an element
        # by payload alone. Below a nixpkgs container the walks ask a frontier member `getSubModules` first, as
        # nixpkgs' `fixupOptionType` does, so each read aborts as nixpkgs' own mount of the same container aborts
        # (the `-nixpkgs-mount` twin): divergence inherited, not added
        standIn = {
          name = "standIn";
          nests = { };
          mergeDefs = {
            __functor =
              _: _loc: defs:
              (builtins.head defs).value;
            threaded =
              _ev: _loc: defs:
              (builtins.head defs).value;
          };
        };
        handrolled = elemType: {
          name = "handrolled";
          functor = {
            name = "handrolled";
            payload = { inherit elemType; };
          };
        };
        noModuleSet = {
          type = "EvalError";
          msg = "attribute 'getSubModules' missing";
        };
        mounted =
          type: def:
          force
            (nixpkgsLib.evalModules {
              modules = [
                { options.h = nixpkgsLib.mkOption { inherit type; }; }
                { config.h = def; }
              ];
            }).config.h;
        standInReads = {
          foreign = {
            gen = interface.canNest (np.attrsOf standIn);
            twin = mounted (np.attrsOf standIn) { a = 1; };
          };
          # the gen arms of these four are read at the doors (`nesting-declaration-at-the-door`)
          direct.twin = mounted (np.uniq standIn) 1;
          transitive.twin = mounted (np.uniq (np.attrsOf standIn)) { a = 1; };
          coerced.twin = mounted (np.coercedTo np.str (x: x) standIn) "s";
          below.twin = mounted (np.uniq (handrolled standIn)) 1;
        };
      in
      builtins.listToAttrs (
        builtins.concatMap (
          m:
          (
            if standInReads.${m} ? gen then
              [
                {
                  name = "test-a-stand-in-stating-no-module-set-aborts-below-a-nixpkgs-container-${m}";
                  value = {
                    expr = force standInReads.${m}.gen;
                    expectedError = noModuleSet;
                  };
                }
              ]
            else
              [ ]
          )
          ++ [
            {
              name = "test-a-stand-in-stating-no-module-set-aborts-below-a-nixpkgs-container-${m}-nixpkgs-mount";
              value = {
                expr = standInReads.${m}.twin;
                expectedError = noModuleSet;
              };
            }
          ]
        ) (builtins.attrNames standInReads)
      )
      // {
        test-a-true-marker-is-refused-at-mk-option-type = {
          expr = force (
            gm.mkOptionType {
              name = "marked";
              declaresNesting = true;
            }
          );
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option type `marked' states `declaresNesting' as `true'; the field is a declared opt-out and takes only `false'[.] A type that wraps a gen nesting type states it by carrying that type as its element, not by this field$";
          };
        };
        test-a-non-boolean-marker-is-refused-at-mk-option-type = {
          expr = force (
            gm.mkOptionType {
              name = "marked";
              declaresNesting = "no";
            }
          );
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option type `marked' states `declaresNesting' as a string; the field is a declared opt-out and takes only `false'[.] A type that wraps a gen nesting type states it by carrying that type as its element, not by this field$";
          };
        };
      };

    # What a foreign type declares, read at the doors that read it. `mkOptionType` refuses a type
    # declaring a gen nesting element it cannot thread, a payload offering one, a walk past its fuel and
    # a marker other than `false`, each by name. Below a nixpkgs container a stand-in stating no module
    # set aborts at `mkOptionType` and at an option alike, as nixpkgs' own mount of the same container
    # does (`nesting-declaration`'s `-nixpkgs-mount` twins); each abort cell's control serves the same
    # container over a stock element and over an opted-out gen `submodule`, at the same door.
    flake.testsError.nesting-declaration-at-the-door =
      let
        np = nixpkgsLib.types;
        standIn = {
          name = "standIn";
          nests = { };
          mergeDefs = {
            __functor =
              _: _loc: defs:
              (builtins.head defs).value;
            threaded =
              _ev: _loc: defs:
              (builtins.head defs).value;
          };
        };
        standInF = standIn // {
          getSubModules = [ ];
        };
        handrolled = elemType: {
          name = "handrolled";
          functor = {
            name = "handrolled";
            payload = { inherit elemType; };
          };
        };
        valueType = np.nullOr (
          np.oneOf [
            np.str
            (np.attrsOf valueType)
            (np.listOf valueType)
          ]
        );
        imported = x: builtins.seq (gm.mkOptionType x) true;
        atOption =
          type: def:
          force
            (gm.evalModuleTree { } [
              { options.o = gm.mkOption { inherit type; }; }
              { config.o = def; }
            ]).config.o;
        door = "^gen-merge: `mkOptionType': ";
        declares =
          name: role:
          door
          + "the option type `${name}' declares a gen nesting type as an element [(]its `nestedTypes[.]${role}'[)], and it cannot thread the evaluation to that nested tree here.*";
        offers =
          door + "the option type `handrolled' offers a type declaring a gen nesting type to merge on .*";
        refusal = msg: {
          type = "ThrownError";
          inherit msg;
        };
        noModuleSet = {
          type = "EvalError";
          msg = "attribute 'getSubModules' missing";
        };
        optedOut = t.submodule { } // {
          declaresNesting = false;
        };
        # each variant: its container over an element, and a definition for each element (`str`, the opted-out
        # `submodule`, the stand-in)
        variants = {
          direct = {
            over = np.uniq;
            str = "s";
            sub = { };
            standIn = 1;
          };
          transitive = {
            over = e: np.uniq (np.attrsOf e);
            str.a = "s";
            sub.a = { };
            standIn.a = 1;
          };
          coerced = {
            over = np.coercedTo np.str (x: x);
            str = "s";
            sub = { };
            standIn = "s";
          };
          below = {
            over = e: np.uniq (handrolled e);
            str = "s";
            sub = { };
            standIn = 1;
          };
        };
      in
      {
        test-a-type-declaring-a-nesting-element-is-refused-by-name = {
          expr = imported (np.uniq standInF);
          expectedError = refusal (declares "unique" "elemType");
        };
        test-a-type-declaring-a-nesting-element-transitively-is-refused-by-name = {
          expr = imported (np.uniq (np.attrsOf standInF));
          expectedError = refusal (declares "unique" "elemType");
        };
        test-a-coerced-type-declaring-a-nesting-element-is-refused-by-name = {
          expr = imported (np.coercedTo np.str (x: x) standInF);
          expectedError = refusal (declares "coercedTo" "finalType");
        };
        test-a-payload-offering-a-nesting-element-is-refused-by-name = {
          expr = imported (handrolled standIn);
          expectedError = refusal offers;
        };
        test-a-payload-offering-a-nesting-element-below-is-refused-by-name = {
          expr = imported (np.uniq (handrolled standIn // { getSubModules = [ ]; }));
          expectedError = refusal offers;
        };
        test-a-payload-offering-a-nesting-member-is-refused-by-name = {
          expr = imported (handrolled [
            np.str
            standIn
          ]);
          expectedError = refusal offers;
        };
        test-a-self-referential-element-is-refused-naming-the-fuel-and-the-remedy = {
          expr = imported (np.uniq valueType);
          expectedError = refusal "^gen-merge: cannot decide whether the option type `unique' declares a gen nesting type as an element: its type structure nests deeper than the walk's fuel [(]32[)], as a self-referential element does[.] Wrap the element in a recognised container [(]attrsOf, lazyAttrsOf, listOf, nullOr, either, oneOf[)], declare no gen nesting element, or state the answer with `declaresNesting = false' on the type$";
        };
        test-a-true-marker-on-a-type-is-refused = {
          expr = imported (np.uniq np.str // { declaresNesting = true; });
          expectedError = refusal "^gen-merge: the option type `unique' states `declaresNesting' as `true'.*";
        };
        test-a-string-marker-on-a-type-is-refused = {
          expr = imported (np.uniq np.str // { declaresNesting = "no"; });
          expectedError = refusal "^gen-merge: the option type `unique' states `declaresNesting' as a string.*";
        };
        test-a-true-marker-on-an-element-is-refused-where-the-walk-meets-it = {
          expr = imported (np.uniq (np.str // { declaresNesting = true; }));
          expectedError = refusal "^gen-merge: the option type `str' states `declaresNesting' as `true'.*";
        };
        test-a-string-marker-on-an-element-is-refused-where-the-walk-meets-it = {
          expr = imported (np.uniq (np.str // { declaresNesting = "no"; }));
          expectedError = refusal "^gen-merge: the option type `str' states `declaresNesting' as a string.*";
        };
      }
      // builtins.listToAttrs (
        builtins.concatMap (
          m:
          let
            v = variants.${m};
          in
          [
            {
              name = "test-a-stand-in-stating-no-module-set-aborts-below-a-nixpkgs-container-${m}-at-mk-option-type";
              value = {
                expr =
                  withControl
                    [
                      (imported (v.over np.str))
                      (imported (v.over optedOut))
                    ]
                    [ true true ]
                    (imported (v.over standIn));
                expectedError = noModuleSet;
              };
            }
            {
              name = "test-a-stand-in-stating-no-module-set-aborts-below-a-nixpkgs-container-${m}-at-an-option";
              value = {
                expr =
                  withControl
                    [
                      (atOption (v.over np.str) v.str)
                      (atOption (v.over optedOut) v.sub)
                    ]
                    [ null null ]
                    (atOption (v.over standIn) v.standIn);
                expectedError = noModuleSet;
              };
            }
          ]
        ) (builtins.attrNames variants)
      );

    # The import refusal at both of its doors, and the fuel
    # refusal at the engine's. The engine's names `evalModuleTree` and the option; `mkOptionType`'s
    # names that door. Each names the container and what in it declared the element.
    # `ci/tests/nesting-threaded.nix` pins that each is catchable. The one `submodule` row of U2-o
    # (a lax tree inside a `submodule`, whose child evaluates in the submodule's called mode) keeps
    # today's literal, and the `$` is load-bearing: a message with a suffix fails it.
    flake.testsError.nesting-threaded =
      let
        np = nixpkgsLib.types;
        sub = t.submodule { options.x = gm.mkOption { type = t.int; }; };
        # A record built through gen's own `mkOptionType` door whose fold is its rebuild's.
        coherentDoor =
          let
            ySub = np.submodule { options.x = nixpkgsLib.mkOption { type = np.int; }; };
            self = gm.mkOptionType {
              name = "coherent";
              check = builtins.isAttrs;
              merge = loc: defs: ySub.merge loc defs;
              inherit (ySub) getSubOptions;
              getSubModules = [ ];
              substSubModules = _: ySub;
              functor = nixpkgsLib.types.defaultFunctor "coherent" // {
                binOp = a: _: a;
                payload = { };
                type = _: self;
              };
            };
          in
          self;
        fanOut =
          l: r:
          nixpkgsLib.mkOptionType {
            name = "fanOut";
            check = x: l.check x || r.check x;
            merge =
              loc: defs: if builtins.all (d: l.check d.value) defs then l.merge loc defs else r.merge loc defs;
            nestedTypes = {
              left = l;
              right = r;
            };
            substSubModules = m: fanOut (l.substSubModules m) (r.substSubModules m);
          };
        # A stock submodule with a defaulted option: what nixpkgs gives it is `{ y = 7; }`.
        consumer = np.submodule {
          options.y = nixpkgsLib.mkOption {
            type = np.int;
            default = 7;
          };
        };
        opt =
          type: def:
          force
            (gm.evalModuleTree { } [
              {
                options.h = gm.mkOption { inherit type; };
                config.h = def;
              }
            ]).config.h;
        protocol = {
          inherit (sub) getSubOptions getSubModules;
          substSubModules = _: sub;
        };
        valueType = np.nullOr (
          np.oneOf [
            np.str
            (np.attrsOf valueType)
            (np.listOf valueType)
          ]
        );
        # The remedies are the ones that exist: the six, a container whose
        # rebuild threads, and the opt-out with its price.
        rule = "and it cannot thread the evaluation to that nested tree here[.] Use attrsOf, lazyAttrsOf, listOf, nullOr, either or oneOf; or, bound in gen's own evaluation rather than through `mkOptionType', a container whose `substSubModules' rebuild states its element and whose `check' does not read the nested tree; or state `declaresNesting = false' on the type and take the stated price: a nested tree it forwards to is then evaluated standalone$";
        # The option's value applied to `null`, forced: a function-valued option's body.
        call =
          type: def:
          force (
            (gm.evalModuleTree { } [
              {
                options.h = gm.mkOption { inherit type; };
                config.h = def;
              }
            ]).config.h
              null
          );
        # The verdict on a refined gen element under a threaded container and under its sibling.
        refinedElement = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h[.]a' is not of type `submodule', in `<unknown-file>'$";
        };
        # A hand-rolled forwarding container: its rebuild is `drop` where given, and otherwise
        # forwards the module list to its element, as nixpkgs' own containers do.
        fwdBy =
          drop: elem:
          nixpkgsLib.mkOptionType {
            name = "fwd";
            check = _: true;
            merge = loc: defs: elem.merge loc defs;
            nestedTypes.elemType = elem;
            inherit (elem) getSubOptions getSubModules;
            substSubModules = if drop != null then drop else (m: fwdBy null (elem.substSubModules m));
          };
        # The door and the option, as the caller named them.
        atEngine = "`evalModuleTree' at option `h': ";
        atImport = "`mkOptionType': ";
        # OQ1 arm (ii-a): the walk's offer refusal, opened with the caller's door.
        offered =
          door: name:
          "^gen-merge: ${door}the option type `${name}' offers a type declaring a gen nesting type to merge on [(]its functor payload's `elemType'[)] but states no element it carries; a payload says what a type merges on, not what it carries, so its fold would evaluate the nested tree standalone and nothing would say so[.] State the element in `nestedTypes[.]elemType' or a top-level `elemType', or state `declaresNesting = false' on the type and take that stated price$";
        # OQ2 arm (b): the disagreement between what a record carries and what it merges on.
        disagrees =
          name: what:
          "^gen-merge: ${atEngine}the option type `${name}' states its ${what} in a carrying spelling and offers a different one to merge on in its functor payload's `elemType'; it would carry one type and merge on another, so no reading of it is the type it states[.] State the same type in both$";
        # nixpkgs' `types.json` shape, built once per call: two calls are two distinct constructions
        # of one shape, each with a self-referential `description`.
        json =
          _:
          let
            v = np.nullOr (
              np.oneOf [
                np.str
                (np.attrsOf v)
                (np.listOf v)
              ]
            );
          in
          v;
        # A strict tree record, built once per call: two calls are two distinct constructions.
        tree = _: (gm.evalModuleTree { } [ { options.a = gm.mkOption { type = t.int; }; } ]).type;
      in
      {
        # A merge over no definitions is at its `loc`: an option of the tree it
        # merges, used and never defined, is named at the host's loc, as nixpkgs names `h.u'.
        test-a-merge-over-no-definitions-names-the-hosts-loc = {
          expr =
            let
              g = t.submodule { options.u = gm.mkOption { type = t.int; }; };
            in
            force
              (nixpkgsLib.evalModules {
                modules = [
                  {
                    options.h = nixpkgsLib.mkOption {
                      type = nixpkgsLib.mkOptionType {
                        name = "zero";
                        inherit (g) check;
                        merge = loc: _: g.merge loc [ ];
                        nestedTypes.elemType = g;
                      };
                    };
                  }
                  { config.h = { }; }
                ];
              }).config.h.u;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `h[.]u' is used but not defined$";
          };
        };
        # F2 α (M3): a rebuild that drops its argument does not bring the threaded element back marked
        # (`threadsAt`), and would reach the tree through the bridge, so it is refused by name (one
        # that forwards it threads: `ci/tests/nesting-threaded.nix`, `nesting-threaded-rehome`).
        # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { x = 1; }; this pins the refusal, not a verdict that it is right.
        test-a-rebuild-that-drops-its-element-is-refused-by-name = {
          expr = opt (fwdBy (_: sub) sub) { x = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `fwd' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
          };
        };
        # A record stating `carries` and no `substructure`: the walk reads its carried element (gen's), the
        # forward step reads its `nestedTypes.elemType` (`int`), so no level forms there, and the chain is
        # refused by name as it was before `levelOf` read FACTS: FACTS are threaded only by `nestedTypes` key,
        # where `declaredWrapped` reads `nestedTypes`, never by position.
        # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { a = 1; }; this pins the refusal, not a verdict that it is right.
        test-a-carried-element-the-forward-step-does-not-read-is-refused-by-name = {
          expr = opt (np.uniq ((np.lazyAttrsOf np.int) // { carries.element = sub; })) { a = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `unique' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
          };
        };
        # A fan-out container hands the marker to every position it rebuilds, so a SIBLING
        # of the threaded element that substitutes a module set would get the marker in place of the
        # set nixpkgs leaves it. It is judged on the ORIGINAL record (its own `substSubModules` over
        # the marker answers non-null), whatever its rebuild then says: one that relabels the list,
        # one whose rebuild drops `getSubModules`, and one that stores the list as its value.
        # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { y = 7; }; this pins the refusal, not a verdict that it is right.
        test-a-sibling-that-relabels-the-module-list-is-refused-by-name = {
          expr = opt (np.uniq (
            fanOut (np.listOf sub) (
              consumer
              // {
                substSubModules =
                  m: consumer.substSubModules (map (nixpkgsLib.setDefaultModuleLocation "relabel") m);
              }
            )
          )) { };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `unique' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
          };
        };
        # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { y = 7; }; this pins the refusal, not a verdict that it is right.
        test-a-sibling-whose-rebuild-drops-its-module-set-is-refused-by-name = {
          expr = opt (np.uniq (
            fanOut (np.listOf sub) (
              consumer // { substSubModules = m: consumer.substSubModules m // { getSubModules = null; }; }
            )
          )) { };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `unique' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
          };
        };
        # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves 1; this pins the refusal, not a verdict that it is right.
        test-a-sibling-that-stores-the-module-list-is-refused-by-name = {
          expr = builtins.length (opt (fanOut (np.listOf sub) np.deferredModule) { }).imports;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `fanOut' declares a gen nesting type as an element [(]its `nestedTypes[.]left'[)], ${rule}";
          };
        };
        # A sibling stating no module set is not asked by the walk, so its override
        # dereferencing the stock rebuild's `null` is never called; a stock `either` as the element is
        # then refused by name as it is beside any sibling (`nesting-threaded-rehome` serves the gen
        # ones).
        # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { x = 1; }; this pins the refusal, not a verdict that it is right.
        test-a-stock-either-beside-a-sibling-stating-no-module-set-is-refused-by-name = {
          expr =
            let
              readsNull =
                a:
                a
                // {
                  merge = loc: defs: a.merge loc (builtins.tail defs);
                  substSubModules = m: readsNull (a.substSubModules m);
                };
            in
            opt (np.coercedTo (readsNull np.int) (_: throw "coerced") (np.either sub np.str)) { x = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `coercedTo' declares a gen nesting type as an element [(]its `nestedTypes[.]finalType'[)], ${rule}";
          };
        };
        # OPEN DEFECTS (the owner's parity-defect rule, 2026-10-09, rule 1; ruled
        # 2026-10-10): nixpkgs serves each of these, a foreign `either` or `oneOf` holding a gen
        # submodule below a container that does not thread; the value twin is
        # `ci/tests/nesting-threaded.nix`, `nesting-threaded-open-defects`.
        test-a-foreign-either-below-coercedTo-is-refused-by-name = {
          expr = opt (np.coercedTo np.int (_: throw "coerced") (np.either sub np.str)) { x = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `coercedTo' declares a gen nesting type as an element [(]its `nestedTypes[.]finalType'[)], ${rule}";
          };
        };
        test-a-foreign-oneOf-below-coercedTo-is-refused-by-name = {
          expr = opt (np.coercedTo np.int (_: throw "coerced") (
            np.oneOf [
              np.str
              np.bool
              sub
            ]
          )) { x = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `coercedTo' declares a gen nesting type as an element [(]its `nestedTypes[.]finalType'[)], ${rule}";
          };
        };
        test-a-foreign-either-below-uniq-is-refused-by-name = {
          expr = opt (np.uniq (np.either sub np.str)) { x = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `unique' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
          };
        };
        test-a-foreign-oneOf-below-uniq-is-refused-by-name = {
          expr = opt (np.uniq (
            np.oneOf [
              np.str
              np.bool
              sub
            ]
          )) { x = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `unique' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
          };
        };
        test-a-foreign-either-below-a-listOf-below-coercedTo-is-refused-by-name = {
          expr = opt (np.coercedTo np.int (_: throw "coerced") (np.listOf (np.either sub np.str))) [
            { x = 1; }
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `coercedTo' declares a gen nesting type as an element [(]its `nestedTypes[.]finalType'[)], ${rule}";
          };
        };
        # A consumer the declarations do not show reads the marker as modules and meets its import,
        # which refuses by name: never an empty module folded silently.
        # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { y = 7; }; this pins the refusal, not a verdict that it is right.
        test-an-undeclared-consumer-meets-the-marker-and-is-refused-by-name = {
          expr = opt (
            let
              hid =
                e: h:
                nixpkgsLib.mkOptionType {
                  name = "hid";
                  check = builtins.isAttrs;
                  merge = loc: defs: h.merge loc defs;
                  nestedTypes.elemType = e;
                  substSubModules = m: hid (e.substSubModules m) (h.substSubModules m);
                };
            in
            hid sub consumer
          ) { };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `hid' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
          };
        };
        # nixpkgs mounts a type as its rebuild at the option's ROOT only. Below a union, which states
        # no module set, it folds the member by the member's own merge, so gen does not rebuild it
        # there: it is refused by name, never served by a rebuild nixpkgs does not take.
        # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves "OWN-MERGE"; this pins the refusal, not a verdict that it is right.
        test-a-member-below-a-union-is-not-mounted-as-its-rebuild = {
          expr = opt (np.either np.int (
            nixpkgsLib.mkOptionType {
              name = "own";
              check = builtins.isAttrs;
              merge = _: _: "OWN-MERGE";
              getSubModules = [ ];
              substSubModules = _: np.submodule { options.x = gm.mkOption { type = t.int; }; };
              nestedTypes.elemType = sub;
            }
          )) { x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `own' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
          };
        };
        # A root whose rebuild is not an option type (`mkOptionType`'s default `m: null`) is not
        # mounted as one. Parity refusal: nixpkgs aborts (`expected a set but found null`).
        test-a-root-whose-rebuild-is-not-a-type-is-refused-by-name = {
          expr = opt (nixpkgsLib.mkOptionType {
            name = "nullsub";
            check = builtins.isAttrs;
            merge = nixpkgsLib.mergeOneOption;
            getSubModules = [ ];
            nestedTypes.elemType = sub;
          }) { x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `nullsub' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
          };
        };
        # A root stating a module set with NO gen element whose rebuild is not an option type
        # is refused by name, where nixpkgs aborts on the null type it mounts.
        test-a-root-with-no-gen-element-whose-rebuild-is-not-a-type-is-refused-by-name = {
          expr = opt (nixpkgsLib.mkOptionType {
            name = "nullsub";
            check = builtins.isAttrs;
            merge = nixpkgsLib.mergeOneOption;
            getSubModules = [ ];
          }) { x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `nullsub' states a module set [(]`getSubModules'[)], and its `substSubModules' rebuild over that set is not an option type[.]";
          };
        };
        # The same root whose rebuild is a functor returning no function (gen-prelude's `applicability`
        # answers false) is refused by name too, where calling it aborts uncatchably in both engines.
        test-a-root-whose-rebuild-is-a-functor-returning-no-function-is-refused-by-name = {
          expr = opt (nixpkgsLib.mkOptionType {
            name = "fnsub";
            check = builtins.isAttrs;
            merge = nixpkgsLib.mergeOneOption;
            getSubModules = [ ];
            substSubModules = {
              __functor = _: 5;
            };
          }) { x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `fnsub' states a module set [(]`getSubModules'[)], and its `substSubModules' rebuild over that set is not an option type[.]";
          };
        };
        # A copy of a built nixpkgs submodule, its rebuild rewritten to such a functor, the same.
        test-a-submodule-copy-whose-rebuild-is-a-functor-returning-no-function-is-refused-by-name = {
          expr = opt (
            np.submodule { options.x = nixpkgsLib.mkOption { type = np.int; }; }
            // {
              substSubModules = {
                __functor = _: 5;
              };
            }
          ) { x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `submodule' states a module set [(]`getSubModules'[)], and its `substSubModules' rebuild over that set is not an option type[.]";
          };
        };
        # A door record stating a module set whose rebuild is not an option type is refused by
        # name, where nixpkgs aborts on the null type it mounts.
        test-a-door-root-whose-rebuild-is-not-a-type-is-refused-by-name = {
          expr = opt (
            (
              let
                self = gm.mkOptionType {
                  name = "nullsub";
                  check = builtins.isAttrs;
                  merge = _: _: "OWN-MERGE";
                  getSubOptions = _: { };
                  getSubModules = [ ];
                  substSubModules = _: null;
                  functor = nixpkgsLib.types.defaultFunctor "nullsub" // {
                    binOp = a: _: a;
                    payload = { };
                    type = _: self;
                  };
                };
              in
              self
            )
          ) { x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `nullsub' states a module set [(]`getSubModules'[)], and its `substSubModules' rebuild over that set is not an option type[.]";
          };
        };
        # A door record stating a v2 merge beside a plain `check` over a module set has its check
        # ride on the mount, as a foreign root's does: what the check rejects is refused.
        test-a-door-root-with-an-adhoc-check-refuses-what-it-rejects = {
          expr = opt (
            let
              ySub = np.submodule { options.x = nixpkgsLib.mkOption { type = np.int; }; };
              self = gm.mkOptionType {
                name = "adhoc";
                check = v: builtins.isAttrs v && v.x != 2;
                inherit (ySub) merge getSubOptions;
                getSubModules = [ ];
                substSubModules = _: ySub;
                functor = nixpkgsLib.types.defaultFunctor "adhoc" // {
                  binOp = a: _: a;
                  payload = { };
                  type = _: self;
                };
              };
            in
            self
          ) { x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `h' is not of type `submodule', in `<unknown-file>'$";
          };
        };
        # A door record stating `verify` is a gen leaf, never mounted: a refinement over a gen
        # submodule (gen-schema's `refined` shape) still refuses what it rejects under a gen container.
        test-a-door-record-stating-verify-keeps-its-refinement-under-a-gen-container = {
          expr = opt (t.attrsOf (
            let
              self = gm.mkOptionType (
                builtins.removeAttrs sub [
                  "functor"
                  "typeMerge"
                  "__mint"
                ]
                // {
                  verify = v: if (v.x or 0) > 5 then null else "x must exceed 5";
                  functor = {
                    name = "refined<submodule>";
                    type = _: self;
                    payload = null;
                    binOp = _: _: null;
                  };
                }
              );
            in
            self
          )) { a.x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `h[.]a' is not of the expected type: x must exceed 5";
          };
        };
        # A door record's own `check` rides on its rebuild under a gen container, so the
        # definition it rejects is refused, where nixpkgs' fix-up erases the check.
        test-a-door-root-s-own-check-rides-on-its-rebuild-under-a-gen-container = {
          expr = opt (t.attrsOf (
            (
              let
                self = gm.mkOptionType {
                  name = "strict";
                  check = v: builtins.isAttrs v && v ? z;
                  merge = _: _: "OWN-MERGE";
                  getSubOptions = _: { };
                  getSubModules = [ ];
                  substSubModules = _: np.submodule { options.x = nixpkgsLib.mkOption { type = np.int; }; };
                  functor = nixpkgsLib.types.defaultFunctor "strict" // {
                    binOp = a: _: a;
                    payload = { };
                    type = _: self;
                  };
                };
              in
              self
            )
          )) { a.x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `h[.]a' is not of type";
          };
        };
        # A crossed door record passed through the door again outside the class keeps the
        # `mount` its first crossing stated (`importedSubstructure` copies `substructure`), so the
        # class is re-tested where the mark is read (`crossedRoot`): under a gen container, gen-schema's
        # `refined` derivation of it still refuses what its refinement rejects.
        test-a-re-doored-refined-door-record-keeps-its-refinement-under-a-gen-container = {
          expr = opt (t.attrsOf (
            let
              self = gm.mkOptionType (
                builtins.removeAttrs coherentDoor [
                  "functor"
                  "typeMerge"
                  "__mint"
                ]
                // {
                  verify = v: if builtins.isAttrs v && (v.x or 0) > 5 then null else "x must exceed 5";
                  functor = {
                    name = "refined<coherent>";
                    type = _: self;
                    payload = null;
                    binOp = _: _: null;
                  };
                }
              );
            in
            self
          )) { a.x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `h[.]a' is not of the expected type: x must exceed 5$";
          };
        };
        # The same stale mark under an ad-hoc `// { check }` over a crossed door record: under a
        # gen container the override's check still refuses what it rejects, because the mount's
        # carriage is built from the record handed in (`mountOf`), never from its first crossing.
        test-an-adhoc-override-of-a-door-record-keeps-its-refusal-under-a-gen-container = {
          expr = opt (t.attrsOf (coherentDoor // { check = v: builtins.isAttrs v && v ? z; })) { a.x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `h[.]a' is not of type";
          };
        };
        # The record's own `check` rides on the root's rebuild, so an `addCheck`
        # over a stock submodule root still refuses the definition it rejects.
        test-a-root-s-own-check-rides-on-its-rebuild = {
          expr = opt (np.addCheck (np.submodule {
            freeformType = np.attrsOf np.int;
          }) (v: !(v ? z))) { z = 3; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `h' is not of type `open submodule of attribute set of signed integer'";
          };
        };
        # The record's own `check` rides on a rebuild that is gen's own type too, so an
        # `addCheck` over a root whose rebuild is a gen submodule still refuses what it rejects.
        test-a-root-s-own-check-rides-on-a-gen-rebuild = {
          expr = opt (np.addCheck (nixpkgsLib.mkOptionType {
            name = "ownG";
            check = builtins.isAttrs;
            merge = nixpkgsLib.mergeOneOption;
            getSubModules = [ ];
            substSubModules = _: t.submodule { options.x = gm.mkOption { type = t.int; }; };
          }) (v: (v.x or 9) > 5)) { x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `h' is not of type `submodule'";
          };
        };
        # The check rides on the rebuild of a payload-null copy of a freeform submodule too,
        # so the definition the `addCheck` rejects is refused, where nixpkgs' fix-up erases the check.
        test-a-copied-freeform-submodule-root-s-own-check-rides-on-its-rebuild = {
          expr = opt (np.addCheck (
            let
              ff = np.submodule { freeformType = np.attrsOf sub; };
            in
            nixpkgsLib.mkOptionType {
              name = "submodule";
              inherit (ff)
                check
                merge
                getSubOptions
                getSubModules
                substSubModules
                nestedTypes
                emptyValue
                description
                ;
            }
          ) (v: v ? k)) { q.x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `h' is not of type `open submodule of attribute set of [(]submodule[)]'";
          };
        };
        # A rebuild stating a `merge` but no `check` is no option type, refused by name.
        test-a-root-whose-rebuild-states-no-check-is-refused-by-name = {
          expr = opt (nixpkgsLib.mkOptionType {
            name = "nocheck";
            check = builtins.isAttrs;
            merge = nixpkgsLib.mergeOneOption;
            getSubModules = [ ];
            substSubModules = _: { merge = nixpkgsLib.mergeOneOption; };
          }) { x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `nocheck' states a module set [(]`getSubModules'[)], and its `substSubModules' rebuild over that set is not an option type[.]";
          };
        };
        # An ad-hoc `check` on a copied submodule rides on the mount, which would otherwise erase
        # it silently: what it rejects is refused by the checked fold.
        test-an-adhoc-check-on-a-copied-submodule-root-refuses-what-it-rejects = {
          expr = opt (
            let
              r = np.submodule { options.x = gm.mkOption { type = t.int; }; };
            in
            nixpkgsLib.mkOptionType {
              name = "submodule";
              inherit (r)
                check
                merge
                getSubOptions
                getSubModules
                substSubModules
                nestedTypes
                emptyValue
                description
                ;
            }
            // {
              check = v: v.x > 5;
            }
          ) { x = 2; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `h' is not of type `submodule'";
          };
        };
        # A rebuild whose marked element is stated, but beside a position that CONSUMED the marker
        # (a copied submodule, which now states the marker as its module set), is not the container
        # nixpkgs merges with: threading it would fold the copy as an empty module and drop its
        # defaulted option, silently. The record states no module set to be mounted over, so it is
        # refused by name.
        # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { y = 7; }; this pins the refusal, not a verdict that it is right.
        test-a-rebuild-beside-a-consumed-marker-is-refused-by-name = {
          expr =
            let
              pair =
                l: r:
                nixpkgsLib.mkOptionType {
                  name = "pair";
                  check = x: l.check x || r.check x;
                  merge =
                    loc: defs: if builtins.all (d: l.check d.value) defs then l.merge loc defs else r.merge loc defs;
                  nestedTypes = {
                    left = l;
                    right = r;
                  };
                  substSubModules = m: pair (l.substSubModules m) (r.substSubModules m);
                };
              s = np.submodule {
                options.y = nixpkgsLib.mkOption {
                  type = np.int;
                  default = 7;
                };
              };
              copy = nixpkgsLib.mkOptionType {
                name = "submodule";
                inherit (s)
                  check
                  merge
                  getSubOptions
                  getSubModules
                  substSubModules
                  nestedTypes
                  emptyValue
                  description
                  ;
              };
            in
            opt (np.uniq (pair (np.listOf sub) copy)) { };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `unique' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
          };
        };
        # A record whose `substSubModules` is null beside a null `getSubModules` is valid nixpkgs
        # (it never calls the field), so it is not called: it rebuilds nothing and states no module
        # set to be mounted over as nixpkgs' `fixupOptionType` mounts one, so it is refused by name.
        # (A record that does state one is mounted so and gives nixpkgs' value,
        # `ci/tests/nesting-threaded.nix`, `nesting-threaded-parity-residue`.)
        # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { x = 1; }; this pins the refusal, not a verdict that it is right.
        test-a-null-rebuild-is-refused-by-name = {
          expr = opt (
            let
              s = np.submodule { options.x = gm.mkOption { type = t.int; }; };
            in
            nixpkgsLib.mkOptionType {
              name = "submodule";
              inherit (s)
                check
                merge
                getSubOptions
                emptyValue
                description
                ;
              getSubModules = null;
              substSubModules = null;
              nestedTypes.elemType = sub;
            }
          ) { x = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h': the option type `submodule' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
          };
        };
        # Condition (2) (M4): `functionTo` folds its element inside the function it returns, where its
        # merge exposes no site, so a nested-tree read there is refused by name; a member that never
        # reads the tree (a string definition) still answers (`nesting-threaded-rehome`).
        test-a-tree-folded-where-the-merge-does-not-expose-it-is-refused-by-name = {
          expr = call (np.functionTo (t.either (tree null) t.str)) (_: {
            a = 1;
          });
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `h[.]<function body>': the option type `functionTo' folds its gen nesting element at a position its own merge does not expose when the option is merged [(]inside a value it returns, such as a function body[)], so that nested tree cannot be threaded into this evaluation[.] Declare the tree at a position the merge returns as a value, or state `declaresNesting = false' on the type and take the stated price: a nested tree it forwards to is then evaluated standalone$";
          };
        };
        # M8: the record's own `check` rides on the threaded fold, and the verdict names the
        # container. Over `attrsWith{placeholder}` the name is `attrsOf', as on the sibling.
        test-a-container-refinement-is-enforced-on-the-threaded-fold = {
          expr = opt (np.addCheck (np.attrsWith {
            elemType = sub;
            placeholder = "host";
          }) (_: false)) { a.x = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `h' is not of type `attrsOf', in `<unknown-file>'$";
          };
        };
        test-a-unique-refinement-is-enforced-on-the-threaded-fold = {
          expr = opt (np.addCheck (np.uniq sub) (_: false)) { x = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `h' is not of type `unique', in `<unknown-file>'$";
          };
        };
        # A rewrite over `unique` whose check reads the tree is evaluated on the value (the tree's
        # `check` is its module-value domain), so a passing one serves.
        test-a-unique-refinement-that-reads-the-tree-is-served = {
          expr =
            (gm.evalModuleTree { } [
              {
                options.h = gm.mkOption { type = np.addCheck (np.uniq (tree null)) (_: true); };
                config.h = {
                  a = 1;
                };
              }
            ]).config.h;
          expected = {
            a = 1;
          };
        };
        # G1: a refinement on the ELEMENT under `unique` leaves a lambda in the compared slot, which is
        # never read as stock (`==` on a lambda is evaluator-dependent), so it is refused, never served.
        test-a-unique-over-a-refined-tree-union-is-refused = {
          expr = opt (np.unique { message = "m"; } (np.addCheck (t.either (tree null) t.str) (_: false))) {
            a = 1;
          };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `h' is not of type `unique', in `<unknown-file>'$";
          };
        };
        # A `coercedTo` over a union holding the tree is served: the union's check reads only the value.
        test-a-coerced-to-over-a-tree-union-is-served = {
          expr =
            (gm.evalModuleTree { } [
              {
                options.h = gm.mkOption { type = np.coercedTo np.bool (_: null) (t.either (tree null) t.str); };
                config.h = {
                  a = 1;
                };
              }
            ]).config.h;
          expected = {
            a = 1;
          };
        };
        # G2: a refinement on the threaded ELEMENT is carried as the engine's threaded site carries it,
        # so `attrsWith{placeholder}` and `attrListOf` refuse exactly as the sibling `attrsOf` does.
        test-an-element-refinement-is-carried-on-a-placeholder-attrs-with = {
          expr = opt (np.attrsWith {
            elemType = np.addCheck sub (_: false);
            placeholder = "host";
          }) { a.x = 1; };
          expectedError = refinedElement;
        };
        test-an-element-refinement-is-carried-on-an-attr-list-of = {
          expr = opt (np.attrListOf (np.addCheck sub (_: false))) { a.x = 1; };
          expectedError = refinedElement;
        };
        test-an-element-refinement-is-carried-on-the-sibling-attrs-of = {
          expr = opt (np.attrsOf (np.addCheck sub (_: false))) { a.x = 1; };
          expectedError = refinedElement;
        };
        test-an-element-refinement-that-reads-the-tree-is-refused-by-name = {
          expr = opt (np.attrsWith {
            elemType = np.addCheck (t.either (tree null) t.str) (_: false);
            placeholder = "host";
          }) { a.x = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `h[.]a' is not of type `${
              nixpkgsLib.escapeRegex (np.either (np.submodule { }) np.str).description
            }', in `<unknown-file>'$";
          };
        };
        test-a-hand-rolled-container-declaring-by-nested-types-is-refused-at-construction = {
          expr = force (
            gm.mkOptionType (
              {
                name = "fwd";
                merge = loc: defs: sub.merge loc defs;
                nestedTypes.elemType = sub;
              }
              // protocol
            )
          );
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `mkOptionType': the option type `fwd' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
          };
        };
        # The payload answers only what a type merges on (the 2026-09-25 ruling), so a record whose
        # payload is its only statement declares nothing; offering a nesting element there is
        # refused by name (OQ1 arm (ii-a)), at construction and at the engine alike.
        test-a-hand-rolled-container-offering-by-payload-is-refused-at-construction = {
          expr = force (
            gm.mkOptionType (
              {
                name = "fwd";
                merge = loc: defs: sub.merge loc defs;
                functor = {
                  name = "fwd";
                  payload.elemType = sub;
                  binOp = _: _: null;
                  type = _: null;
                  wrapped = null;
                };
              }
              // protocol
            )
          );
          expectedError = {
            type = "ThrownError";
            msg = offered atImport "fwd";
          };
        };
        test-a-stock-container-stripped-of-its-nested-types-is-refused-at-the-engine = {
          expr = opt (np.listOf sub // { nestedTypes = { }; }) [ { x = 1; } ];
          expectedError = {
            type = "ThrownError";
            msg = offered atEngine "listOf";
          };
        };
        # The top-level `elemType` is a carrying spelling `statedRoles` reads, so a record stating
        # its element only there declares it.
        test-a-hand-rolled-container-declaring-by-top-level-elemType-is-refused-at-construction = {
          expr = force (
            gm.mkOptionType (
              {
                name = "fwd";
                merge = loc: defs: sub.merge loc defs;
                elemType = sub;
              }
              // protocol
            )
          );
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `mkOptionType': the option type `fwd' declares a gen nesting type as an element [(]its `elemType'[)], ${rule}";
          };
        };
        # OQ2 arm (b): a stock container whose payload offers one element and whose `nestedTypes`
        # states another is refused, never re-homed over either.
        test-a-container-whose-two-elements-disagree-is-refused-at-the-engine = {
          expr = opt (np.listOf np.str // { nestedTypes.elemType = sub; }) [ "a" ];
          expectedError = {
            type = "ThrownError";
            msg = disagrees "listOf" "element";
          };
        };
        test-a-union-whose-two-member-lists-disagree-is-refused-at-the-engine = {
          expr = opt (
            np.either np.int np.str
            // {
              nestedTypes = {
                left = sub;
                right = np.str;
              };
            }
          ) "a";
          expectedError = {
            type = "ThrownError";
            msg = disagrees "either" "members";
          };
        };
        # A tree is compared as every type is, and a disagreement over it is this refusal: a tree
        # stated over another element offered, and two trees constructed apart.
        test-a-container-stating-a-tree-and-offering-another-element-is-refused-at-the-engine = {
          expr = opt (np.listOf np.str // { nestedTypes.elemType = tree 1; }) [ "a" ];
          expectedError = {
            type = "ThrownError";
            msg = disagrees "listOf" "element";
          };
        };
        # The guard is symmetric: a tree OFFERED against another element stated is refused by name
        # too, and does not fall back to comparing the tree's `check` (M0 gate C2).
        test-a-container-offering-a-tree-and-stating-another-element-is-refused-at-the-engine = {
          expr = opt (np.listOf (tree 1) // { nestedTypes.elemType = np.str; }) [ { } ];
          expectedError = {
            type = "ThrownError";
            msg = disagrees "listOf" "element";
          };
        };
        test-two-constructions-of-a-tree-disagree-by-name = {
          expr = opt (np.listOf (tree 1) // { nestedTypes.elemType = tree 2; }) [ { } ];
          expectedError = {
            type = "ThrownError";
            msg = disagrees "listOf" "element";
          };
        };
        # The disagreement is judged whether or not the record would be re-homed: a container over
        # no nesting element whose two statements differ is refused with the same reason.
        test-a-non-nesting-container-whose-two-elements-disagree-is-refused-at-the-engine = {
          expr = opt (np.listOf np.str // { nestedTypes.elemType = np.int; }) [ "a" ];
          expectedError = {
            type = "ThrownError";
            msg = disagrees "listOf" "element";
          };
        };
        # Two separate constructions of a self-referential type are two elements: compared by their
        # `check` and `merge` closures, never whole, the disagreement is the named refusal and not an
        # uncatchable recursion through `description`.
        test-two-constructions-of-a-self-referential-element-disagree-by-name = {
          expr = opt (np.listOf (json 1) // { nestedTypes.elemType = json 2; }) [ "x" ];
          expectedError = {
            type = "ThrownError";
            msg = disagrees "listOf" "element";
          };
        };
        test-two-constructions-of-a-self-referential-member-disagree-by-name = {
          expr = opt (
            np.either (json 1) np.str
            // {
              nestedTypes = {
                left = json 2;
                right = np.str;
              };
            }
          ) "x";
          expectedError = {
            type = "ThrownError";
            msg = disagrees "either" "members";
          };
        };
        # The payload-side element is not compared whole, so a `type` it carries is never read.
        test-a-payload-element-s-type-is-not-read-to-judge-a-disagreement = {
          expr = opt (
            np.listOf (np.str // { type = throw "gen-merge test: the payload element's type was read"; })
            // {
              nestedTypes.elemType = np.int;
            }
          ) [ "a" ];
          expectedError = {
            type = "ThrownError";
            msg = disagrees "listOf" "element";
          };
        };
        test-an-unmarked-self-referential-element-is-refused-at-the-engine = {
          expr = opt (np.uniq valueType) "x";
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: cannot decide whether the option type `unique' declares a gen nesting type as an element: its type structure nests deeper than the walk's fuel [(]32[)], as a self-referential element does[.] Wrap the element in a recognised container [(]attrsOf, lazyAttrsOf, listOf, nullOr, either, oneOf[)], declare no gen nesting element, or state the answer with `declaresNesting = false' on the type$";
          };
        };
        test-a-lax-tree-inside-a-submodule-refuses-its-finding-as-today = {
          expr =
            (gm.evalModuleTree { } [
              {
                options.s = gm.mkOption {
                  type = t.submodule {
                    options.t = gm.mkOption {
                      type =
                        (gm.evalModuleTree { check = false; } [ { options.x = gm.mkOption { type = t.int; }; } ]).type;
                    };
                  };
                };
                config.s.t = {
                  x = 1;
                  bogus = 2;
                };
              }
            ]).config.s.t.x;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `s[.]t[.]bogus' is not declared by the nested tree that owns it$";
          };
        };
        # An identity override nixpkgs' mount keeps threads, so its definitions are built
        # by the foreign merge and a `declAt` read is refused BY NAME, never served empty (a
        # stated price). The served value and the stock control are `ci/tests/nesting-threaded.nix`.
        test-an-identity-override-nixpkgs-mount-keeps-refuses-its-addresses-by-name = {
          expr =
            let
              ids =
                a:
                a
                // {
                  merge = loc: defs: a.merge loc defs;
                  substSubModules = m: ids (a.substSubModules m);
                };
              s0 = t.submodule {
                options.x = gm.mkOption { type = t.int; };
                options.seen = gm.mkOption {
                  type = t.listOf t.anything;
                  default = [ ];
                };
              };
              recording = t.defineType (
                s0
                // {
                  nests = s0.nests // {
                    entry = d: {
                      imports = [ (s0.nests.entry { inherit (d) file value; }) ];
                      config.seen = [ (d.declAt or null) ];
                    };
                    declAt = true;
                  };
                }
              );
            in
            opt (ids (np.attrsOf recording)) { k.x = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `declAt': option `h': the definition at `h[.]k' was built by the foreign merge of `attrsOf', which hands each definition only `[{] file; value; [}]' and states no declaring position, so it has no declaration address$";
          };
        };
      };

    flake.testsError.nesting-keys = {
      # A container record copied to state a nested tree's `nests` is keyed by the
      # walk as a nested tree, while its fold is still a container's. The fold refuses by name rather than
      # read a container's value off a tree's record. (A RENAME reads as its fold: `name-tested-carriage`.)
      test-a-container-the-walk-keyed-as-a-tree-is-refused-by-name = {
        expr =
          force
            (gm.evalModuleTree { } [
              {
                options.o = gm.mkOption {
                  type =
                    t.lazyAttrsOf (
                      t.attrsOf (t.submodule { options.x = gm.mkOption { type = t.int; }; })
                      // {
                        inherit (t.submodule { options.x = gm.mkOption { type = t.int; }; }) nests;
                      }
                    )
                    // {
                      name = "overRoot";
                    };
                };
              }
              {
                config.o = {
                  foo.k.x = 1;
                  bar.k.x = 2;
                };
              }
            ]).config.o.foo.k.x;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree': option `o[.]foo': its type `attrsOf' folds as a container, but the key walk keyed this position as a nested tree, so the two read the type's structure differently; a type record copied with `//' to state a nested tree [(]`nests'[)] over a container's fold reads as a nested tree to the walk[.] Build the type through the constructor of the fold it states$";
        };
      };
      # A consumer's stepped container whose fold narrows the site its
      # element's accessor forwards to `child` (here to the position alone) leaves the accessor unable
      # to state what the walk minted. The element's fold refuses by name rather than read the
      # answer's wrong kind, which would abort uncatchably.
      test-a-consumer-accessor-narrowing-the-site-is-refused-by-name =
        let
          narrowing =
            elemType:
            let
              split =
                _loc: defs:
                map (k: {
                  step = [ k ];
                  loc = [ k ];
                  defs = builtins.concatMap (
                    d:
                    nixpkgsLib.optional (d.value ? ${k}) {
                      inherit (d) file;
                      value = d.value.${k};
                    }
                  ) defs;
                  type = elemType;
                }) (builtins.attrNames (builtins.foldl' (acc: d: acc // d.value) { } defs));
              foldWith =
                foldElement: loc: defs:
                builtins.listToAttrs (
                  map (e: {
                    name = builtins.head e.step;
                    value = foldElement e;
                  }) (split loc defs)
                );
            in
            t.defineType {
              name = "narrowing";
              inherit elemType split;
              carries.element = elemType;
              recarry = c: narrowing c.element;
              substructure = {
                declares = prefix: elemType.getSubOptions (prefix ++ [ "<name>" ]);
                modules = elemType.getSubModules or null;
                rebuild =
                  m: narrowing (if elemType ? substSubModules then elemType.substSubModules m else elemType);
              };
              mergeDefs = {
                __functor = _: foldWith (e: gm.mergeDefs e.loc e.type e.defs);
                threaded =
                  ev:
                  foldWith (
                    e:
                    gm.mergeDefs e.loc (
                      e.type
                      // {
                        mergeDefs = e.type.mergeDefs.threaded (
                          ev
                          // {
                            position = ev.position ++ e.step;
                            child = site: ev.child { inherit (site) position; };
                          }
                        );
                      }
                    ) e.defs
                  );
              };
            };
        in
        {
          expr =
            force
              (gm.evalModuleTree { } [
                {
                  options.o = gm.mkOption {
                    type = narrowing (t.attrsOf (t.submodule { options.x = gm.mkOption { type = t.int; }; }));
                  };
                }
                { config.o.foo.k.x = 1; }
              ]).config.o.foo.k.x;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree': option `foo': its type `attrsOf' folds as a container, but the evaluation accessor its fold was handed does not state what the key walk minted here: a container's threaded fold above it rebuilt or narrowed the site its accessor's `child' receives[.] Extend the accessor it was handed [(]`ev // [{] position = …; [}]`[)] and pass `child' its site whole$";
          };
        };
      # The guard arm: the child of an undefined, default-less union with a nesting
      # member refuses as a candidate, never with the merge record's "used but not defined", which
      # reading the fold's `typeDefs` off that record unguarded raises.
      test-an-undefined-union-childs-read-refuses-as-a-candidate = {
        expr =
          let
            r = genMergeCore.evalModuleTreeExposed {
              modules = [
                {
                  options.o = gm.mkOption {
                    type = t.either (t.submodule { options.x = gm.mkOption { type = t.int; }; }) t.str;
                  };
                }
              ];
            };
          in
          force
            (r._evaluation.get (genScope.mintNtaId {
              host = "module-tree";
              name = "nested";
              group = "[\"o\"]";
              key = "[]";
            }) "result").config;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree': option `o': the fold of the tree holding it did not select a nested tree at this position [(]it folds as `string'[)], so this nested tree is a candidate and is never evaluated$";
        };
      };
    };

    # A foreign chain keyed by its stated step (a lazy `attrsWith` under `uniq`)
    # whose merge was overridden so that a key read holds no element of its own is refused by name
    # at the key read, naming the stated step and the override.
    flake.testsError.nesting-keys-foreign-chain =
      let
        np = nixpkgsLib.types;
        sub = t.submodule { options.x = gm.mkOption { type = t.int; }; };
        reshaped =
          g:
          let
            a = np.attrsWith {
              elemType = t.attrsOf sub;
              lazy = true;
              placeholder = "p";
            };
          in
          np.uniq (
            a
            // {
              merge = loc: defs: g (a.merge loc defs);
              substSubModules =
                m:
                let
                  r = a.substSubModules m;
                in
                r // { merge = loc: defs: g (r.merge loc defs); };
            }
          );
        cfgOf =
          g:
          (gm.evalModuleTree { } [
            { options.o = gm.mkOption { type = reshaped g; }; }
            {
              config.o = {
                foo.k.x = 1;
                bar.k.x = 2;
              };
            }
          ]).config.o;
        refusal = at: {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `o[.]${at}': the option type `unique' states [(]its functors[)] that its gen element sits one key below it, under a lazy `attrsWith', and its merge did not fold that key's own element there: the merge was overridden, so the functor misstates it, and this tree cannot be keyed where it is read[.] Declare the element under a container whose merge is its constructor's, or state `declaresNesting = false' on the type and take the stated price: a nested tree it forwards to is then evaluated standalone$";
        };
      in
      {
        test-a-merge-folding-one-key-deeper-is-refused-at-the-key-read = {
          expr =
            force
              (cfgOf (r: {
                wrap = r;
              })).wrap.foo.k.x;
          expectedError = refusal "wrap";
        };
      };

    # A foreign chain with a second step below its lazy `attrsWith` refuses by the
    # level that holds the element. A `functionTo` below the lazy step folds its gen element inside
    # a function body that no level's split exposes, so it is refused as unexposed, as at the
    # option's own level. A merge that folds another key's tree at a node's key serves nixpkgs' value
    # (`tests.nesting-keys-foreign-chain-nested`).
    flake.testsError.nesting-keys-foreign-chain-nested =
      let
        np = nixpkgsLib.types;
        sub = t.submodule {
          options.a = gm.mkOption {
            type = t.int;
            default = 0;
          };
        };
        cfgOf =
          type: m:
          (gm.evalModuleTree { } [
            { options.s = gm.mkOption { inherit type; }; }
            m
          ]).config.s;
      in
      {
        test-a-functionTo-below-a-lazy-step-is-refused-as-unexposed = {
          expr =
            force
              (
                ((cfgOf (np.uniq (np.lazyAttrsOf (np.functionTo (t.attrsOf sub))))) {
                  s.foo = _: { k.a = 1; };
                }).foo
                  null
              ).k.a;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `s[.]foo[.]<function body>': the option type `unique' folds its gen nesting element at a position its own merge does not expose when the option is merged [(]inside a value it returns, such as a function body[)], so that nested tree cannot be threaded into this evaluation[.] Declare the tree at a position the merge returns as a value, or state `declaresNesting = false' on the type and take the stated price: a nested tree it forwards to is then evaluated standalone$";
          };
        };
        # Below `nullOr`, the lazy step is a level, and a `functionTo` below it with a
        # key-dependent sibling is refused as unexposed, as with no `nullOr` between them
        test-a-functionTo-below-a-lazy-step-under-nullOr-is-refused-as-unexposed = {
          expr =
            force
              (
                ((cfgOf (np.uniq (np.nullOr (np.lazyAttrsOf (np.functionTo (t.attrsOf sub)))))) (
                  { config, ... }:
                  {
                    s.foo = _: { k.a = 1; };
                    s.bar = if (config.s.foo null).k.a == 1 then (_: { k.a = 2; }) else (_: { });
                  }
                )).foo
                  null
              ).k.a;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `s[.]foo[.]<function body>': the option type `unique' folds its gen nesting element at a position its own merge does not expose when the option is merged [(]inside a value it returns, such as a function body[)], so that nested tree cannot be threaded into this evaluation[.] Declare the tree at a position the merge returns as a value, or state `declaresNesting = false' on the type and take the stated price: a nested tree it forwards to is then evaluated standalone$";
          };
        };
      };

    # The reads of a foreign chain below a node whose merge reshapes what each key
    # holds (`tests/_fixtures/foreign-chain-reshaped.nix`) that do not serve. A merge that decides
    # placement on its elements' values, read where the capture fold placed another element at the
    # key read, refuses the element its real fold reached, at that element's own loc (`vals`);
    # below a node holding a list, the element it read, whose own position the
    # capture gave another key's element, at that position (`own`). The rest do not serve, each an
    # open defect where nixpkgs serves (parity-defect rule 1): the
    # one-step level's refusals; a list the listOf level does not reach, which aborts
    # (`listLazyMkX`); a merge reading a field of an element's value that the capture fold's site
    # records lack, which aborts uncatchably (`mapVal*`, `filtVal*`); and the same merge reading the
    # field with a default, whose capture drops the element: not a moved read, so its refusal
    # (`other`) names an unexposed position.
    flake.testsError.nesting-keys-foreign-chain-reshaped =
      let
        fx = import ./tests/_fixtures/foreign-chain-reshaped.nix { inherit gm nixpkgsLib; };
        head = at: "^gen-merge: `evalModuleTree' at option `${at}': the option type `unique' ";
        one = at: {
          type = "ThrownError";
          msg = "${head at}states [(]its functors[)] that its gen element sits one key below it, under a lazy `attrsWith', and its merge did not fold that key's own element there";
        };
        other = at: {
          type = "ThrownError";
          msg = "${head at}folds its gen nesting element at a position its own merge does not expose";
        };
        vals = at: {
          type = "ThrownError";
          msg = "${head at}reads its elements' values in its merge, and over this evaluation's values it reached this element, placed at the key read or read while deciding placement, where the same merge over the definitions' sites holds another element at the key read, so no nested tree of this evaluation is this element's[.] Declare a merge whose placement does not read its elements' values";
        };
        own = at: {
          type = "ThrownError";
          msg = "${head at}reads its elements' values in its merge, and the same merge over the definitions' sites put another element at this element's own position, so no nested tree of this evaluation is this element's there[.] Declare a merge whose placement does not read its elements' values";
        };
        evalError = msg: {
          type = "EvalError";
          inherit msg;
        };
      in
      nixpkgsLib.mapAttrs'
        (
          n: expectedError:
          nixpkgsLib.nameValuePair "test-${n}" {
            expr = force (fx.readOf fx.cells.${n});
            inherit expectedError;
          }
        )
        {
          listLazyMkX = evalError "infinite recursion encountered";
          filtValTop = evalError "attribute 'k' missing";
          filtValNames = evalError "attribute 'k' missing";
          filtValLeaf = evalError "attribute 'k' missing";
          filtValOrTop = one "s[.]bar[.]j";
          filtValOrNames = one "s[.]bar[.]j";
          filtValOrLeaf = one "s[.]bar[.]j";
          mapValNames = evalError "attribute 'k' missing";
          mapValHas = evalError "attribute 'k' missing";
          mapValLeaf = evalError "attribute 'k' missing";
          mapValOrNames = other "s[.]foo[.]j";
          mapValOrLeaf = other "s[.]foo[.]j";
          mapValLLen = evalError "attribute 'k' missing";
          mapValLBarLen = evalError "attribute 'k' missing";
          mapValL0 = evalError "attribute 'k' missing";
          mapValNNull = evalError "attribute 'k' missing";
          mapValNNames = evalError "attribute 'k' missing";
          mapValNLeaf = evalError "attribute 'k' missing";
          valSwapLeaf = vals "s[.]foo[.]j";
          valSwapBar = vals "s[.]bar[.]j";
          # the element read to decide the placement is refused where it is read, at its own loc
          valOrSwapLeaf = vals "s[.]foo[.]j";
          valOrSwapBar = vals "s[.]bar[.]j";
          valOrBazBar = vals "s[.]baz[.]j";
          valOrBazFoo = vals "s[.]baz[.]j";
          valOrRotBar = vals "s[.]foo[.]j";
          # a node holding a list: the element read to decide is refused at its own position
          valHasLBar = own "s[.]bar[.]\"\\[definition 1-entry 1\\]\"";
          valHasLFoo = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"";
          valOrLBar = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"";
          valOrLFoo = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"";
          valOrLjBar = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"[.]j";
          valOrLjFoo = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"[.]j";
          valOrLLBar = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"[.]\"\\[definition 1-entry 1\\]\"";
          valOrLLFoo = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"[.]\"\\[definition 1-entry 1\\]\"";
          filtLLen = other "s[.]foo[.]\"\\[definition 1-entry 1\\]\"";
          filtL0 = other "s[.]foo[.]\"\\[definition 1-entry 1\\]\"";
          filtLBarLen = other "s[.]bar[.]\"\\[definition 1-entry 1\\]\"";
          stockLmkX = evalError "infinite recursion encountered";
        };

    # Placement: the refusals a nested tree's placement adds, each anchored
    # `^…$`. `ci/tests/nesting-placement.nix` pins that each is catchable where it fires.
    flake.testsError.nesting-placement =
      let
        sub = t.submodule { options.x = gm.mkOption { type = t.int; }; };
        host =
          type: defs:
          [
            { options.o = gm.mkOption { inherit type; }; }
          ]
          ++ map (d: { config.o = d; }) defs;
        tree = (gm.evalModuleTree { } [ { options.x = gm.mkOption { type = t.int; }; } ]).type;
        laxTree =
          (gm.evalModuleTree { check = false; } [ { options.x = gm.mkOption { type = t.int; }; } ]).type;
        recsub = t.submodule {
          options.x = gm.mkOption { type = recsub; };
          options.v = gm.mkOption {
            type = t.int;
            default = 7;
          };
        };
        down = d: v: if d == 0 then v else down (d - 1) v.x;
        # A consumer's stepped container holding itself at the key `a` (`stepRoot`'s shape,
        # `ci/tests/nesting-keys.nix`). `minting`: the split states `a` with no definition there, so
        # a container node mints a container node over an empty seed with no tree between; else it
        # keys `a` from the definitions only. `recCOf true` hands an undefined `a` to its own threaded
        # fold rather than to `gm.mergeDefs`.
        recC = recCOf false;
        recCOf =
          servesEmpty: minting:
          let
            self = t.defineType {
              name = "recC";
              elemType = self;
              carries.element = self;
              recarry = _: self;
              substructure = {
                declares = _: { };
                modules = null;
                rebuild = _: self;
              };
              inherit split;
              mergeDefs = {
                __functor = _: foldWith (e: gm.mergeDefs e.loc e.type e.defs);
                threaded =
                  ev:
                  foldWith (
                    e:
                    let
                      at = ev // {
                        position = ev.position ++ e.step;
                      };
                    in
                    if servesEmpty && e.defs == [ ] then
                      e.type.mergeDefs.threaded at e.loc [ ]
                    else
                      gm.mergeDefs e.loc (e.type // { mergeDefs = e.type.mergeDefs.threaded at; }) e.defs
                  );
              };
            };
            split =
              loc: defs:
              let
                ds = builtins.concatMap (
                  d:
                  if builtins.isAttrs d.value && d.value ? a then
                    [
                      {
                        inherit (d) file;
                        value = d.value.a;
                      }
                    ]
                  else
                    [ ]
                ) defs;
              in
              if minting || ds != [ ] then
                [
                  {
                    step = [ "a" ];
                    loc = loc ++ [ "a" ];
                    defs = ds;
                    type = self;
                  }
                ]
              else
                [ ];
            foldWith =
              foldElement: loc: defs:
              builtins.listToAttrs (
                map (e: {
                  name = builtins.head e.step;
                  value = foldElement e;
                }) (split loc defs)
              );
          in
          self;
        # `n` levels of `a` over an empty leaf
        nestA = n: if n == 0 then { } else { a = nestA (n - 1); };
        enumerate =
          type: defs:
          builtins.length
            (genMergeCore.evalModuleTreeExposed { modules = host type defs; })._evaluation.allNodeIds;
        called =
          type: field: loc:
          "^gen-merge: `${type}'${
            if loc == null then "" else " at option `${loc}'"
          }: its called `${field}' does not evaluate the nested tree: a nested tree is a child of the one evaluation that holds it [(]`evalModuleTree'[)], read through its fold's threaded sibling, and no second evaluation is made for it$";
      in
      {
        # U2-l: a candidate's `result`, read by its identifier.
        test-a-candidates-result-names-the-door-and-its-loc = {
          expr =
            let
              r = genMergeCore.evalModuleTreeExposed {
                modules = host (t.lazyAttrsOf (t.either sub t.str)) [ { foo = "s"; } ];
              };
            in
            force
              (r._evaluation.get (genScope.mintNtaId {
                host = "module-tree";
                name = "nested";
                group = "[\"o\"]";
                key = "[\"foo\"]";
              }) "result").config;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree': option `o[.]foo': the fold of the tree holding it did not select a nested tree at this position [(]it folds as `string'[)], so this nested tree is a candidate and is never evaluated$";
          };
        };
        # U2-s: growth over empty seeds past the fuel.
        test-growth-over-empty-seeds-names-the-fuel-and-the-remedy = {
          expr = force (down 32 (gm.evalModuleTree { } (host recsub [ ])).config.o);
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree': option `x' holds a nested tree with no definition inside 32 enclosing nested trees that have none either: a nesting type that holds itself grows undefined trees without end, and the walk refuses past its fuel of 32 rather than hang[.] Define the position, or reach the recursion through a container whose keys are data [(]`attrsOf', `listOf'[)]$";
          };
        };
        # The same growth through container nodes alone: a container node minting a
        # container node over an empty seed, with no tree between, is refused by the same name. `recC`
        # is a container node only while `canNest` answers `true` at its fuel's exhaustion;
        # a move of that answer reds these cells.
        test-container-growth-over-empty-seeds-names-the-fuel = {
          expr = enumerate (recC true) [ ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree': option `o([.]a){33}' holds a container node with no definition inside 32 enclosing container nodes that have none either: a container type that holds itself grows undefined container nodes without end, and the walk refuses past its fuel of 32 rather than hang[.] Define the position, or reach the recursion through a container whose keys are data [(]`attrsOf', `listOf'[)]$";
          };
        };
        test-container-growth-over-empty-seeds-refuses-catchably = {
          expr = (builtins.tryEval (enumerate (recC true) [ ])).success;
          expected = false;
        };
        # THE READ PLANE: a read through the fold does not descend undefined container nodes, so the
        # fuel prices enumeration alone here. A container node's value over no definitions is its
        # type's empty value or this refusal, never a fold, so even a fold that hands its undefined
        # element to the element's own fold (`recCOf true`) stops at the first undefined level.
        test-a-container-read-stops-at-the-first-undefined-node = {
          expr = builtins.attrNames (gm.evalModuleTree { } (host (recCOf true true) [ { } ])).config.o.a;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `o[.]a' has no definitions after priority resolution$";
          };
        };
        # A definition resets the run: over a chain defined 34 deep, the type-driven growth is refused
        # 33 levels past the last definition, never at the fuel's depth.
        test-container-growth-counts-from-the-last-definition = {
          expr = enumerate (recC true) [ (nestA 34) ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree': option `o([.]a){67}' holds a container node with no definition inside 32 enclosing container nodes that have none either: .* rather than hang[.] .*$";
          };
        };
        # The control: the same container keyed from its definitions enumerates, defined and not, and
        # a defined chain deeper than the fuel is never refused.
        test-a-self-holding-container-keyed-by-data-enumerates = {
          expr = {
            undefined = (builtins.tryEval (enumerate (recC false) [ ])).success;
            defined = (builtins.tryEval (enumerate (recC false) [ { a.a = { }; } ])).success;
            deep = (builtins.tryEval (enumerate (recC false) [ (nestA 34) ])).success;
          };
          expected = {
            undefined = true;
            defined = true;
            deep = true;
          };
        };
        # Item 1: a nesting type's called fold refuses.
        test-a-submodules-called-fold-refuses = {
          expr = force (
            gm.mergeDefs [ "o" ] sub [
              {
                file = "/f";
                value.x = 1;
              }
            ]
          );
          expectedError = {
            type = "ThrownError";
            msg = called "submodule" "mergeDefs" "o";
          };
        };
        # A free-standing type's empty value is not refused: no gen evaluation holds it, so it is the
        # bridge's one root evaluation, nixpkgs' `base.config`.
        test-a-submodules-called-empty-value-is-nixpkgs-base-config =
          let
            m = {
              options.x = gm.mkOption {
                type = t.int;
                default = 1;
              };
            };
            nm = {
              options.x = nixpkgsLib.mkOption {
                type = nixpkgsLib.types.int;
                default = 1;
              };
            };
            served = v: builtins.deepSeq v (removeAttrs v [ "_module" ]);
          in
          {
            expr = served (t.submodule m).whenEmpty.value;
            expected = served (nixpkgsLib.types.submoduleWith { modules = [ nm ]; }).emptyValue.value;
          };
        test-the-tree-records-called-fold-refuses = {
          expr = force (
            gm.mergeDefs [ "o" ] tree [
              {
                file = "/f";
                value.x = 1;
              }
            ]
          );
          expectedError = {
            type = "ThrownError";
            msg = called "submodule" "mergeDefs" "o";
          };
        };
        # An evaluation's own type's empty value is not refused either: it is that evaluation's on-demand
        # `type` child, its module set over no definitions, nixpkgs' `base.config`.
        test-the-tree-records-called-empty-value-is-nixpkgs-base-config =
          let
            m = {
              options.x = gm.mkOption {
                type = t.int;
                default = 1;
              };
            };
            nm = {
              options.x = nixpkgsLib.mkOption {
                type = nixpkgsLib.types.int;
                default = 1;
              };
            };
            served = v: builtins.deepSeq v (removeAttrs v [ "_module" ]);
          in
          {
            expr = served (gm.evalModuleTree { } [ m ]).type.whenEmpty.value;
            expected = served (nixpkgsLib.evalModules { modules = [ nm ]; }).type.emptyValue.value;
          };
        # U2-o's `submodule` row (v7, gate v1 K2): a lax tree inside a `submodule` evaluates in the
        # submodule's called mode, `{ true; false; }`, so the finding is today's, byte for byte. The
        # `$` is load-bearing: v6's mode gives a message carrying this one as its prefix.
        test-a-lax-tree-inside-a-submodule-refuses-with-todays-message = {
          expr =
            force
              (gm.evalModuleTree { } [
                {
                  options.s = gm.mkOption {
                    type = t.submodule { options.t = gm.mkOption { type = laxTree; }; };
                  };
                }
                {
                  _file = "/r1";
                  config.s.t = {
                    x = 1;
                    bogus = 2;
                  };
                }
              ]).config.s.t;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `s[.]t[.]bogus' is not declared by the nested tree that owns it$";
          };
        };
      };

    # A CHECK A FOREIGN WRAPPER STATES OVER A GEN RECORD (`../tests/check-carriage.nix`
    # holds the values). Carried, its refusal is the checked fold's, naming the option and the file.
    # Over a member holding the nested tree the rewritten check is evaluated too (the tree's `check`
    # is its module-value domain), so a failing one refuses as the checked fold and a passing one serves.
    flake.testsError.check-carriage =
      let
        np = nixpkgsLib.types;
        no = _: false;
        tree =
          (gm.evalModuleTree { } [
            {
              options.a = gm.mkOption {
                type = t.int;
                default = 0;
              };
            }
          ]).type;
        sub = t.submodule { options.a = gm.mkOption { type = t.int; }; };
        opt =
          T: V:
          realize {
            modules = [
              { options.s = gm.mkOption { type = T; }; }
              {
                _file = "def.nix";
                s = V;
              }
            ];
          };
        # The type is named by nixpkgs' phrase for the same construction over nixpkgs' own types.
        npSub = np.submodule { options.a = nixpkgsLib.mkOption { type = np.int; }; };
        phrase = ref: nixpkgsLib.escapeRegex ref.description;
        carriedAt = loc: ref: {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `${loc}' is not of type `${phrase ref}', in `def[.]nix'$";
        };
        carried = carriedAt "s";
        adHoc = T: T // { check = v: T.check v && v != { a = 7; } && v != 7; };
        hosted = T: V: opt (np.submodule { options.y = nixpkgsLib.mkOption { type = T; }; }) { y = V; };
        adHocAt = loc: ref: {
          type = "ThrownError";
          msg = "^gen-merge: the option `${loc}' has a type `${phrase ref}' that uses an ad-hoc `type // [{] check = [.][.][.]; [}]' override, which the v2 merge protocol refuses; state the check with `addCheck' instead$";
        };
        oneOfSub = np.oneOf [
          sub
          np.str
          np.int
        ];
        oneOfNpSub = np.oneOf [
          npSub
          np.str
          np.int
        ];
        owedCopy = np.attrsOf np.int // {
          verify = v: if v ? a && v.a == 7 then "rejected by the copy" else null;
        };
      in
      {
        test-a-rewritten-leaf-check-refuses-as-the-checked-fold = {
          expr = opt (np.addCheck t.int no) 5;
          expectedError = carried (np.addCheck np.int no);
        };
        # A `//` copy's `verify` under a foreign container whose functor rebuilds no element:
        # `coercedTo` over a `listOf` holding the copy is refused whole, naming the door, the option and the
        # way out, before any definition is read.
        test-a-verify-copy-no-rebuild-carries-is-refused-by-name = {
          expr =
            let
              E = t.enum "e" [
                "a"
                "b"
              ];
            in
            opt (np.coercedTo np.bool (_: [ "b" ]) (
              np.listOf (E // { verify = v: if v == "a" then "rejected by the copy" else E.verify v; })
            )) [ "b" ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `s': the option type `coercedTo' holds a `//' copy whose `verify' its fold cannot read [(]it reads the copy's `check', its base's[)], and its functor rebuilds no element to carry it[.] Complete the copy with `types[.]defineType', which publishes its `verify' as its `check'$";
          };
        };
        # Re-homed, the refusal is the gen `listOf`'s, so its phrase is `listOf`'s, not the wrapper's.
        test-a-re-homed-non-empty-list-refuses-as-the-checked-fold = {
          expr = opt (np.nonEmptyListOf sub) [ ];
          expectedError = carried (np.listOf npSub);
        };
        test-a-rewritten-check-over-a-union-holding-the-tree-refuses-as-the-checked-fold = {
          expr = opt (np.addCheck (t.either tree t.str) no) { a = 5; };
          expectedError = carried (np.either npSub np.str);
        };
        test-a-passing-rewritten-check-over-a-union-holding-the-tree-is-served = {
          expr =
            (cfg {
              modules = [
                { options.s = gm.mkOption { type = np.addCheck (t.either tree t.str) (_: true); }; }
                {
                  s = {
                    a = 5;
                  };
                }
              ];
            }).s;
          expected = {
            a = 5;
          };
        };
        test-a-rewritten-check-over-a-nullable-tree-refuses-as-the-checked-fold = {
          expr = opt (np.addCheck (t.nullOr tree) no) { a = 5; };
          expectedError = carried (np.nullOr npSub);
        };
        # The element's segment is nixpkgs `listOf`'s, quoted as nixpkgs' `showOption` quotes it.
        test-a-rewritten-check-over-a-union-member-holding-the-tree-refuses-as-the-checked-fold = {
          expr = opt (t.listOf (np.addCheck (t.either tree t.str) no)) [ { a = 5; } ];
          expectedError = {
            type = "ThrownError";
            msg = ''^gen-merge: a definition for option `s[.]"\[definition 1-entry 1\]"' is not of type `${phrase (np.either npSub np.str)}', in `def[.]nix'$'';
          };
        };
        # An ad-hoc `// { check }` over a stock `either`/`oneOf` holding a gen nesting element states no
        # module set, so re-homed as gen's own union it is refused by name, as nixpkgs refuses it: at the
        # root, under a gen container and under a re-homed nixpkgs one.
        test-an-ad-hoc-check-over-a-re-homed-either-refuses-what-it-rejects = {
          expr = opt (adHoc (np.either sub np.str)) { a = 7; };
          expectedError = adHocAt "s" (np.either npSub np.str);
        };
        test-an-ad-hoc-check-over-a-re-homed-oneOf-refuses-what-it-rejects = {
          expr = opt (adHoc oneOfSub) { a = 7; };
          expectedError = adHocAt "s" oneOfNpSub;
        };
        test-an-ad-hoc-check-over-a-re-homed-either-under-a-gen-container-refuses-what-it-rejects = {
          expr = opt (t.attrsOf (adHoc (np.either sub np.str))) { k.a = 7; };
          expectedError = adHocAt "s[.]k" (np.either npSub np.str);
        };
        test-an-ad-hoc-check-over-a-re-homed-oneOf-under-a-gen-container-refuses-what-it-rejects = {
          expr = opt (t.attrsOf (adHoc oneOfSub)) { k.a = 7; };
          expectedError = adHocAt "s[.]k" oneOfNpSub;
        };
        test-an-ad-hoc-check-over-a-re-homed-either-under-a-nixpkgs-list-refuses-what-it-rejects = {
          expr = opt (np.listOf (adHoc (np.either sub np.str))) [ { a = 7; } ];
          expectedError = adHocAt ''s[.]"\[definition 1-entry 1\]"'' (np.either npSub np.str);
        };
        test-an-ad-hoc-check-over-a-re-homed-oneOf-under-a-nixpkgs-list-refuses-what-it-rejects = {
          expr = opt (np.listOf (adHoc oneOfSub)) [ { a = 7; } ];
          expectedError = adHocAt ''s[.]"\[definition 1-entry 1\]"'' oneOfNpSub;
        };
        # The override on a gen union declared once is refused by name on its own route (the threaded fold
        # of a nesting union), what it admits too; so is one over leaves, and over any gen v2 type.
        test-an-ad-hoc-check-over-a-gen-either-of-a-submodule-refuses-what-it-admits = {
          expr = opt (adHoc (t.either sub t.str)) { a = 1; };
          expectedError = adHocAt "s" (np.either npSub np.str);
        };
        test-an-ad-hoc-check-over-a-gen-either-of-leaves-refuses-what-it-admits = {
          expr = opt (adHoc (t.either t.int t.str)) 1;
          expectedError = adHocAt "s" (np.either np.int np.str);
        };
        test-an-ad-hoc-check-over-a-gen-nullOr-refuses-what-it-admits = {
          expr = opt (adHoc (t.nullOr t.int)) 1;
          expectedError = adHocAt "s" (np.nullOr np.int);
        };
        # A `//` copy's `verify` inside a nixpkgs submodule is refused with gen's own message for the
        # copy declared bare, at the nested option's path: the copy's own `verify` text.
        test-a-verify-copy-inside-a-nixpkgs-submodule-is-refused-as-the-copy-bare = {
          expr = opt (np.submodule {
            options.y = nixpkgsLib.mkOption {
              type = t.int // {
                verify = v: if v == 7 then "rejected by the copy" else null;
              };
            };
          }) { y = 7; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `s[.]y' is not of the expected type: rejected by the copy$";
          };
        };
        # The same over a gen container: the copy's own `verify` text, at the nested option's path.
        test-a-verify-copy-over-a-gen-container-inside-a-nixpkgs-submodule-is-refused-as-the-copy-bare = {
          expr = opt (np.submodule {
            options.y = nixpkgsLib.mkOption {
              type = t.listOf t.int // {
                verify = v: if v == [ 7 ] then "rejected by the copy" else null;
              };
            };
          }) { y = [ 7 ]; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `s[.]y' is not of the expected type: rejected by the copy$";
          };
        };
        # An ad-hoc `// { check }` on a stock submodule's own option is judged as gen's root judges the same
        # declared type: refused by name, the admitted value too. The frontier
        # refold reads no option-level `check`, so the override is read before it.
        test-an-ad-hoc-check-over-a-nixpkgs-either-in-a-stock-host-is-refused-by-name = {
          expr = hosted (adHoc (np.either npSub np.str)) { a = 7; };
          expectedError = adHocAt "s[.]y" (np.either npSub np.str);
        };
        test-an-ad-hoc-check-over-a-nixpkgs-either-in-a-stock-host-refuses-what-it-admits = {
          expr = hosted (adHoc (np.either npSub np.str)) { a = 1; };
          expectedError = adHocAt "s[.]y" (np.either npSub np.str);
        };
        # `canNest` alone would re-home neither of these: the root's own test is asked, so a `coercedTo` (never
        # re-homed) is refused by name over a gen submodule too, and an either of leaves is refused as well.
        test-an-ad-hoc-check-over-a-coercedTo-of-an-either-in-a-stock-host-is-refused-by-name = {
          expr = hosted (adHoc (np.coercedTo np.int (_: { a = 1; }) (np.either npSub np.str))) { a = 7; };
          expectedError = adHocAt "s[.]y" (np.coercedTo np.int (_: { a = 1; }) (np.either npSub np.str));
        };
        test-an-ad-hoc-check-over-a-coercedTo-of-a-gen-either-in-a-stock-host-refuses-what-it-admits = {
          expr = hosted (adHoc (np.coercedTo np.int (_: { a = 1; }) (np.either sub np.str))) { a = 1; };
          expectedError = adHocAt "s[.]y" (np.coercedTo np.int (_: { a = 1; }) (np.either npSub np.str));
        };
        test-an-ad-hoc-check-over-an-either-of-leaves-in-a-stock-host-is-refused-by-name = {
          expr = hosted (adHoc (np.either np.int np.str)) 7;
          expectedError = adHocAt "s[.]y" (np.either np.int np.str);
        };
        test-an-ad-hoc-check-over-a-gen-either-in-a-stock-host-refuses-what-it-rejects = {
          expr = hosted (adHoc (np.either sub np.str)) { a = 7; };
          expectedError = adHocAt "s[.]y" (np.either npSub np.str);
        };
        # The value it admits is refused as well, at the root and in the host alike, over a gen submodule member
        # and over a member owing a `verify` (a `//` copy).
        test-an-ad-hoc-check-over-a-gen-either-refuses-what-it-admits-at-the-root = {
          expr = opt (adHoc (np.either sub np.str)) { a = 1; };
          expectedError = adHocAt "s" (np.either npSub np.str);
        };
        test-an-ad-hoc-check-over-a-gen-either-in-a-stock-host-refuses-what-it-admits = {
          expr = hosted (adHoc (np.either sub np.str)) { a = 1; };
          expectedError = adHocAt "s[.]y" (np.either npSub np.str);
        };
        test-an-ad-hoc-check-over-an-owed-copy-either-refuses-what-it-admits-at-the-root = {
          expr = opt (adHoc (np.either owedCopy np.str)) { a = 1; };
          expectedError = adHocAt "s" (np.either (np.attrsOf np.int) np.str);
        };
        test-an-ad-hoc-check-over-an-owed-copy-either-in-a-stock-host-refuses-what-it-admits = {
          expr = hosted (adHoc (np.either owedCopy np.str)) { a = 1; };
          expectedError = adHocAt "s[.]y" (np.either (np.attrsOf np.int) np.str);
        };
        # A check over the bare tree is carried: its threaded fold judges a rewritten check on both members,
        # the reporting one the option's own fold reads and the strict one an element's reads.
        test-a-rewritten-check-over-the-bare-tree-refuses-as-the-checked-fold = {
          expr = opt (np.addCheck tree no) { a = 5; };
          expectedError = carried npSub;
        };
        test-a-passing-rewritten-check-over-the-bare-tree-is-served = {
          expr =
            (cfg {
              modules = [
                { options.s = gm.mkOption { type = np.addCheck tree (_: true); }; }
                {
                  s = {
                    a = 5;
                  };
                }
              ];
            }).s;
          expected = {
            a = 5;
          };
        };
      }
      # AN EVALUATION'S OWN TYPE NARROWED BY A CHECK: an `admits`
      # or `check` copy of the tree through `mkOptionType`, an `admits` copy through `defineType`, nixpkgs'
      # `addCheck` and a raw `//` check copy each refuse a definition the narrowing rejects, as the checked fold, at
      # the option and as a `listOf` and an `attrsOf` element. In gen's engine a dropped check is gen's (ADR-0039).
      # `../tests/check-carriage.nix` holds the values each keeps.
      // (
        let
          n = v: builtins.isAttrs v && (v.a or 0) != 5;
          narrowedCheck = tree // {
            check = v: tree.check v && n v;
          };
          narrowed = {
            an-admits-copy-through-mkOptionType = gm.mkOptionType (tree // { admits = n; });
            an-addCheck = np.addCheck tree n;
            a-check-copy-through-mkOptionType = gm.mkOptionType narrowedCheck;
            an-admits-copy-through-defineType = t.defineType (tree // { admits = n; });
            a-raw-check-copy = narrowedCheck;
          };
          positions = {
            option = {
              w = T: T;
              v = x: x;
              loc = "s";
            };
            a-listOf-element = {
              w = t.listOf;
              v = x: [ x ];
              loc = ''s[.]"\[definition 1-entry 1\]"'';
            };
            an-attrsOf-element = {
              w = t.attrsOf;
              v = x: { k = x; };
              loc = "s[.]k";
            };
          };
        in
        builtins.listToAttrs (
          builtins.concatMap (
            m:
            map (p: {
              name = "test-${m}-of-an-evaluations-type-refuses-what-it-rejects-as-${p}";
              value = {
                expr = opt (positions.${p}.w narrowed.${m}) (positions.${p}.v { a = 5; });
                expectedError = carriedAt positions.${p}.loc npSub;
              };
            }) (builtins.attrNames positions)
          ) (builtins.attrNames narrowed)
        )
      );

    # A FOREIGN `addCheck` OVER A MODULE SET (`../tests/module-set-carriage.nix` holds
    # the values). At the top the refusal is the checked fold's, naming the option and the file; at a
    # container's element it is nixpkgs' element fold reading the carried check's `headError`. An ad-hoc
    # `// { check }` override over the submodule is carried the same way (owner-ruled
    # 2026-10-09): what it rejects is refused, and `../tests/module-set-carriage.nix` holds the value it
    # admits.
    flake.testsError.module-set-carriage =
      let
        np = nixpkgsLib.types;
        not7 = v: (v.a or 0) != 7;
        W = np.addCheck (np.submodule {
          options.a = nixpkgsLib.mkOption {
            type = np.int;
            default = 0;
          };
        }) not7;
        sA = np.submodule {
          options.a = nixpkgsLib.mkOption {
            type = np.int;
            default = 0;
          };
        };
        Ah = sA // {
          check = v: sA.check v && not7 v;
        };
        G = t.submodule {
          options.c = gm.mkOption {
            type = t.int;
            default = 0;
          };
        };
        opt =
          ts: V:
          realize {
            modules = map (T: { options.s = gm.mkOption { type = T; }; }) ts ++ [
              {
                _file = "def.nix";
                s = V;
              }
            ];
          };
      in
      {
        test-a-foreign-wrapper-over-a-submodule-beside-a-gen-one-refuses-as-the-checked-fold = {
          expr = opt [
            W
            G
          ] { a = 7; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `s' is not of type `submodule', in `def[.]nix'$";
          };
        };
        test-a-foreign-wrapper-over-a-submodule-element-refuses-by-its-carried-check = {
          expr = opt [ (np.attrsOf W) ] { k.a = 7; };
          expectedError = {
            type = "ThrownError";
            msg = "^A definition for option `s[.]k' is not of type `submodule'[.] TypeError: a definition is rejected by the check of a declaration of this option$";
          };
        };
        test-an-ad-hoc-override-beside-a-gen-submodule-refuses-what-it-rejects = {
          expr = opt [
            Ah
            G
          ] { a = 7; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `s' is not of type `submodule', in `def[.]nix'$";
          };
        };
        test-an-ad-hoc-override-as-an-element-refuses-what-it-rejects = {
          expr = opt [ (np.attrsOf Ah) ] { k.a = 7; };
          expectedError = {
            type = "ThrownError";
            msg = "^A definition for option `s[.]k' is not of type `submodule'[.] TypeError: a definition is rejected by the check of a declaration of this option$";
          };
        };
        # through `mkOptionType`, redeclared beside the plain submodule: the same checked fold
        test-a-checked-submodule-through-mkOptionType-redeclared-refuses-what-it-rejects = {
          expr =
            let
              # no default: the module set is declared twice (see the value cell)
              S = np.submodule { options.a = nixpkgsLib.mkOption { type = np.int; }; };
            in
            opt [
              S
              (gm.mkOptionType (np.addCheck S not7))
            ] { a = 7; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `s' is not of type `submodule', in `def[.]nix'$";
          };
        };
        # as a member of gen's `either`, declared twice: the union refuses as it does declared once
        test-a-checked-submodule-as-a-union-member-redeclared-refuses-what-it-rejects = {
          expr =
            let
              S = np.submodule { options.a = nixpkgsLib.mkOption { type = np.int; }; };
              U = t.either (np.addCheck S not7) t.str;
            in
            opt [
              U
              U
            ] { a = 7; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `s' has definitions no single `either' member accepts [(]`submodule' rejects def[.]nix; `string' rejects def[.]nix[)]$";
          };
        };
      };

    # Which message fires at gen-merge's doors — the options steps of
    # `evalModuleTree`, `declaredOptions` and `deriveType` —
    # each through `prelude.door`'s shared checks (R6: names the door first, the construct last).
    # `ci/tests/door-checks.nix` pins that each refusal is catchable and that the record still admits
    # an extra field; this suite pins the exact wording. Every cell forces only the application,
    # since each door refuses there. `lint`, `mkCoreValue`, `bandedLeaves` and `mergeTypes` are
    # positional and carry no field check.
    flake.testsError.door-checks =
      let
        # gen-prelude's refusal text, composed with this library's own literal door, field and
        # accepted set: every assertion kept, none of gen-prelude's wording copied.
        inherit (prelude) refusals;
        pin = text: {
          type = "ThrownError";
          msg = "^" + prelude.escapeRegex text + "$";
        };
        evalOptions = [
          "specialArgs"
          "check"
          "prefix"
          "coreShortCircuit"
          "warmFrom"
          "editedModules"
          "class"
        ];
        # A field the cell does not name: rendered at a sentinel, which then stands for `[^']+`.
        anyField = "zz7jltkfield";
      in
      {
        test-eval-module-tree-unknown-option-named = {
          expr = builtins.seq (gm.evalModuleTree { notAnOption = 1; }) null;
          expectedError = pin (refusals.unknownOption "gen-merge.evalModuleTree" evalOptions "notAnOption");
        };
        # The unmigrated one-record call: `modules` is refused by name, as an option this door lacks.
        test-eval-module-tree-old-one-record-shape-named = {
          expr = builtins.seq (gm.evalModuleTree { modules = [ ]; }) null;
          expectedError = pin (refusals.unknownOption "gen-merge.evalModuleTree" evalOptions "modules");
        };
        test-eval-module-tree-non-set-options-named = {
          expr = builtins.seq (gm.evalModuleTree "modules") null;
          expectedError = pin (refusals.optionsNotASet "gen-merge.evalModuleTree" evalOptions "modules");
        };
        test-declared-options-old-one-record-shape-named = {
          expr = builtins.seq (gm.declaredOptions { modules = [ ]; }) null;
          expectedError = pin (
            refusals.unknownOption "gen-merge.declaredOptions" [ "specialArgs" "prefix" ] "modules"
          );
        };
        # The unmigrated `deriveType base spec` call: the base, a type record, is read as the options.
        test-derive-type-old-base-first-shape-named =
          let
            p = pin (
              refusals.unknownOption "gen-merge.deriveType" [
                "key"
                "fields"
                "mint"
                "name"
                "description"
              ] anyField
            );
          in
          {
            expr = builtins.seq (gm.deriveType t.str) null;
            expectedError = p // {
              msg = builtins.replaceStrings [ anyField ] [ "[^']+" ] p.msg;
            };
          };
      };

    # THE RESERVATION SCOPE (`__reservedKeys`): a name the marker reserves, written
    # at the top level of any module the marked one imports, is refused with the supplier's own text
    # and the module's attribution, through every route the collector follows. These are MESSAGE
    # cells on purpose: before the scope existed the marker itself was undeclared config, so every
    # scoped fixture already refused (`option `__reservedKeys' does not exist`) and a `tryEval` cell
    # could not tell the door from its absence. Each cell first forces its LIVE CONTROL, the same
    # route writing the unreserved `j`, which must read 1. The compose half, with the marked
    # module's own level and the first-occurrence rule, is `ci/tests/reserved-keys.nix`.
    flake.testsError.reserved-keys =
      let
        int0 = gm.mkOption {
          type = t.int;
          default = 0;
        };
        decl.options = {
          k = int0;
          j = int0;
        };
        res.names.k = "RESERVED-k";
        scopedBy = r: child: {
          _file = "/fx/entry.nix";
          __reservedKeys = r;
          imports = [ child ];
        };
        read =
          r: child:
          cfg {
            modules = [
              decl
              (scopedBy r child)
            ];
          };
        # route: (name -> module writing that name at its top level)
        refuses =
          route: withControl (read res (route "j")).j 1 (builtins.deepSeq (read res (route "k")).k null);
        owner = file: {
          type = "ThrownError";
          msg = "^RESERVED-k \\(module `${file}'\\)$";
        };
        malformedMsg = what: {
          type = "ThrownError";
          msg = "^gen-merge: module `/fx/entry\\.nix' is imported under a malformed `__reservedKeys': ${what}\\. The key is .*$";
        };
        malformed = r: builtins.deepSeq (read r { j = 1; }).j null;
      in
      {
        test-imports-route-refused-with-owner-text = {
          expr = refuses (n: {
            ${n} = 1;
          });
          expectedError = owner "/fx/entry\\.nix";
        };
        test-nested-imports-route-refused = {
          expr = refuses (n: {
            imports = [ { ${n} = 1; } ];
          });
          expectedError = owner "/fx/entry\\.nix";
        };
        # The marker on a functor module's RECORD scopes the same closure.
        test-functor-record-carrier-refused-with-owner-text = {
          expr =
            let
              readRecord =
                r: child:
                cfg {
                  modules = [
                    decl
                    {
                      _file = "/fx/entry.nix";
                      __reservedKeys = r;
                      __functor = _: _: { imports = [ child ]; };
                    }
                  ];
                };
            in
            withControl (readRecord res { j = 1; }).j 1 (builtins.deepSeq (readRecord res { k = 1; }).k null);
          expectedError = owner "/fx/entry\\.nix";
        };
        test-function-module-route-refused-after-application = {
          expr = refuses (n: { ... }: { ${n} = 1; });
          expectedError = owner "/fx/entry\\.nix";
        };
        test-functor-module-route-refused-after-application = {
          expr = refuses (n: {
            __functor = _: _: { ${n} = 1; };
          });
          expectedError = owner "/fx/entry\\.nix";
        };
        test-let-built-imports-list-refused = {
          expr = refuses (
            n:
            let
              xs = [ { ${n} = 1; } ];
            in
            {
              imports = xs;
            }
          );
          expectedError = owner "/fx/entry\\.nix";
        };
        test-whole-module-mkif-refused-after-push-down = {
          expr = refuses (n: gm.mkIf true { ${n} = 1; });
          expectedError = owner "/fx/entry\\.nix";
        };
        test-whole-module-mkmerge-refused-after-push-down = {
          expr = refuses (n: gm.mkMerge [ { ${n} = 1; } ]);
          expectedError = owner "/fx/entry\\.nix";
        };
        test-require-route-refused = {
          expr = refuses (n: {
            require = [ { ${n} = 1; } ];
          });
          expectedError = owner "/fx/entry\\.nix";
        };
        # A path module is named by its path. Its control is an inline `j` write through the same
        # scope (a second fixture file would carry nothing the inline one does not).
        test-path-module-route-refused-naming-the-file = {
          expr = withControl (read res { j = 1; }).j 1 (
            builtins.deepSeq (read res ./tests/_fixtures/reserved-k.nix).k null
          );
          expectedError = owner "/[^']*/_fixtures/reserved-k\\.nix";
        };
        # The clause sits BEFORE the structured-surplus clause: a structured module carrying a
        # reserved name gets the owner's text, not the generic "move it into `config'" remedy. Its
        # control writes `j` through the structured module's own `config`, since a top-level `j`
        # beside `options` is the surplus refusal itself.
        test-structured-module-gets-owner-text-not-surplus-remedy = {
          expr =
            withControl
              (read res {
                options.other = int0;
                config.j = 1;
              }).j
              1
              (
                builtins.deepSeq
                  (read res {
                    options.other = int0;
                    k = 1;
                  }).k
                  null
              );
          expectedError = owner "/fx/entry\\.nix";
        };
        # A scoped module function whose result is not an attribute set keeps the reader's own
        # named refusal: the scope reads an attrset's keys only, so it never turns that refusal into
        # an uncatchable `attrNames` abort.
        test-scoped-function-result-not-a-module-keeps-its-refusal = {
          expr =
            withControl
              (read res (_: {
                j = 1;
              })).j
              1
              (builtins.deepSeq (read res (_: readerSelfFn)).k null);
          expectedError = {
            type = "ThrownError";
            msg = fnResultMsg "/fx/entry\\.nix" "lambda";
          };
        };
        # A MALFORMED MARKER IS REFUSED BY NAME, one cell per shape. Each once aborted uncatchably
        # (a string marker; a non-string text) or read as an empty reservation (`names` a list).
        test-malformed-marker-string-refused-by-name = {
          expr = malformed "k";
          expectedError = malformedMsg "it is a string";
        };
        test-malformed-marker-non-string-text-refused-by-name = {
          expr = malformed { names.k = 5; };
          expectedError = malformedMsg "its `names\\.k' is not a refusal text";
        };
        test-malformed-marker-names-list-refused-by-name = {
          expr = malformed { names = [ "k" ]; };
          expectedError = malformedMsg "its `names' is a list";
        };
      };

    # THE KEY MEETING: a meeting's refusal names the REFERENCE key the pair shares
    # (`<meeting>#<refinement>`), as one key's refusal named it. Each cell first forces its LIVE
    # CONTROL, two refinements of one meeting, which must read both. The compose half is
    # `ci/tests/key-meeting.nix`.
    flake.testsError.key-meeting =
      let
        decl.options.l = gm.mkOption {
          type = t.listOf t.str;
          default = [ ];
        };
        record = file: tag: node: mark: {
          _file = file;
          __moduleKey = node;
          __keyEq = {
            subject = { inherit mark tag; };
            decide = a: b: a == b;
            refine = s: s.mark;
            meeting = "rk";
          };
          __functor = _: _: {
            key = "rk#" + mark;
            config.l = [ tag ];
          };
        };
        l = mods: (cfg { modules = [ decl ] ++ mods; }).l;
        controlled =
          mods:
          withControl (l [
            (record "/fx/a.nix" "a" "n1" "m1")
            (record "/fx/b.nix" "b" "n2" "m2")
          ]) [ "b" "a" ] (builtins.deepSeq (l mods) null);
      in
      {
        test-two-nodes-sharing-a-reference-key-refused-by-name = {
          expr = controlled [
            (record "/fx/a.nix" "a" "n1" "m1")
            (record "/fx/b.nix" "b" "n2" "m1")
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: modules `/fx/a\\.nix' and `/fx/b\\.nix' share the key 'rk#m1' and are not equal under its key comparison \\(`__keyEq'\\)\\. .*$";
          };
        };
        test-a-plain-key-stating-a-records-reference-key-refused-by-name = {
          expr = controlled [
            (record "/fx/a.nix" "a" "n1" "m1")
            {
              _file = "/fx/b.nix";
              key = "rk#m1";
              l = [ "f" ];
            }
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: modules `/fx/a\\.nix' and `/fx/b\\.nix' share the key 'rk#m1', and only `/fx/a\\.nix' publishes a key comparison \\(`__keyEq'\\)\\. .*$";
          };
        };
      };

    # THE KEY COMPARISON (`__keyEq`): each refusal by name.
    # Each cell first forces its LIVE CONTROL, an equal pair under the same key, which must read one
    # module. The compose half and the catchability of every arm is `ci/tests/key-eq.nix`.
    flake.testsError.key-eq =
      let
        decl.options.l = gm.mkOption {
          type = t.listOf t.str;
          default = [ ];
        };
        withEq = decide: file: v: {
          _file = file;
          key = "K";
          __keyEq = {
            subject = v;
            inherit decide;
          };
          l = [ v ];
        };
        eq = withEq (a: b: a == b);
        plain = file: v: {
          _file = file;
          key = "K";
          l = [ v ];
        };
        l = mods: (cfg { modules = [ decl ] ++ mods; }).l;
        controlled =
          mods:
          withControl (l [
            (eq "/fx/a.nix" "x")
            (eq "/fx/b.nix" "x")
          ]) [ "x" ] (builtins.deepSeq (l mods) null);
        unequal = {
          type = "ThrownError";
          msg = "^gen-merge: modules `/fx/a\\.nix' and `/fx/b\\.nix' share the key 'K' and are not equal under its key comparison \\(`__keyEq'\\)\\. One key is one declaration: .*$";
        };
        onlyOne = file: {
          type = "ThrownError";
          msg = "^gen-merge: modules `/fx/a\\.nix' and `/fx/b\\.nix' share the key 'K', and only `${file}' publishes a key comparison \\(`__keyEq'\\)\\. .*$";
        };
      in
      {
        test-unequal-pair-refused-by-name = {
          expr = controlled [
            (eq "/fx/a.nix" "x")
            (eq "/fx/b.nix" "y")
          ];
          expectedError = unequal;
        };
        test-unequal-pair-other-order-refused-by-name = {
          expr = controlled [
            (eq "/fx/a.nix" "y")
            (eq "/fx/b.nix" "x")
          ];
          expectedError = unequal;
        };
        # Only one publishing refuses in both orders (ADR-0022), naming the one that publishes.
        test-kept-publishes-dropped-does-not-refused-by-name = {
          expr = controlled [
            (eq "/fx/a.nix" "x")
            (plain "/fx/b.nix" "y")
          ];
          expectedError = onlyOne "/fx/a\\.nix";
        };
        test-dropped-publishes-kept-does-not-refused-by-name = {
          expr = controlled [
            (plain "/fx/a.nix" "y")
            (eq "/fx/b.nix" "x")
          ];
          expectedError = onlyOne "/fx/b\\.nix";
        };
        # A non-boolean answer is refused by name, catchably, where it once aborted on `if`.
        test-non-boolean-decide-refused-by-name = {
          expr = controlled [
            (withEq (_: _: "yes") "/fx/a.nix" "x")
            (withEq (_: _: "yes") "/fx/b.nix" "x")
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the key comparison \\(`__keyEq\\.decide'\\) of key 'K' returned string, not a boolean\\. .*$";
          };
        };
        # `decide`'s own refusal propagates unchanged: the publisher names its own difference.
        test-decide-own-refusal-propagates = {
          expr = controlled [
            (withEq (_: _: throw "DECIDE-OWN") "/fx/a.nix" "x")
            (withEq (_: _: throw "DECIDE-OWN") "/fx/b.nix" "x")
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^DECIDE-OWN$";
          };
        };
        # `__keyEq` on a module with no `key` has nothing to decide: refused by name, where it would
        # otherwise be stripped as a module key and silently ignored.
        test-keyless-publisher-refused-by-name = {
          expr = controlled [
            {
              _file = "/fx/c.nix";
              __keyEq = {
                subject = 1;
                decide = _: _: true;
              };
              l = [ "z" ];
            }
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: module `/fx/c\\.nix' publishes a key comparison \\(`__keyEq'\\) but no `key'\\. .*$";
          };
        };
        # `onDistinct' admits one value; any other is refused by name at load, where it would otherwise
        # fall silently to the meeting path (the control states the value and loads).
        test-an-unknown-on-distinct-refused-by-name = {
          expr =
            let
              rec' = od: {
                _file = "/fx/d.nix";
                __moduleKey = "n";
                __keyEq = {
                  meeting = "rk";
                  key = "rk#m";
                  subject = 1;
                  decide = _: _: true;
                  onDistinct = od;
                  conflicts = _: _: false;
                };
                __functor = _: _: { l = [ "d" ]; };
              };
            in
            assert l [ (rec' "refuse-on-conflict") ] == [ "d" ];
            builtins.deepSeq (l [ (rec' "refuse-on-conflit") ]) null;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: module `/fx/d\\.nix' publishes the key comparison's `onDistinct' as \"refuse-on-conflit\"\\. The one value this engine reads is \"refuse-on-conflict\": .*$";
          };
        };
      };

    # A type merge that would drop a wrapper's added check MEETS it (owner-ruled
    # 2026-10-06; `mergeTypes`, lib/modules.nix): the pair merges, and the definition the wrapper
    # rejects is refused by the met type, at the top and one level down (`elementRel`, lib/types.nix).
    # `ci/tests/check-family-merge.nix` pins each pair's merged record and verdict.
    flake.testsError.dropped-wrapper-check =
      let
        wi = nixpkgsLib.types.addCheck t.int (x: x > 0);
        wi2 = nixpkgsLib.types.addCheck t.int (x: x > 0);
        u = t.union [ t.int ];
        wu = nixpkgsLib.types.addCheck u (x: x > 0);
        declaredTwice =
          a: b: v:
          realize {
            modules = [
              { options.x = gm.mkOption { type = a; }; }
              { options.x = gm.mkOption { type = b; }; }
              { x = v; }
            ];
          };
        rejects = loc: ty: {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `${loc}' is not of type `${ty}', in `<unknown-file>'$";
        };
      in
      {
        test-a-later-wrappers-check-is-met = {
          expr = declaredTwice t.int wi (-1);
          expectedError = rejects "x" "signed integer";
        };
        test-an-earlier-wrappers-check-is-met = {
          expr = declaredTwice wi t.int (-1);
          expectedError = rejects "x" "signed integer";
        };
        test-two-wrappers-checks-are-met = {
          expr = declaredTwice wi wi2 (-1);
          expectedError = rejects "x" "signed integer";
        };
        test-a-parametric-wrappers-check-is-met = {
          expr = declaredTwice u wu (-1);
          expectedError = rejects "x" "union<int>";
        };
        test-a-wrappers-check-is-met-at-depth = {
          expr = declaredTwice (t.listOf t.int) (t.listOf wi) [ (-1) ];
          expectedError = rejects ''x\."\[definition 1-entry 1\]"'' "signed integer";
        };
      };

    # THE IMPORT PRE-FLIGHT FORCES A FOREIGN LEAF'S `nestedTypes` MEMBERS IN NAME ORDER.
    # `importedDecidable`'s leaf arm asks `{ } == nestedTypes` with `{ }` on the
    # left: the other order asks whether `nestedTypes` is a derivation first, which forces its
    # `type` member ahead of `a` and moves the refusal to the later key's text.
    flake.testsError.imported-pre-flight-order = {
      test-a-foreign-leafs-nested-members-are-forced-in-name-order = {
        expr =
          (cfg {
            modules = [
              {
                options.p = gm.mkOption {
                  type = nixpkgsLib.types.str // {
                    nestedTypes = {
                      a = throw "AKEY";
                      type = throw "TKEY";
                    };
                  };
                };
              }
              { options.p = gm.mkOption { type = nixpkgsLib.types.str; }; }
              { p = "v"; }
            ];
          }).p;
        expectedError = {
          type = "ThrownError";
          msg = "^AKEY$";
        };
      };
    };

    # A NIXPKGS SUBMODULE'S `nestedTypes` IS NEVER FORCED WHERE NIXPKGS WOULD NOT FORCE IT
    # (`../tests/submodule-laziness.nix` holds the values). The recogniser is for
    # laziness only, so what it does not admit keeps its carrying spelling read: the same poison on
    # a `listOf`/`attrsOf` fires, and a hand-built container whose payload states `modules` beside a
    # static gen nesting element, stating no `getSubModules`, keeps both ruled refusals (the
    # import refusal's nesting-element refusal). Its renaming join is met rather than refused (G11): the
    # type's fold never applies its element, so every declared check accepts `[ 70000 ]` and nixpkgs
    # serves it too. Each has its `staticModules` twin. The undeclared control refuses naming the full path
    # as nixpkgs does, from the joined evaluation rather than one operand's.
    flake.testsError.submodule-laziness =
      let
        lib = nixpkgsLib;
        np = lib.types;
        int = lib.mkOption { type = np.int; };
        poisonMsg = "submodule-laziness: nestedTypes forced e975a05c0a";
        poison = ty: ty // { nestedTypes = throw poisonMsg; };
        fired = {
          type = "ThrownError";
          msg = "^${poisonMsg}$";
        };
        at = modules: builtins.deepSeq (cfg { inherit modules; }).s null;
        fakeList =
          elem: payload:
          lib.mkOptionType {
            name = "fakeList";
            check = builtins.isList;
            merge = _loc: defs: lib.concatMap (d: d.value) defs;
            nestedTypes.elemType = elem;
            functor = np.defaultFunctor "fakeList" // {
              inherit payload;
              binOp = a: _b: a;
              type = _p: fakeList elem payload;
            };
          };
        nesting = payload: [
          {
            options.s = lib.mkOption {
              type = fakeList (t.submodule { options.y = int; }) payload;
              default = [ ];
            };
          }
          { s = [ { y = 2; } ]; }
        ];
        redeclared = payload: [
          {
            options.s = lib.mkOption {
              type = fakeList np.port payload;
              default = [ ];
            };
          }
          { options.s = lib.mkOption { type = fakeList np.int payload; }; }
          { s = [ 70000 ]; }
        ];
        nestingRefusal = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `s': the option type `fakeList' declares a gen nesting type as an element \\(its `nestedTypes\\.elemType'\\), and it cannot thread the evaluation to that nested tree here\\..*$";
        };
      in
      {
        test-a-poisoned-listOf-is-read = {
          expr = at [
            {
              options.s = lib.mkOption {
                type = poison (np.listOf np.int);
                default = [ ];
              };
            }
            { s = [ 1 ]; }
          ];
          expectedError = fired;
        };
        test-a-poisoned-listOf-redeclared-is-read = {
          expr = at [
            {
              options.s = lib.mkOption {
                type = poison (np.listOf np.int);
                default = [ ];
              };
            }
            { options.s = lib.mkOption { type = poison (np.listOf np.int); }; }
            { s = [ 1 ]; }
          ];
          expectedError = fired;
        };
        test-a-poisoned-attrsOf-is-read = {
          expr = at [
            {
              options.s = lib.mkOption {
                type = poison (np.attrsOf np.int);
                default = { };
              };
            }
            { s.k = 1; }
          ];
          expectedError = fired;
        };
        # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves [ { y = 2; } ]; this pins the refusal, not a verdict that it is right.
        test-a-payload-stating-modules-keeps-the-nesting-element-refusal = {
          expr = at (nesting {
            modules = [ ];
          });
          expectedError = nestingRefusal;
        };
        # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves [ { y = 2; } ]; this pins the refusal, not a verdict that it is right.
        test-a-payload-stating-static-modules-keeps-the-nesting-element-refusal = {
          expr = at (nesting {
            staticModules = [ ];
          });
          expectedError = nestingRefusal;
        };
        test-a-payload-stating-modules-meets-the-renaming-join = {
          expr = at (redeclared {
            modules = [ ];
          });
          expected = null;
        };
        test-a-payload-stating-static-modules-meets-the-renaming-join = {
          expr = at (redeclared {
            staticModules = [ ];
          });
          expected = null;
        };
        test-an-undeclared-key-names-the-joined-path = {
          expr = at [
            {
              options.s = lib.mkOption {
                type = np.submodule { config.y = 2; };
                default = { };
              };
            }
            { options.s = lib.mkOption { type = np.submodule { options.x = int; }; }; }
          ];
          expectedError = {
            type = "ThrownError";
            msg = "^The option `s\\.y' does not exist\\. Definition values:\n- In `<unknown-file>': 2\n\nDid you mean `s\\.x'\\?$";
          };
        };
        # Cross-defined over three declarations (the values are in
        # `../tests/submodule-laziness.nix`): a sub-option nobody declares is refused naming the full path, as
        # nixpkgs does, not by the fold's intermediate join at its own root.
        test-a-cross-defined-undeclared-key-names-the-joined-path = {
          expr =
            let
              sub = n: {
                options.${n} = lib.mkOption {
                  type = np.int;
                  default = 0;
                };
              };
            in
            builtins.deepSeq
              (cfg {
                modules = [
                  {
                    options.accts = lib.mkOption {
                      type = np.attrsOf (np.submodule (sub "base"));
                      default = { };
                    };
                  }
                  { options.accts = lib.mkOption { type = np.attrsOf (np.submodule { config.nope = 5; }); }; }
                  { options.accts = lib.mkOption { type = np.attrsOf (np.submodule (sub "b")); }; }
                  { accts.x = { }; }
                ];
              }).accts
              null;
          expectedError = {
            type = "ThrownError";
            msg = "^The option `accts\\.x\\.nope' does not exist\\. Definition values:\n- In `<unknown-file>': 5\n\nDid you mean `accts\\.x\\.base' or `accts\\.x\\.b'\\?$";
          };
        };
      };

    # `deriveType`'s refusals, each by name: a base that is not a completed option
    # type, a delta reaching past metadata, no `id`, a `key` Nix `==` cannot decide, and a demand for
    # the identity of a sealed derivation. The two declaration cells read a relation's own reason
    # through the declaration plane; `ci/tests/derive-type.nix` holds the refusals as values.
    flake.testsError.derive-type =
      let
        # The fixtures state a spec with its `id`; the door takes the `id` positionally.
        tagged.id = "tagged";
        derive = b: spec: gm.deriveType (builtins.removeAttrs spec [ "id" ]) spec.id b;
        declared =
          a: b:
          realize {
            modules = [
              { options.o = gm.mkOption { type = a; }; }
              { options.o = gm.mkOption { type = b; }; }
              { o = "a"; }
            ];
          };
        refusal = msg: {
          type = "ThrownError";
          inherit msg;
        };
      in
      {
        test-a-constructor-is-not-a-base = {
          expr = force (derive t.listOf tagged);
          expectedError = refusal "^gen-merge: `deriveType' over `<not a type>': the base is a function, not a type \\(a type constructor must be applied\\)$";
        };
        test-an-uncompleted-record-is-not-a-base = {
          expr = force (derive (genMergeVocab.mkType { name = "m"; }) tagged);
          expectedError = refusal "^gen-merge: `deriveType' over `m': the base has not been completed \\(it states no foreign protocol; build it through `defineType' first\\)$";
        };
        test-an-option-descriptor-is-not-a-base = {
          expr = force (derive (gm.mkOption { type = t.str; }) tagged);
          expectedError = refusal "^gen-merge: `deriveType' over `<unnamed>': the base is a tagged `option' value, not a type$";
        };
        test-a-delta-past-metadata-is-refused = {
          expr = force (
            derive t.str (
              tagged
              // {
                fields = _: {
                  mergeDefs = null;
                  check = null;
                };
              }
            )
          );
          expectedError = refusal "^gen-merge: `deriveType' over `string' as `tagged': `fields' sets `check', `mergeDefs', which are not metadata; a type whose behaviour or relation differs is a new type \\(`mkOptionType'\\), not a derivation$";
        };
        # The check a derivation keeps is its base's, so a delta still cannot restate it: a check-rewritten
        # base crosses the cut with its pair, and `fields` setting `check` is refused as over any base.
        test-a-delta-setting-check-over-a-check-rewritten-base-is-refused = {
          expr = force (
            derive (t.submodule { } // { check = _: true; }) (
              tagged
              // {
                fields = _: {
                  check = null;
                };
              }
            )
          );
          expectedError = refusal "^gen-merge: `deriveType' over `submodule' as `tagged': `fields' sets `check', which is not metadata; a type whose behaviour or relation differs is a new type \\(`mkOptionType'\\), not a derivation$";
        };
        test-a-derivation-without-an-id-is-refused = {
          expr = force (gm.deriveType { } null t.str);
          expectedError = refusal "^gen-merge: `deriveType' over `string' states no string `id'; a derivation's merge identity is the string it names$";
        };
        test-a-key-holding-a-type-is-refused = {
          expr = force (derive t.str (tagged // { key.inner = [ t.int ]; }));
          expectedError = refusal "^gen-merge: `deriveType' over `string' as `tagged': its `key' holds an option type, which Nix `==' cannot compare totally; key a derivation by plain data$";
        };
        # A caller-passed sealed `mint` keeps its meaning.
        test-a-sealed-derivation-answers-no-identity = {
          expr = force (
            genTypes.idOf (
              derive t.str (
                tagged
                // {
                  mint.unmintable = {
                    ctor = "tagged";
                    reason = "sealed by its caller";
                  };
                }
              )
            )
          );
          expectedError = refusal "^gen-types: idOf: type 'tagged' has no identity to demand: sealed by its caller";
        };
        # With no `mint` a derivation is minted per component, so a base carrying a sealed component
        # hands it up, and demanding the identity is gen-types' named refusal.
        test-a-derivation-over-a-sealed-base-answers-no-identity = {
          expr = force (genTypes.idOf (derive (t.typedef { } "even" (v: builtins.isInt v)) tagged));
          expectedError = refusal "^gen-types: idOf: type 'tagged' has sealed component\\(s\\) 'members\\.0'";
        };
        # A composite over a FOREIGN element (a nixpkgs type, which carries no mint) holds that element
        # sealed, so demanding its identity is gen-types' named refusal (ADR-0034), while a deep force
        # of the record itself is total.
        test-a-composite-over-a-foreign-element-demanded-names-its-sealed-element = {
          expr = genTypes.idOf (t.listOf nixpkgsLib.types.str);
          expectedError = refusal "^gen-types: idOf: type 'listOf' has sealed component\\(s\\) 'members\\.0'";
        };
        test-a-derivation-declared-beside-its-base-names-the-pair = {
          expr = declared (derive t.str tagged) t.str;
          expectedError = refusal "^gen-merge: option `o' is declared with types that do not merge \\(the derivation `tagged' of `string' and `string'\\); declared in <unknown-file>, <unknown-file>$";
        };
        test-two-derivations-whose-keys-differ-name-the-keys = {
          expr = declared (derive t.str (tagged // { key = 1; })) (derive t.str (tagged // { key = 2; }));
          expectedError = refusal "^gen-merge: option `o' is declared with types that do not merge \\(the derivation `tagged' of `string' and the derivation `tagged' of `string', whose keys differ\\); declared in <unknown-file>, <unknown-file>$";
        };
        # A base carrying a parameter under its author's own relation (a foreign container or module
        # set) states no `recarry` and has no join that keeps every check, so `deriveType` refuses it by name,
        # naming the door that serves it: a container and a module set.
        test-a-foreign-container-base-is-refused-naming-define-type = {
          expr = force (derive (nixpkgsLib.types.listOf t.str) tagged).name;
          expectedError = refusal "^gen-merge: `deriveType' over `listOf' as `tagged': the base carries a parameter under its author's own relation \\(a foreign container or module set\\) and states no `recarry'; a derivation answers its base's join and rebuild derived again, and this library has no join of two such bases that keeps every check a declaration states\\. `defineType' serves the base as itself$";
        };
        test-a-foreign-module-set-base-is-refused-naming-define-type = {
          expr = force (derive (nixpkgsLib.types.submodule { }) tagged).name;
          expectedError = refusal "^gen-merge: `deriveType' over `submodule' as `tagged': the base carries a parameter under its author's own relation \\(a foreign container or module set\\) and states no `recarry'; a derivation answers its base's join and rebuild derived again, and this library has no join of two such bases that keeps every check a declaration states\\. `defineType' serves the base as itself$";
        };
        # LIVE CONTROL, same run: the door the refusal names serves the same foreign base.
        test-control-define-type-serves-the-refused-foreign-base = {
          expr =
            (gm.evalModuleTree { } [
              { options.o = gm.mkOption { type = t.defineType (nixpkgsLib.types.listOf t.str); }; }
              { o = [ "a" ]; }
            ]).config.o;
          expected = [ "a" ];
        };
        # LIVE CONTROL, same run: the same declaration of one derivation twice evaluates.
        test-control-one-derivation-declared-twice-evaluates = {
          expr =
            let
              d = derive t.str tagged;
            in
            (gm.evalModuleTree { } [
              { options.o = gm.mkOption { type = d; }; }
              { options.o = gm.mkOption { type = d; }; }
              { o = "a"; }
            ]).config.o;
          expected = "a";
        };
      };
    # A PATH module is named by the `_file` its own content sets, else by its path (ci/tests/
    # path-module-own-file.nix): the refusal TEXT of each reader that names a file.
    # The module under test is a fixture file under `tests/_fixtures`, and each cell reads the
    # fixture's in-file `_file`, never its path. Controls pair each refusal with the same eval minus
    # the offending definition.
    flake.testsError.path-module-own-file =
      let
        pConflict = ./tests/_fixtures/own-file-conflict.nix;
        pArgs = ./tests/_fixtures/own-file-args.nix;
        pArgsRo = ./tests/_fixtures/own-file-args-ro.nix;
        oDecl = {
          options.o = gm.mkOption { type = t.str; };
        };
        other = {
          _file = "/real/B.nix";
          config.o = "y";
        };
        pkgsAt = file: {
          _file = file;
          config._module.args.pkgs = "Q";
        };
      in
      {
        test-conflicting-definitions-name-the-path-modules-own-file = {
          expr =
            withControl
              (realize {
                modules = [
                  oDecl
                  pConflict
                ];
              })
              null
              (realize {
                modules = [
                  oDecl
                  pConflict
                  other
                ];
              });
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `/real/B\\.nix': \"y\"\n- In `/real/PF\\.nix': \"x\"$";
          };
        };
        test-multiply-defined-module-argument-names-the-path-modules-own-file = {
          expr = withControl (realize { modules = moduleArgsReader ++ [ pArgs ]; }) null (realize {
            modules = moduleArgsReader ++ [
              pArgs
              (pkgsAt "/other.nix")
            ];
          });
          expectedError = {
            type = "ThrownError";
            msg = moduleArgsDupMsg "/other\\.nix, /real/AR\\.nix";
          };
        };
        test-read-only-module-args-refusal-names-the-path-modules-own-file = {
          expr =
            withControl
              (realize { modules = [ { options._module.args = gm.mkOption { readOnly = true; }; } ]; })
              null
              (realize {
                modules = [ pArgsRo ];
                specialArgs.mkOption = gm.mkOption;
              });
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `_module\\.args' is read-only, but it is defined more than once \\(the engine defines it too\\); defined in /real/AR\\.nix$";
          };
        };
      };
    # The undeclared-option refusal's text beyond its defs block is nixpkgs': the `Did you mean`
    # suggestion, the two hint paragraphs, and the pretty-printed definition value.
    # Every fixture is evaluated by this engine AND by nixpkgs' `lib.evalModules`
    # against the one expected text.
    flake.testsError.undeclared-diagnostic =
      let
        # The fixtures are engine-neutral: `L` is the engine's own library (`mkOption`, `types`,
        # `mkIf`, `mkDefault`, `mkMerge`, `mkForce`).
        fixtures =
          L:
          let
            int = L.types.int;
            mkOption = L.mkOption;
            decl = {
              _file = "/virtual/decl.nix";
              options.x = mkOption {
                type = int;
                default = 0;
              };
            };
            declSub = {
              _file = "/virtual/decl.nix";
              options.s = mkOption {
                type = L.types.submodule {
                  options.k = mkOption {
                    type = int;
                    default = 0;
                  };
                };
                default = { };
              };
            };
            declGrp = {
              _file = "/virtual/decl.nix";
              options.a.k = mkOption {
                type = int;
                default = 0;
              };
              options.x = mkOption {
                type = int;
                default = 0;
              };
            };
            d = v: {
              _file = "/virtual/d.nix";
              config = v;
            };
            e = v: {
              _file = "/virtual/e.nix";
              config = v;
            };
            f = v: {
              _file = "/virtual/f.nix";
              config = v;
            };
            declN = names: {
              _file = "/virtual/decl.nix";
              options = builtins.listToAttrs (
                map (n: {
                  name = n;
                  value = mkOption {
                    type = int;
                    default = 0;
                  };
                }) names
              );
            };
          in
          {
            a = [
              decl
              (d { y = 1; })
            ];
            near = [
              decl
              (d { xx = 1; })
            ];
            noopts = [ (d { y = 1; }) ];
            noopts_modonly = [
              {
                _file = "/virtual/decl.nix";
                options._module.extra = mkOption {
                  type = int;
                  default = 0;
                };
              }
              (d { y = 1; })
            ];
            emptysub = [
              {
                _file = "/virtual/decl.nix";
                options.s = mkOption {
                  type = L.types.submodule { };
                  default = { };
                };
              }
              (d { s.bogus = 1; })
            ];
            emptysub2 = [
              {
                _file = "/virtual/decl.nix";
                options.s = mkOption {
                  type = L.types.submodule {
                    options.t = mkOption {
                      type = L.types.submodule { };
                      default = { };
                    };
                  };
                  default = { };
                };
              }
              (d { s.t.bogus = 1; })
            ];
            noopts_deep = [ (d { y.q = 1; }) ];
            sg_far = [
              (declN [ "x" ])
              (d { qqqqqqqq = 1; })
            ];
            sg_two = [
              (declN [
                "alpha"
                "alphb"
              ])
              (d { alphc = 1; })
            ];
            sg_three = [
              (declN [
                "alpha"
                "alphb"
                "alphd"
              ])
              (d { alphc = 1; })
            ];
            sg_four = [
              (declN [
                "alpha"
                "alphb"
                "alphd"
                "alphe"
                "zzzzz"
              ])
              (d { alphc = 1; })
            ];
            sg_tie = [
              (declN [
                "ba"
                "ab"
                "aa"
                "bb"
              ])
              (d { cc = 1; })
            ];
            sg_99 = [
              (declN ((builtins.genList (i: "opt${toString i}") 98) ++ [ "target" ]))
              (d { targat = 1; })
            ];
            sg_100 = [
              (declN ((builtins.genList (i: "opt${toString i}") 99) ++ [ "target" ]))
              (d { targat = 1; })
            ];
            sg_100far = [
              (declN ((builtins.genList (i: "opt${toString i}") 99) ++ [ "target" ]))
              (d { zzzzzzzzzz = 1; })
            ];
            # `levenshteinAtMost 2 "abaa" "aabaa"` is false although their distance is 1 (the common
            # prefix and suffix overlap): nixpkgs suggests nothing, and so must the port
            sg_100lv = [
              (declN ((builtins.genList (i: "opt${toString i}") 99) ++ [ "aabaa" ]))
              (d { abaa = 1; })
            ];
            sg_100three = [
              (declN ((builtins.genList (i: "optionname${toString i}") 100)))
              (d { optionnam1 = 1; })
            ];
            sg_quote = [
              {
                _file = "/virtual/decl.nix";
                options."a.b" = mkOption {
                  type = int;
                  default = 0;
                };
                options."if" = mkOption {
                  type = int;
                  default = 0;
                };
              }
              (d { "a.c" = 1; })
            ];
            sg_grp = [
              declGrp
              (d { a.kk = 1; })
            ];
            sg_grproot = [
              declGrp
              (d { xa = 1; })
            ];
            sg_modroot = [
              decl
              (d { _modul = 1; })
            ];
            sg_modsub = [
              declSub
              (d { s._modul = 1; })
            ];
            sg_subnear = [
              declSub
              (d { s.kk = 1; })
            ];
            mod_arg = [
              decl
              {
                _file = "/virtual/d.nix";
                config._module.arg = {
                  pkgs = 1;
                };
              }
            ];
            mod_bogus = [
              decl
              {
                _file = "/virtual/d.nix";
                config._module.bogus = 1;
              }
            ];
            mod_far = [
              decl
              {
                _file = "/virtual/d.nix";
                config._module.qqqqqq = 1;
              }
            ];
            mod_sub = [
              declSub
              {
                _file = "/virtual/d.nix";
                config.s._module.bogus = 1;
              }
            ];
            mod_user = [
              decl
              {
                _file = "/virtual/u.nix";
                options._module.extra = mkOption {
                  type = int;
                  default = 0;
                };
              }
              {
                _file = "/virtual/d.nix";
                config._module.extr = 1;
              }
            ];
            attrv = [
              decl
              (d {
                y = {
                  a = 1;
                  b = 2;
                  c = [
                    1
                    2
                    3
                  ];
                };
              })
            ];
            deep = [
              decl
              (d { y.q.r = 1; })
            ];
            mkif = [
              decl
              (d (L.mkIf false { y = 1; }))
            ];
            mkdef = [
              decl
              (d { y = L.mkDefault 1; })
            ];
            mkmerge = [
              decl
              (d (
                L.mkMerge [
                  { y = 1; }
                  { z = 2; }
                ]
              ))
            ];
            mkover = [
              decl
              (d { y = L.mkForce 1; })
              (e { y = 2; })
            ];
            v_str = [
              decl
              (d { y = "a\nb"; })
            ];
            v_strq = [
              decl
              (d { y = "he said \"hi\" \\ \${x}"; })
            ];
            v_strml = [
              decl
              (d { y = "line1\nline'' two\${z}\n"; })
            ];
            v_strmlnt = [
              decl
              (d { y = "line1\nline2"; })
            ];
            v_emptyset = [
              decl
              (d { y = { }; })
            ];
            v_emptylist = [
              decl
              (d { y = [ ]; })
            ];
            v_fn = [
              decl
              (d { y = x: x; })
            ];
            v_fnargs = [
              decl
              (d {
                y =
                  {
                    a,
                    b ? 1,
                    ...
                  }:
                  a;
              })
            ];
            v_functor = [
              decl
              (d {
                y = {
                  __functor = self: x: x;
                };
              })
            ];
            v_functorargs = [
              decl
              (d {
                y = {
                  __functor = self: { a }: a;
                };
              })
            ];
            v_drv = [
              decl
              (d {
                y = {
                  type = "derivation";
                  name = "hello-1.0";
                  outPath = "/x";
                };
              })
            ];
            v_float = [
              decl
              (d { y = 1.5; })
            ];
            v_int = [
              decl
              (d { y = 7; })
            ];
            v_null = [
              decl
              (d { y = null; })
            ];
            v_bool = [
              decl
              (d { y = true; })
            ];
            v_long = [
              decl
              (d {
                y = {
                  a = 1;
                  b = 2;
                  c = 3;
                  d = 4;
                  e = 5;
                  f = 6;
                  g = 7;
                };
              })
            ];
            v_five = [
              decl
              (d {
                y = {
                  a = 1;
                  b = 2;
                  c = 3;
                };
              })
            ];
            v_six = [
              decl
              (d {
                y = {
                  a = 1;
                  b = 2;
                  c = 3;
                  d = 4;
                };
              })
            ];
            v_deep11 = [
              decl
              (d {
                y = {
                  a.b.c.d.e.f.g.h.i.j.k.l.m = 1;
                };
              })
            ];
            v_deeplist = [
              decl
              (d { y = builtins.foldl' (acc: _: [ acc ]) 1 (builtins.genList (x: x) 12); })
            ];
            v_cyc = [
              decl
              (d {
                y =
                  let
                    a = {
                      self = a;
                    };
                  in
                  a;
              })
            ];
            v_names = [
              decl
              (d {
                y = {
                  "a.b" = 1;
                  "if" = 2;
                  "9x" = 3;
                  ok_1 = 4;
                  "x'y" = 5;
                  "$z" = 6;
                };
              })
            ];
            v_listsets = [
              decl
              (d {
                y = [
                  { a = 1; }
                  "s"
                  [
                    1
                    2
                  ]
                ];
              })
            ];
            v_throwin = [
              decl
              (d {
                y = {
                  a = 1;
                  b = throw "INNER";
                };
              })
            ];
            v_listthrowin = [
              decl
              (d {
                y = [
                  1
                  (throw "ELEM2")
                ];
              })
            ];
            v_special = [
              decl
              (d {
                y = {
                  __toString = self: "s";
                  v = 1;
                };
              })
            ];
            v_nestdeep = [
              declSub
              (d {
                s.bogus = {
                  p = {
                    q = [
                      1
                      2
                    ];
                  };
                };
              })
            ];
            v_dthrow10 = [
              decl
              (d {
                y = {
                  a.b.c.d.e.f.g.h.i.j = throw "DEEP10";
                };
              })
            ];
            v_dthrow11 = [
              decl
              (d {
                y = {
                  a.b.c.d.e.f.g.h.i.j.k = throw "DEEP11";
                };
              })
            ];
            v_dthrowlist = [
              decl
              (d { y = builtins.foldl' (acc: _: [ acc ]) (throw "DEEPL") (builtins.genList (x: x) 11); })
            ];
            vthrow = [
              decl
              (d { y = throw "VALUEBOOM"; })
            ];
            vlist = [
              decl
              (d { y = [ (throw "ELEM") ]; })
            ];
          };
        expect = {
          a = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `x'?";
          near = "The option `xx' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `x'?";
          noopts = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nIt seems as if you're trying to declare an option by placing it into `config' rather than `options'!\n";
          noopts_modonly = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nIt seems as if you're trying to declare an option by placing it into `config' rather than `options'!\n";
          emptysub = "The option `s.bogus' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nHowever there are no options defined in `s'. Are you sure you've\ndeclared your options properly? This can happen if you e.g. declared your options in `types.submodule'\nunder `config' rather than `options'.\n";
          emptysub2 = "The option `s.t.bogus' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nHowever there are no options defined in `s.t'. Are you sure you've\ndeclared your options properly? This can happen if you e.g. declared your options in `types.submodule'\nunder `config' rather than `options'.\n";
          noopts_deep = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      q = 1;\n    }\n\nIt seems as if you're trying to declare an option by placing it into `config' rather than `options'!\n";
          sg_far = "The option `qqqqqqqq' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `x'?";
          sg_two = "The option `alphc' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `alpha' or `alphb'?";
          sg_three = "The option `alphc' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `alpha', `alphb' or `alphd'?";
          sg_four = "The option `alphc' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `alpha', `alphb' or `alphd'?";
          sg_tie = "The option `cc' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `aa', `ab' or `ba'?";
          sg_99 = "The option `targat' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `target', `opt0' or `opt1'?";
          sg_100 = "The option `targat' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `target'?";
          sg_100far = "The option `zzzzzzzzzz' does not exist. Definition values:\n- In `/virtual/d.nix': 1";
          sg_100lv = "The option `abaa' does not exist. Definition values:\n- In `/virtual/d.nix': 1";
          sg_100three = "The option `optionnam1' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `optionname1', `optionname0' or `optionname10'?";
          sg_quote = "The option `\"a.c\"' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `\"a.b\"' or `\"if\"'?";
          sg_grp = "The option `a.kk' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `a.k'?";
          sg_grproot = "The option `xa' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `a' or `x'?";
          sg_modroot = "The option `_modul' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `x'?";
          sg_modsub = "The option `s._modul' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `s.k'?";
          sg_subnear = "The option `s.kk' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `s.k'?";
          mod_arg = "The option `_module.arg' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      pkgs = 1;\n    }\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
          mod_bogus = "The option `_module.bogus' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
          mod_far = "The option `_module.qqqqqq' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
          mod_sub = "The option `s._module.bogus' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `s._module.args', `s._module.check' or `s._module.specialArgs'?";
          mod_user = "The option `_module.extr' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `_module.extra', `_module.args' or `_module.check'?";
          attrv = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      a = 1;\n      b = 2;\n      c = [\n        1\n    ...\n\nDid you mean `x'?";
          deep = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      q = {\n        r = 1;\n      };\n    }\n\nDid you mean `x'?";
          mkif = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      _type = \"if\";\n      condition = false;\n      content = 1;\n    }\n\nDid you mean `x'?";
          mkdef = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      _type = \"override\";\n      content = 1;\n      priority = 1000;\n    }\n\nDid you mean `x'?";
          mkmerge = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `x'?";
          mkover = "The option `y' does not exist. Definition values:\n- In `/virtual/e.nix': 2\n\nDid you mean `x'?";
          v_str = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    ''\n      a\n      b''\n\nDid you mean `x'?";
          v_strq = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': \"he said \\\"hi\\\" \\\\ \\\${x}\"\n\nDid you mean `x'?";
          v_strml = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    ''\n      line1\n      line''' two''\${z}\n    ''\n\nDid you mean `x'?";
          v_strmlnt = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    ''\n      line1\n      line2''\n\nDid you mean `x'?";
          v_emptyset = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': { }\n\nDid you mean `x'?";
          v_emptylist = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': [ ]\n\nDid you mean `x'?";
          v_fn = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': <function>\n\nDid you mean `x'?";
          v_fnargs = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': <function, args: {a, b?}>\n\nDid you mean `x'?";
          v_functor = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': <function>\n\nDid you mean `x'?";
          v_functorargs = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': <function, args: {a}>\n\nDid you mean `x'?";
          v_drv = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': <derivation hello-1.0>\n\nDid you mean `x'?";
          v_float = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': 1.5\n\nDid you mean `x'?";
          v_int = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': 7\n\nDid you mean `x'?";
          v_null = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': null\n\nDid you mean `x'?";
          v_bool = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': true\n\nDid you mean `x'?";
          v_long = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      a = 1;\n      b = 2;\n      c = 3;\n      d = 4;\n    ...\n\nDid you mean `x'?";
          v_five = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      a = 1;\n      b = 2;\n      c = 3;\n    }\n\nDid you mean `x'?";
          v_six = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      a = 1;\n      b = 2;\n      c = 3;\n      d = 4;\n    ...\n\nDid you mean `x'?";
          v_deep11 = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      a = {\n        b = {\n          c = {\n            d = {\n    ...\n\nDid you mean `x'?";
          v_deeplist = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    [\n      [\n        [\n          [\n            [\n    ...\n\nDid you mean `x'?";
          v_cyc = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      self = {\n        self = {\n          self = {\n            self = {\n    ...\n\nDid you mean `x'?";
          v_names = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      \"\\$z\" = 6;\n      \"9x\" = 3;\n      \"a.b\" = 1;\n      \"if\" = 2;\n    ...\n\nDid you mean `x'?";
          v_listsets = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    [\n      {\n        a = 1;\n      }\n      \"s\"\n    ...\n\nDid you mean `x'?";
          v_throwin = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix'\n\nDid you mean `x'?";
          v_listthrowin = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix'\n\nDid you mean `x'?";
          v_special = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      __toString = <function>;\n      v = 1;\n    }\n\nDid you mean `x'?";
          v_nestdeep = "The option `s.bogus' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      p = {\n        q = [\n          1\n          2\n    ...\n\nDid you mean `s.k'?";
          v_dthrow10 = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix'\n\nDid you mean `x'?";
          v_dthrow11 = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      a = {\n        b = {\n          c = {\n            d = {\n    ...\n\nDid you mean `x'?";
          v_dthrowlist = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    [\n      [\n        [\n          [\n            [\n    ...\n\nDid you mean `x'?";
          vthrow = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix'\n\nDid you mean `x'?";
          vlist = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix'\n\nDid you mean `x'?";
        };
        # The whole message, anchored. A hint paragraph ends in a newline, which nix-unit reads in the
        # thrown message and `ci --tests-error` cannot (it reads stderr, trailing whitespace stripped),
        # so that one newline is optional; the differential sweep holds it byte for byte.
        anchored =
          text:
          if nixpkgsLib.hasSuffix "\n" text then
            "^${nixpkgsLib.escapeRegex (nixpkgsLib.removeSuffix "\n" text)}\n?$"
          else
            "^${nixpkgsLib.escapeRegex text}$";
        # One cell per engine per fixture: the SAME anchored text is expected of this engine and of
        # nixpkgs' `lib.evalModules`, so the parity is asserted by the pair and a nixpkgs bump that
        # moves its text turns the second red. Each is paired with its own live arm: the fixture with
        # `check` off must evaluate.
        genCell = n: {
          expr =
            withControl
              (realize {
                modules = (fixtures gm).${n};
                check = false;
              })
              null
              (realize {
                modules = (fixtures gm).${n};
              });
          expectedError = {
            type = "ThrownError";
            msg = anchored expect.${n};
          };
        };
        npCell = n: {
          expr =
            withControl
              (builtins.deepSeq
                (nixpkgsLib.evalModules {
                  modules = (fixtures nixpkgsLib).${n} ++ [ { _module.check = false; } ];
                }).config
                null
              )
              null
              (builtins.deepSeq (nixpkgsLib.evalModules { modules = (fixtures nixpkgsLib).${n}; }).config null);
          expectedError = {
            type = "ThrownError";
            msg = anchored expect.${n};
          };
        };
      in
      builtins.listToAttrs (
        builtins.concatMap (n: [
          {
            name = "test-${n}-engine";
            value = genCell n;
          }
          {
            name = "test-${n}-nixpkgs";
            value = npCell n;
          }
        ]) (builtins.attrNames expect)
      );

    # The undeclared-option refusal names ONE definition's file, as nixpkgs' `showDefs [ firstDef ]`
    # does: the root's LAST module definition of a name, a submodule's FIRST, and
    # among several names the first by NAME across a level's own keys and declared groups. Every
    # cell pairs its refusal with the same evaluation minus the offending definition (a live arm).
    flake.testsError.undeclared-file =
      let
        declX = {
          _file = "/virtual/decl.nix";
          options.x = gm.mkOption {
            type = t.int;
            default = 0;
          };
        };
        declSub = {
          _file = "/virtual/decl.nix";
          options.s = gm.mkOption {
            type = t.submodule {
              options.k = gm.mkOption {
                type = t.int;
                default = 0;
              };
            };
            default = { };
          };
        };
        declGrp = {
          _file = "/virtual/decl.nix";
          options.a.k = gm.mkOption {
            type = t.int;
            default = 0;
          };
          options.x = gm.mkOption {
            type = t.int;
            default = 0;
          };
        };
        declDeep = {
          _file = "/virtual/decl.nix";
          options.a.b.k = gm.mkOption {
            type = t.int;
            default = 0;
          };
        };
        at = file: config: {
          _file = "/virtual/${file}.nix";
          inherit config;
        };
        refuse =
          base: mods:
          withControl (realize { modules = base; }) null (realize {
            modules = base ++ mods;
          });
        msg =
          opt: file: tail:
          "^The option `${opt}' does not exist\\. Definition values:\n- In `/virtual/${file}\\.nix'${tail}$";
      in
      {
        test-one-definition-names-its-file = {
          expr = refuse [ declX ] [ (at "d" { y = 1; }) ];
          expectedError = {
            type = "ThrownError";
            msg = msg "y" "d" ": 1\n\nDid you mean `x'\\?";
          };
        };
        # At the root nixpkgs names the LAST module's definition.
        test-root-two-files-names-the-last-module = {
          expr =
            refuse
              [ declX ]
              [
                (at "d" { y = 1; })
                (at "e" { y = 2; })
              ];
          expectedError = {
            type = "ThrownError";
            msg = msg "y" "e" ": 2\n\nDid you mean `x'\\?";
          };
        };
        test-root-three-files-names-the-last-module = {
          expr =
            refuse
              [ declX ]
              [
                (at "f" { y = 3; })
                (at "e" { y = 2; })
                (at "d" { y = 1; })
              ];
          expectedError = {
            type = "ThrownError";
            msg = msg "y" "d" ": 1\n\nDid you mean `x'\\?";
          };
        };
        test-submodule-key-names-its-file = {
          expr = refuse [ declSub ] [ (at "d" { s.bogus = 1; }) ];
          expectedError = {
            type = "ThrownError";
            msg = msg "s\\.bogus" "d" ": 1\n\nDid you mean `s.k'\\?";
          };
        };
        # In a submodule nixpkgs names the FIRST definition, the reverse of the root.
        test-submodule-two-files-names-the-first-module = {
          expr =
            refuse
              [ declSub ]
              [
                (at "d" { s.bogus = 1; })
                (at "e" { s.bogus = 2; })
              ];
          expectedError = {
            type = "ThrownError";
            msg = msg "s\\.bogus" "d" ": 1\n\nDid you mean `s.k'\\?";
          };
        };
        # A path module is named by the `_file` its own content sets.
        test-path-module-is-named-by-its-own-file = {
          expr = refuse [ declX ] [ ./tests/_fixtures/own-file-bogus.nix ];
          expectedError = {
            type = "ThrownError";
            msg = "^The option `bogus' does not exist\\. Definition values:\n- In `/real/PF\\.nix': 1\n\nDid you mean `x'\\?$";
          };
        };
        # The head is the first by NAME across a level's own keys and declared groups, as nixpkgs'
        # `head merged.unmatchedDefns`: group `a` sorts before the root key `z`, so `a.bogus` is named
        # (file d), where the own-keys-first order named `z` (file e).
        test-group-sorting-before-an-own-key-is-named-first = {
          expr =
            refuse
              [ declGrp ]
              [
                (at "d" { a.bogus = 1; })
                (at "e" { z = 2; })
              ];
          expectedError = {
            type = "ThrownError";
            msg = msg "a\\.bogus" "d" ": 1\n\nDid you mean `a.k'\\?";
          };
        };
        test-own-key-sorting-before-a-group-is-named-first = {
          expr =
            refuse
              [ declGrp ]
              [
                (at "d" { a.bogus = 1; })
                (at "e" { "0" = 2; })
              ];
          expectedError = {
            type = "ThrownError";
            msg = msg "\"0\"" "e" ": 2\n\nDid you mean `a' or `x'\\?";
          };
        };
        # The same order one level down: group `b` sorts before the own key `m` inside `a`.
        test-nested-group-sorting-before-an-own-key-is-named-first = {
          expr =
            refuse
              [ declDeep ]
              [
                (at "d" {
                  a.m = 1;
                  a.b.q = 2;
                })
              ];
          expectedError = {
            type = "ThrownError";
            msg = msg "a\\.b\\.q" "d" ": 2\n\nDid you mean `a.b.k'\\?";
          };
        };
        # nixpkgs renders the value under `tryEval` and omits it when that throws, so a `throw` in
        # the misplaced key's value never replaces the refusal that names the key (ADR-0025 item 1).
        test-a-throwing-value-is-omitted-and-the-key-is-still-named = {
          expr = refuse [ declX ] [ (at "d" { y = throw "VALUEBOOM"; }) ];
          expectedError = {
            type = "ThrownError";
            msg = msg "y" "d" "\n\nDid you mean `x'\\?";
          };
        };
      };

    # A raw foreign container named like gen's `listOf` whose payload names MORE than the element
    # (`attrsWith`'s shape) is not read whole, so the container relation does not hand the pair to its
    # `binOp` (`interface.joinCarriedInStatedRelation`): it refuses by name, as it did before that rule,
    # and does not abort on the payload key it never offered. `tryEval` cannot tell the two apart.
    flake.testsError.mixed-container-redeclaration =
      let
        np = nixpkgsLib;
        lazyList = np.mkOptionType {
          name = "listOf";
          description = "lazyList";
          check = builtins.isList;
          merge = (np.types.listOf np.types.int).merge;
          functor = {
            name = "listOf";
            wrapped = null;
            payload = {
              elemType = np.types.int;
              lazy = true;
            };
            type =
              p:
              np.mkOptionType {
                name = "listOf";
                description = if p.lazy then "lazy" else "strict";
                check = builtins.isList;
                merge = (np.types.listOf np.types.int).merge;
                functor = lazyList.functor // {
                  payload = p;
                };
                nestedTypes.elemType = p.elemType;
              };
            binOp =
              a: b:
              let
                m = a.elemType.typeMerge b.elemType.functor;
              in
              if m == null then
                null
              else
                {
                  elemType = m;
                  lazy = a.lazy;
                };
          };
          nestedTypes.elemType = np.types.int;
        };
      in
      {
        test-extra-payload-partner-first-refuses-by-name = {
          expr =
            (gm.evalModuleTree { } [
              { options.x = gm.mkOption { type = lazyList; }; }
              { options.x = gm.mkOption { type = t.listOf t.int; }; }
            ]).options.x.type.description;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `x' is declared with types that do not merge \\(`listOf' and a partner that states no element type of its own\\); declared in <unknown-file>, <unknown-file>$";
          };
        };
      };

    # A mixed `attrsOf` pair whose join refuses states the ELEMENT pair's reason, as the same
    # pair under `listOf` does (the control): the partner's element is read through the embedding
    # (`interface.embeddedOffered`), so "a partner that states no element type of its own" would be false.
    flake.testsError.mixed-embedded-redeclaration =
      let
        np = nixpkgsLib.types;
        decl =
          Ts:
          (gm.evalModuleTree { } (map (T: { options.x = gm.mkOption { type = T; }; }) Ts))
          .options.x.type.description;
        reason =
          ctor:
          "^gen-merge: option `x' is declared with types that do not merge \\(`${ctor}' over `int' and `${ctor}' over `str', whose element types do not merge: `int' and `str'\\); declared in <unknown-file>, <unknown-file>$";
      in
      {
        test-attrs-element-mismatch-states-the-element-pair = {
          expr = decl [
            (np.attrsOf np.str)
            (t.attrsOf t.int)
          ];
          expectedError = {
            type = "ThrownError";
            msg = reason "attrsOf";
          };
        };
        test-control-list-element-mismatch-states-the-element-pair = {
          expr = decl [
            (np.listOf np.str)
            (t.listOf t.int)
          ];
          expectedError = {
            type = "ThrownError";
            msg = reason "listOf";
          };
        };
      };

    # The refusals of the leaf relation NAME their partner, in both declaration orders. A gen
    # leaf beside a foreign partner keyed under no embedding is refused naming that partner (`int`),
    # never as "a `str' partner": this is the one observable of `keyedUnderEmbedding`'s name test, since
    # a declined embedding join is refused either way. A partner keyed under the embedding whose relation
    # declines the join (`str` with a payload, a stricter check) and a constrained `pathWith`
    # (`pathInStore`) are each refused by the embedding's own reason. A gen leaf beside a SAME-KEYED
    # partner stating a payload is refused naming the payload, in both orders.
    flake.testsError.leaf-embedding-refusal =
      let
        np = nixpkgsLib.types;
        strict = nixpkgsLib.mkOptionType {
          name = "str";
          check = x: builtins.isString x && x != "x";
          merge = nixpkgsLib.options.mergeEqualOption;
          functor = np.defaultFunctor "str" // {
            payload.strict = true;
            binOp = _a: _b: null;
          };
        };
        declared =
          Ts: v:
          builtins.deepSeq
            (gm.evalModuleTree { } (map (T: { options.o = gm.mkOption { type = T; }; }) Ts ++ [ { o = v; } ]))
            .config
            null;
        refusal = reason: {
          type = "ThrownError";
          msg = "^gen-merge: option `o' is declared with types that do not merge \\(${reason}\\); declared in <unknown-file>, <unknown-file>$";
        };
        pairs = {
          another-key = {
            g = t.str;
            p = np.int;
            v = "s";
            reason = "`string' and `int'";
          };
          declined-join = {
            g = t.str;
            p = strict;
            v = "x";
            reason = "`string' and a `str' partner whose relation declines the join";
          };
          same-key-payload = {
            g = t.int;
            p = nixpkgsLib.mkOptionType {
              name = "int";
              check = x: builtins.isInt x && x != 7;
              merge = nixpkgsLib.options.mergeEqualOption;
              functor = np.defaultFunctor "int" // {
                payload.strict = true;
                binOp = _a: _b: null;
              };
            };
            v = 7;
            reason = "`int' and a `int' partner stating a payload, which a leaf does not";
          };
          constrained-payload = {
            g = t.path;
            p = np.pathInStore;
            v = "/s";
            reason = "`path' and a `path' partner whose payload is not this type's embedding";
          };
        };
      in
      builtins.listToAttrs (
        builtins.concatMap (
          name:
          let
            P = pairs.${name};
          in
          [
            {
              name = "test-${name}-partner-first-names-the-partner";
              value = {
                expr = declared [
                  P.p
                  P.g
                ] P.v;
                expectedError = refusal P.reason;
              };
            }
            {
              name = "test-${name}-gen-first-names-the-partner";
              value = {
                expr = declared [
                  P.g
                  P.p
                ] P.v;
                expectedError = refusal P.reason;
              };
            }
          ]
        ) (builtins.attrNames pairs)
      );
    # A mixed `submodule`/`partialSubmodule` redeclaration refuses by name, naming both
    # constructors, in both orders. The catchable form and the identity cells are ./tests/partial-submodule.nix.
    flake.testsError.partial-submodule =
      let
        lopt = {
          options.l = gm.mkOption {
            type = t.listOf t.str;
            default = [ ];
          };
        };
        bopt = {
          options.b = gm.mkOption {
            type = t.bool;
            default = false;
          };
        };
        mixed =
          first: second:
          builtins.deepSeq
            (gm.evalModuleTree { } [
              { options.x = gm.mkOption { type = first lopt; }; }
              { options.x = gm.mkOption { type = second bopt; }; }
              { x.l = gm.mkForce [ "a" ]; }
            ]).config.x
            null;
        refusal = pair: {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(${pair}\\); declared in <unknown-file>, <unknown-file>$";
        };
      in
      {
        test-mixed-submodule-first-refuses-naming-both = {
          expr = mixed t.submodule gm.partialSubmodule;
          expectedError = refusal "`submodule' and `partialSubmodule'";
        };
        test-mixed-partial-first-refuses-naming-both = {
          expr = mixed gm.partialSubmodule t.submodule;
          expectedError = refusal "`partialSubmodule' and `submodule'";
        };
      };
    # The stratum-1 door reads the value path's declarations, so it refuses what that
    # path refuses: a gen-typed declaration whose presence reads `config` (ADR-0033's kept refusal), and a
    # throwing sibling the guard's spine walk forces, as nixpkgs' `.options` does. The served cells are
    # ./tests/declared-options-door.nix.
    flake.testsError.declared-options-door = {
      test-a-gen-declaration-whose-presence-reads-config-refuses = {
        expr =
          builtins.attrNames
            (gm.declaredOptions { } [
              {
                options.b = gm.mkOption {
                  type = t.bool;
                  default = true;
                };
              }
              (
                { config, ... }:
                {
                  options.c =
                    if config.b then
                      {
                        d = gm.mkOption {
                          type = t.int;
                          default = 1;
                        };
                      }
                    else
                      { };
                }
              )
            ]).c;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a module read `config' while its own declarations were being folded, and the declaration stratum does not consume the value stratum's output";
        };
      };
      test-a-throwing-sibling-declaration-refuses-the-door = {
        expr =
          (gm.declaredOptions { } [
            {
              options.a = gm.mkOption {
                type = t.int;
                default = 0;
              };
              options.b = throw "LAZY";
            }
          ]).a.loc;
        expectedError = {
          type = "ThrownError";
          msg = "^LAZY$";
        };
      };
    };
    # The check passes keep every refusal. The value cells are
    # ./tests/check-pass-sharing.nix.
    flake.testsError.check-pass-sharing = {
      # The orphan refusal skips its grouping only where every key of every definition is declared,
      # so an undeclared key beside a declared one in the same definition still refuses. A test that
      # asked whether ANY key were declared would admit this set silently.
      test-an-undeclared-key-beside-a-declared-one-refuses = {
        expr =
          (gm.evalModuleTree { } [
            {
              _file = "/real/D.nix";
              options.g.h = gm.mkOption {
                type = t.int;
                default = 0;
              };
            }
            {
              _file = "/real/F.nix";
              config.g.h = 1;
              config.g.zz = 2;
            }
          ]).config.g.h;
        expectedError = {
          type = "ThrownError";
          msg = "^The option `g\\.zz' does not exist\\. Definition values:\n- In `/real/F\\.nix': 2\n\nDid you mean `g\\.h'\\?$";
        };
      };
      # Two throwing declarations: the misuse walk copies every group per key, so the first key in
      # key order across the modules refuses (`a`, declared second), not the first module's.
      test-two-throwing-declarations-refuse-in-key-order = {
        expr =
          (gm.evalModuleTree { } [
            { options.b = throw "B"; }
            { options.a = throw "A"; }
          ]).config.a;
        expectedError = {
          type = "ThrownError";
          msg = "^A$";
        };
      };
    };
    # A `nests.declAt` read on a definition a threaded foreign split's merge built refuses BY NAME
    # (ADR-0034: no structural identity, a named refusal on demand). The shapes: the
    # nest chain and a step-free wrapper over a lazy `attrsWith` (`wlazy`), under the stock, a
    # reversing and an attrset-`file`-writing merge, in both module orders; and a foreign `coercedTo`
    # over nixpkgs' and over gen's own `attrsOf`, whose element definitions the wrapper's merge builds.
    # Two threaded levels, with the attrset-`file` merge at the inner and at the outer one.
    # A stock `attrsWith` with a non-default placeholder, which is not recognised and so threads with no
    # wrapper and no override; its default-placeholder control is served in `ci/tests`.
    # Catchability and the served controls are `ci/tests/foreign-split-def-record.nix`.
    flake.testsError.foreign-split-def-record =
      let
        fsdr = import ./tests/_fixtures/foreign-split-def-record.nix { inherit genMerge nixpkgsLib; };
        fsdrRefusal = fsdrRefusalOf "coercedTo";
        fsdrRefusalOf =
          container:
          "^gen-merge: `declAt': option `xs.*': the definition at `xs.*' was built by the foreign merge of `${container}', which hands each definition only `\\{ file; value; }' and states no declaring position, so it has no declaration address$";
      in
      {
        test-declat-refused-nest-stock-ab = {
          expr = builtins.deepSeq (fsdr.addresses "nest" "stock" "at" "ab") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-nest-stock-ba = {
          expr = builtins.deepSeq (fsdr.addresses "nest" "stock" "at" "ba") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-nest-rev-ab = {
          expr = builtins.deepSeq (fsdr.addresses "nest" "rev" "at" "ab") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-nest-rev-ba = {
          expr = builtins.deepSeq (fsdr.addresses "nest" "rev" "at" "ba") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-nest-fileset-ab = {
          expr = builtins.deepSeq (fsdr.addresses "nest" "fileset" "at" "ab") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-nest-fileset-ba = {
          expr = builtins.deepSeq (fsdr.addresses "nest" "fileset" "at" "ba") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-wlazy-stock-ab = {
          expr = builtins.deepSeq (fsdr.addresses "wlazy" "stock" "at" "ab") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-wlazy-stock-ba = {
          expr = builtins.deepSeq (fsdr.addresses "wlazy" "stock" "at" "ba") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-wlazy-rev-ab = {
          expr = builtins.deepSeq (fsdr.addresses "wlazy" "rev" "at" "ab") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-wlazy-rev-ba = {
          expr = builtins.deepSeq (fsdr.addresses "wlazy" "rev" "at" "ba") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-wlazy-fileset-ab = {
          expr = builtins.deepSeq (fsdr.addresses "wlazy" "fileset" "at" "ab") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-wlazy-fileset-ba = {
          expr = builtins.deepSeq (fsdr.addresses "wlazy" "fileset" "at" "ba") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-ncoatt-stock-ab = {
          expr = builtins.deepSeq (fsdr.addresses "ncoatt" "stock" "at" "ab") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-nest2i-fileset-ab = {
          expr = builtins.deepSeq (fsdr.addresses "nest2i" "fileset" "at" "ab") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-nest2i-fileset-ba = {
          expr = builtins.deepSeq (fsdr.addresses "nest2i" "fileset" "at" "ba") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-nest2o-fileset-ab = {
          expr = builtins.deepSeq (fsdr.addresses "nest2o" "fileset" "at" "ab") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-nest2o-fileset-ba = {
          expr = builtins.deepSeq (fsdr.addresses "nest2o" "fileset" "at" "ba") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
        test-declat-refused-awuser-stock-ab = {
          expr = builtins.deepSeq (fsdr.addresses "awuser" "stock" "at" "ab") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusalOf "attrsOf";
          };
        };
        test-declat-refused-awuser-stock-ba = {
          expr = builtins.deepSeq (fsdr.addresses "awuser" "stock" "at" "ba") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusalOf "attrsOf";
          };
        };
        test-declat-refused-ncogatt-stock-ab = {
          expr = builtins.deepSeq (fsdr.addresses "ncogatt" "stock" "at" "ab") null;
          expectedError = {
            type = "ThrownError";
            msg = fsdrRefusal;
          };
        };
      };

    # THE IMPORT DOOR CARRIES ONLY A gen-merge COMPLETION (`interface.carriedCopy`). Each copy below states
    # `verify` and is declared beside its twin, so the door's choice reaches the merge: carried, a record that is
    # not a gen-merge completion publishes gen-types' two-argument `check` and the declaration aborts uncatchably
    # (`expected a Boolean`), or a relation-less record is served as the twin's equal; imported, it is unminted
    # and the merge refuses it by name. Live control: `carried-copy-door`'s gen-merge verify copy serves.
    flake.testsError.carried-copy-door =
      let
        rejA = v: if v == "a" then "no" else null;
        twin = t.enum "e" [
          "a"
          "b"
        ];
        raw = genTypes.enum "e" [
          "a"
          "b"
        ];
        beside =
          ty:
          let
            p =
              (gm.evalModuleTree { } [
                { options.p = gm.mkOption { type = gm.mkOptionType (ty // { verify = rejA; }); }; }
                { options.p = gm.mkOption { type = twin; }; }
                { p = "b"; }
              ]).config.p;
          in
          builtins.deepSeq p p;
        refusal =
          why:
          "^gen-merge: option `p' is declared with types that do not merge \\(`e' and `e', ${why}\\); declared in <unknown-file>, <unknown-file>$";
        uncomparable = refusal "two separately constructed `mkOptionType' types of one name whose checks are caller-supplied functions and cannot be compared";
        unreconciled = refusal "which mint to different constructions and carry no readable component values to reconcile";
      in
      {
        # a raw gen-types record: RED (the abort) where carried
        test-a-raw-gen-types-verify-copy-is-refused-by-name = {
          expr = beside raw;
          expectedError = {
            type = "ThrownError";
            msg = uncomparable;
          };
        };
        # a raw record that ties its own stamp and borrows gen-merge's relation: RED (the abort) where the
        # admission takes `typeMergeRel` for a gen-merge completion without asking its check witness
        test-a-forged-stamp-borrowing-a-relation-is-refused-by-name = {
          expr = beside (
            let
              s = raw // {
                inherit (twin) typeMergeRel;
                __typeSelf = _: s;
              };
            in
            s
          );
          expectedError = {
            type = "ThrownError";
            msg = unreconciled;
          };
        };
        # a gen-merge record stating no relation, its stamp tied to itself: RED (served) where the admission
        # does not ask `typeMergeRel`
        test-a-relation-less-copy-is-refused-by-name = {
          expr = beside (
            let
              s = builtins.removeAttrs twin [ "typeMergeRel" ] // {
                __typeSelf = _: s;
              };
            in
            s
          );
          expectedError = {
            type = "ThrownError";
            msg = unreconciled;
          };
        };
        # a verify copy of a record that does not evaluate its own roles, forging `nestedTypes` too: its
        # own-evaluation fields are compared there, so it is imported and its join with its completion is
        # refused as the same forgery without `verify` is; RED (served) where the admission tolerates them on
        # every record
        test-a-verify-copy-forging-nested-types-is-refused-by-name =
          let
            base = t.attrsOf t.int;
            p =
              (gm.evalModuleTree { } [
                {
                  options.p = gm.mkOption {
                    type = gm.mkOptionType (
                      base
                      // {
                        verify = _: null;
                        nestedTypes.elemType = t.str;
                      }
                    );
                  };
                }
                { options.p = gm.mkOption { type = base; }; }
                { p.a = 1; }
              ]).config.p;
          in
          {
            expr = builtins.deepSeq p p;
            expectedError = {
              type = "ThrownError";
              msg = "^gen-merge: option `p' is declared with types that do not merge \\(`attrsOf' over `int' and a partner over `int' whose own relation does not join this one's parameters\\); declared in <unknown-file>, <unknown-file>$";
            };
          };
      };
    # A gen-merge completion crossing `mkOptionType` as itself (ci/tests/gen-container-door.nix). A copy whose
    # `check` rejects `a = 1` keeps it through the door, so the planted value is refused by name, where nixpkgs drops
    # the check and serves it. An element that only offers a gen nesting type through its functor payload is refused
    # with the walk's own text where the option is bound, `null` included. RED (each): the door's construction
    # refusal, not these texts.
    flake.testsError.gen-container-door =
      let
        sub = t.submodule { options.a = gm.mkOption { type = t.int; }; };
        p = v: v == null || (v.a or 0) != 1;
        read =
          ty: defs:
          let
            x =
              (gm.evalModuleTree { } (
                [
                  {
                    options.x = gm.mkOption {
                      type = gm.mkOptionType ty;
                      default = null;
                    };
                  }
                ]
                ++ defs
              )).config.x;
          in
          builtins.deepSeq x x;
        notOfType = "gen-merge: a definition for option `x' is not of type `null or \\(submodule\\)'.*";
        offersOnly = {
          name = "fwd";
          check = builtins.isAttrs;
          merge = loc: defs: sub.merge loc defs;
          functor = {
            name = "fwd";
            payload.elemType = sub;
            binOp = _: _: null;
            type = _: null;
            wrapped = null;
          };
          inherit (sub) getSubOptions getSubModules;
          substSubModules = _: sub;
        };
      in
      {
        test-a-check-copy-keeps-its-check-through-the-door = {
          expr = read (
            let
              b = t.nullOr sub;
            in
            b // { check = v: b.check v && p v; }
          ) [ { x.a = 1; } ];
          expectedError = {
            type = "ThrownError";
            msg = notOfType;
          };
        };
        test-an-add-check-keeps-its-check-through-the-door = {
          expr = read (nixpkgsLib.types.addCheck (t.nullOr sub) p) [ { x.a = 1; } ];
          expectedError = {
            type = "ThrownError";
            msg = notOfType;
          };
        };
        test-an-element-offering-a-nesting-type-is-refused-where-the-option-is-bound = {
          expr = read (t.nullOr offersOnly) [ ];
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: `evalModuleTree' at option `x': the option type `fwd' offers a type declaring a gen nesting type to merge on \\(its functor payload's `elemType'\\) but states no element it carries.*$";
          };
        };
      };
    # A nixpkgs leaf through either `mkOptionType` door beside gen's own leaf (ci/tests/leaf-door.nix) keeps the door
    # partner's own check: a value it rejects is refused by name, where nixpkgs drops the check and serves it. RED
    # (each): the leaf relation's refusal of the pair, "`string' and `str'" and its kin, not these texts.
    flake.testsError.leaf-door =
      let
        np = nixpkgsLib.types;
        read =
          ts: v:
          let
            x =
              (gm.evalModuleTree { } (map (ty: { options.x = gm.mkOption { type = ty; }; }) ts ++ [ { x = v; } ]))
              .config.x;
          in
          builtins.deepSeq x x;
        notOfType = ty: "^gen-merge: a definition for option `x' is not of type `${ty}'.*$";
        checkedStr = np.addCheck np.str (s: s != "bad");
        checkedEnum = np.addCheck (np.enum [
          "a"
          "b"
        ]) (v: v != "b");
        checkedNumber = np.addCheck np.number (x: x > 0);
      in
      {
        test-a-checked-str-through-the-door-keeps-its-check = {
          expr = read [ (gm.mkOptionType checkedStr) t.str ] "bad";
          expectedError = {
            type = "ThrownError";
            msg = notOfType "string";
          };
        };
        test-a-checked-str-through-the-door-declared-second-keeps-its-check = {
          expr = read [ t.str (gm.mkOptionType checkedStr) ] "bad";
          expectedError = {
            type = "ThrownError";
            msg = notOfType "string";
          };
        };
        test-a-checked-str-through-the-types-door-keeps-its-check-in-either-order = {
          expr = read [ (gm.types.mkOptionType checkedStr) t.str ] "bad";
          expectedError = {
            type = "ThrownError";
            msg = notOfType "string";
          };
        };
        test-a-checked-enum-through-the-door-keeps-its-check = {
          expr = read [
            (gm.mkOptionType checkedEnum)
            (t.enum "e" [
              "a"
              "b"
            ])
          ] "b";
          expectedError = {
            type = "ThrownError";
            msg = notOfType "one of \"a\", \"b\"";
          };
        };
        test-a-checked-number-through-the-door-keeps-its-check = {
          expr = read [ (gm.mkOptionType checkedNumber) t.number ] (-1);
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `x' is not of type `signed integer or floating point number'\\. TypeError: a definition is rejected by the check of another declaration of this option.*$";
          };
        };
      };
    # Three and four declarations through the door (ci/tests/leaf-door.nix): a checked partner's check is kept at every
    # step of the fold, a held step included, so the value it rejects is refused by name, where nixpkgs drops the check
    # and serves it. RED (each): the held step's join answered past the meet and served the value; `int' `[C, G, N]'
    # and the four-declaration cells were served on main before the leaf guards. An answer stating `holds` where
    # neither operand does (an author's `typeMerge` forging it, or answering a held record gen met) is met too:
    # RED where the step took such an answer as already met.
    flake.testsError.leaf-door-held-step =
      let
        np = nixpkgsLib.types;
        read =
          ts: v:
          let
            x =
              (gm.evalModuleTree { } (map (ty: { options.x = gm.mkOption { type = ty; }; }) ts ++ [ { x = v; } ]))
              .config.x;
          in
          builtins.deepSeq x x;
        notOfType = ty: "^gen-merge: a definition for option `x' is not of type `${ty}'.*$";
        door = gm.mkOptionType;
        str = {
          C = door (np.addCheck np.str (s: s != "bad"));
          D = door (np.addCheck np.str (s: s != "worse"));
          N = door np.str;
          G = t.str;
        };
        abc = [
          "a"
          "b"
          "c"
        ];
        enum = {
          C = door (np.addCheck (np.enum abc) (v: v != "b"));
          N = door (np.enum abc);
          G = t.enum "e" abc;
        };
        int = {
          C = door (np.addCheck np.int (x: x > 0));
          N = door np.int;
          G = t.int;
        };
        declared =
          ts:
          (gm.evalModuleTree { } (map (ty: { options.x = gm.mkOption { type = ty; }; }) ts)).options.x.type;
        checkedStr = np.addCheck np.str (s: s != "bad");
        forged = np.str // {
          typeMerge = _: np.str // { holds = true; };
        };
        laundered = np.str // {
          typeMerge =
            _:
            declared [
              str.D
              str.N
            ];
        };
      in
      {
        test-a-checked-str-kept-past-a-held-step-before-gen-str = {
          expr = read [ str.C str.N str.G ] "bad";
          expectedError = {
            type = "ThrownError";
            msg = notOfType "string";
          };
        };
        test-a-checked-str-kept-past-a-held-step-after-gen-str = {
          expr = read [ str.C str.G str.N ] "bad";
          expectedError = {
            type = "ThrownError";
            msg = notOfType "string";
          };
        };
        test-a-checked-str-kept-among-door-returns-alone = {
          expr = read [ str.C str.D str.N ] "bad";
          expectedError = {
            type = "ThrownError";
            msg = notOfType "string";
          };
        };
        test-a-checked-str-kept-in-four-declarations-gen-first = {
          expr = read [ str.G str.C str.D str.N ] "bad";
          expectedError = {
            type = "ThrownError";
            msg = notOfType "string";
          };
        };
        test-a-second-checked-str-kept-in-four-declarations = {
          expr = read [ str.D str.G str.C str.N ] "worse";
          expectedError = {
            type = "ThrownError";
            msg = notOfType "string";
          };
        };
        test-a-checked-enum-kept-past-a-held-step = {
          expr = read [ enum.C enum.N enum.G ] "b";
          expectedError = {
            type = "ThrownError";
            msg = notOfType "one of \"a\", \"b\", \"c\"";
          };
        };
        test-a-checked-int-kept-past-a-held-step-after-gen-int = {
          expr = read [ int.C int.G int.N ] (-1);
          expectedError = {
            type = "ThrownError";
            msg = notOfType "signed integer";
          };
        };
        test-a-checked-int-kept-past-a-held-step-before-gen-int = {
          expr = read [ int.C int.N int.G ] (-1);
          expectedError = {
            type = "ThrownError";
            msg = notOfType "signed integer";
          };
        };
        test-a-checked-str-kept-past-a-forged-held-answer = {
          expr = read [ checkedStr forged ] "bad";
          expectedError = {
            type = "ThrownError";
            msg = notOfType "string";
          };
        };
        test-a-checked-str-kept-past-a-laundered-held-answer = {
          expr = read [ checkedStr laundered ] "bad";
          expectedError = {
            type = "ThrownError";
            msg = notOfType "string";
          };
        };
      };
    # A construction's certificate (`typeMergeRel.exact`) excuses an operand only where the answer carries it: the
    # answer is the operand's own construction (its check witness), or a fresh join: one stating parameters that is no
    # operand's own construction (ci/tests/author-check-certification.nix serves what every check admits). Each value
    # below is rejected by one declaration's own check and nixpkgs serves it. RED (each): the certificate read as "the
    # operand's relation is gen's", so an author record reusing gen's relation, a gen record holding another
    # construction's relation, or a second construction of the same name had its check dropped and the value served;
    # driven red per read (`metWith`'s first test, its `mayOwe`, `mergeTypesBy`'s inline test), each alone. The
    # `number` and `pathLike` cells: a leaf answer stating a payload is that leaf's own construction, whose payload
    # certifies no other operand. RED (each): any payload-stating answer read as a join, so the borrower's or the
    # same-name construction's check was dropped beside the leaf it names. The two three-declaration cells put the
    # same-name construction between `number` and a wrapper's copy of it: the pair beside it meets, so it is owed
    # through the met accumulator's debt, whose certified set a payload carries whole only as a fresh join. RED
    # (each): that debt arm read the payload alone, so `number`'s own answer carried the construction.
    flake.testsError.author-check-certification =
      let
        np = nixpkgsLib.types;
        read =
          ts: v:
          let
            x =
              (gm.evalModuleTree { } (map (ty: { options.x = gm.mkOption { type = ty; }; }) ts ++ [ { x = v; } ]))
              .config.x;
          in
          builtins.deepSeq x x;
        refused = ty: ts: v: {
          expr = read ts v;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `x' is not of type `${ty}'.*$";
          };
        };
        refusedEntry = ts: v: {
          expr = read ts v;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `x\\.\"\\[definition 1-entry 1\\]\"' is not of type `signed integer'.*$";
          };
        };
        isInt = builtins.isInt;
        author = c: {
          name = "int";
          check = c;
          merge = np.int.merge;
        };
        # An author record reusing gen's relation verbatim over its own check
        borrowing = c: np.mkOptionType (author c) // { inherit (t.int) typeMergeRel; };
        borrow = borrowing (v: isInt v && v < 3);
        auth = author (v: isInt v && v < 3);
        # a check that does not imply `int`
        authS = author (v: v != 3);
        Tc = t.defineType (author (v: isInt v && v != 4));
        Td = t.defineType (author (v: isInt v && v != 7));
        # a gen-witnessed record holding another construction's relation
        xpl = t.defineType authS // {
          inherit (t.int) typeMergeRel;
        };
        gl = t.listOf t.int;
        px = t.listOf (t.defineType authS) // {
          inherit (gl) typeMergeRel;
        };
        # the payload-stating leaves: an author record borrowing each one's relation, and a same-name construction
        bn =
          np.mkOptionType {
            inherit (t.number) name;
            check = v: v != 1;
            inherit (t.number) merge;
          }
          // {
            inherit (t.number) typeMergeRel;
          };
        bp =
          np.mkOptionType {
            inherit (t.pathLike) name;
            check = v: v != "s";
            inherit (t.pathLike) merge;
          }
          // {
            inherit (t.pathLike) typeMergeRel;
          };
        tn = t.defineType {
          inherit (t.number) name;
          check = v: v != 1;
          inherit (t.number) merge;
        };
        tpl = t.defineType {
          inherit (t.pathLike) name;
          check = v: v != "s";
          inherit (t.pathLike) merge;
        };
        number = "signed integer or floating point number";
        # a wrapper's copy of `number`, keeping its check witness
        ac2 = np.addCheck t.number (v: v != 2);
      in
      {
        test-a-borrowed-relation-keeps-its-author-check-after-gen-int = refused "signed integer" [
          t.int
          borrow
        ] 5;
        test-a-borrowed-relation-keeps-its-author-check-before-gen-int = refused "signed integer" [
          borrow
          t.int
        ] 5;
        test-a-borrowed-relation-keeps-its-author-check-under-listof-after =
          refusedEntry
            [
              (t.listOf t.int)
              (t.listOf borrow)
            ]
            [ 5 ];
        test-a-borrowed-relation-keeps-its-author-check-under-listof-before =
          refusedEntry
            [
              (t.listOf borrow)
              (t.listOf t.int)
            ]
            [ 5 ];
        # the same record through the published door, which returns it as itself: a borrowed relation is no completion.
        # The door's return reads as the record raw does, whatever nixpkgs serves. RED: foreignness
        # read from the relation alone, so the door completed the record and published `check` from gen's words, which
        # it states none of, and the value was served.
        test-a-borrowed-relation-through-definetype-keeps-its-author-check-declared-alone = refused "int" [
          (t.defineType borrow)
        ] 5;
        test-a-borrowed-relation-through-definetype-keeps-its-author-check-after-gen-int =
          refused "signed integer"
            [
              t.int
              (t.defineType borrow)
            ]
            5;
        test-a-borrowed-relation-through-definetype-keeps-its-author-check-before-gen-int =
          refused "signed integer"
            [
              (t.defineType borrow)
              t.int
            ]
            5;
        test-a-same-name-definetype-keeps-its-check-before-gen-int = refused "signed integer" [
          (t.defineType auth)
          t.int
        ] 3;
        test-a-same-name-definetype-not-implying-int-keeps-its-check-before-gen-int =
          refused "signed integer"
            [
              (t.defineType authS)
              t.int
            ]
            3;
        test-gen-int-keeps-its-check-before-a-same-name-definetype = refused "int" [
          t.int
          (t.defineType authS)
        ] "s";
        test-a-same-name-definetype-keeps-its-check-under-listof =
          refusedEntry
            [
              (t.listOf (t.defineType auth))
              (t.listOf t.int)
            ]
            [ 3 ];
        test-two-same-name-definetypes-keep-the-first-check = refused "int" [
          Tc
          Td
        ] 4;
        test-two-same-name-definetypes-keep-the-first-check-in-reverse = refused "int" [
          Td
          Tc
        ] 7;
        test-a-transplanted-relation-keeps-its-holder-check-before-gen-int = refused "signed integer" [
          xpl
          t.int
        ] 3;
        test-a-transplanted-relation-keeps-its-holder-check-after-gen-int = refused "signed integer" [
          t.int
          xpl
        ] 3;
        test-two-borrowed-relations-keep-both-author-checks = refused "signed integer" [
          (borrowing (v: isInt v && v != 7))
          (borrowing (v: isInt v && v != 4))
        ] 7;
        test-a-transplanted-container-relation-keeps-its-holder-element-check-declared-first =
          refusedEntry
            [
              px
              gl
            ]
            [ 3 ];
        test-a-borrowed-number-relation-keeps-its-author-check-after-gen-number = refused number [
          t.number
          bn
        ] 1;
        test-a-borrowed-number-relation-keeps-its-author-check-before-gen-number = refused number [
          bn
          t.number
        ] 1;
        test-a-borrowed-pathlike-relation-keeps-its-author-check-after-gen-pathlike = refused "path" [
          t.pathLike
          bp
        ] "s";
        test-a-borrowed-pathlike-relation-keeps-its-author-check-before-gen-pathlike = refused "path" [
          bp
          t.pathLike
        ] "s";
        test-a-same-name-definetype-keeps-its-check-before-gen-number = refused number [
          tn
          t.number
        ] 1;
        test-a-same-name-definetype-keeps-its-check-before-gen-pathlike = refused "path" [
          tpl
          t.pathLike
        ] "s";
        test-a-same-name-definetype-between-an-addcheck-copy-and-gen-number-keeps-its-check =
          refused number
            [
              ac2
              tn
              t.number
            ]
            1;
        test-a-same-name-definetype-between-gen-number-and-an-addcheck-copy-keeps-its-check =
          refused number
            [
              t.number
              tn
              ac2
            ]
            1;
      };
    # nixpkgs' `definition` record (ci/tests/definition-record.nix): a refusal names the RECORD's file,
    # not the enclosing module's, on an option and on a module argument (nixpkgs names `/r/B.nix` and
    # `/r/A.nix` in both). Each has a plain-definition control carrying the same message.
    flake.testsError.definition-record =
      let
        d = file: value: nixpkgsLib.mkDefinition { inherit file value; };
        conflictMsg = "^gen-merge: the option `x' has conflicting definitions:\n- In `/r/B\\.nix': false\n- In `/r/A\\.nix': true$";
        argMsg = "^gen-merge: module argument `foo' \\(`_module\\.args\\.foo'\\) is defined multiple times, and a module argument must be unique; defined in /r/B\\.nix, /r/A\\.nix$";
        conflict =
          a: b:
          builtins.deepSeq
            (gm.evalModuleTree { } [
              { options.x = gm.mkOption { type = t.bool; }; }
              a
              b
            ]).config.x
            null;
        freeformMsg = "^gen-merge: the freeform type is defined with types that do not merge \\(`attrsOf' over `int' and `attrsOf' over `string', whose element types do not merge: `int' and `string'\\); defined in /r/A\\.nix, /r/B\\.nix$";
        freeform =
          a: b:
          builtins.deepSeq
            (gm.evalModuleTree { } [
              a
              b
              { config.k = "v"; }
            ]).config
            null;
        argTwice =
          a: b:
          builtins.deepSeq
            (gm.evalModuleTree { } [
              { options.x = gm.mkOption { }; }
              a
              b
              (
                { foo, ... }:
                {
                  config.x = foo;
                }
              )
            ]).config.x
            null;
      in
      {
        test-a-conflict-names-the-records-files = {
          expr =
            conflict
              {
                _file = "/m/1.nix";
                config.x = d "/r/A.nix" true;
              }
              {
                _file = "/m/2.nix";
                config.x = d "/r/B.nix" false;
              };
          expectedError = {
            type = "ThrownError";
            msg = conflictMsg;
          };
        };
        test-a-conflict-names-the-module-files-control = {
          expr =
            conflict
              {
                _file = "/r/A.nix";
                config.x = true;
              }
              {
                _file = "/r/B.nix";
                config.x = false;
              };
          expectedError = {
            type = "ThrownError";
            msg = conflictMsg;
          };
        };
        test-a-module-argument-twice-names-the-records-files = {
          expr =
            argTwice
              {
                _file = "/m/1.nix";
                config._module.args.foo = d "/r/A.nix" 1;
              }
              {
                _file = "/m/2.nix";
                config._module.args.foo = d "/r/B.nix" 2;
              };
          expectedError = {
            type = "ThrownError";
            msg = argMsg;
          };
        };
        # The freeform type's selection (`resolvedFreeform`) discharges too.
        test-two-freeform-types-name-the-records-files = {
          expr =
            freeform
              {
                _file = "/m/1.nix";
                config._module.freeformType = d "/r/A.nix" (t.attrsOf t.int);
              }
              {
                _file = "/m/2.nix";
                config._module.freeformType = d "/r/B.nix" (t.attrsOf t.str);
              };
          expectedError = {
            type = "ThrownError";
            msg = freeformMsg;
          };
        };
        test-two-freeform-types-name-the-module-files-control = {
          expr =
            freeform
              {
                _file = "/r/A.nix";
                config._module.freeformType = t.attrsOf t.int;
              }
              {
                _file = "/r/B.nix";
                config._module.freeformType = t.attrsOf t.str;
              };
          expectedError = {
            type = "ThrownError";
            msg = freeformMsg;
          };
        };
        test-a-module-argument-twice-names-the-module-files-control = {
          expr =
            argTwice
              {
                _file = "/r/A.nix";
                config._module.args.foo = 1;
              }
              {
                _file = "/r/B.nix";
                config._module.args.foo = 2;
              };
          expectedError = {
            type = "ThrownError";
            msg = argMsg;
          };
        };
      };
    # ★ A STATED EVALUATOR DIVERGENCE (README "Known byte-mode boundaries", the `submodule` bullet).
    # `mkSubmodule`'s sealed `modules` component is the caller's module list, so one function reached
    # through two slots of an option type inside it splits `==`: refused on Nix and Determinate, `true`
    # on Lix. The split cell holds the verdict to the RUNNING evaluator's own `==` on a literal two-slot
    # shape, so it reds on any evaluator whose `typeEq` stops answering as its `==` does; the partner,
    # one bound function in two constructions, is the verdict a closure here would move, `true` ×3.
    flake.testsError.submodule-evaluator-divergence =
      let
        verdict =
          v:
          let
            o = builtins.tryEval (builtins.deepSeq v v);
          in
          if o.success then o.value else "REFUSED";
        teq = a: b: verdict (genTypes.typeEq a b);
        ownEq =
          x: y:
          let
            o = builtins.tryEval (x == y);
          in
          o.success && o.value;
        sl = {
          f = x: x;
        };
        f = sl.f;
        twoSlots = if ownEq { c = sl.f; } { c = sl.f; } then true else "REFUSED";
        sub = m: t.submodule { options.a = gm.mkOption { type = m; }; };
      in
      {
        test-a-function-option-type-by-selection-answers-as-the-evaluator-s-own-identity = {
          expr = teq (sub sl.f) (sub sl.f) == twoSlots;
          expected = true;
        };
        test-a-bound-function-option-type-is-one-submodule = {
          expr = {
            bound = teq (sub f) (sub f);
            self =
              let
                x = sub f;
              in
              teq x x;
          };
          expected = {
            bound = true;
            self = true;
          };
        };
      };

    # A gen nesting record copied with a `verify` is threaded (`../tests/nesting-verify-copy.nix`
    # holds the values): a value only the merged value shows, its field left to the submodule's default, is
    # refused with the copy's own `verify` text at the option, where it was refused by the called fold's "does
    # not evaluate the nested tree". Through `defineType` gen's readers read the `verify` on the merged value as
    # well; the projection a foreign reader asks is not on this path.
    flake.testsError.nesting-verify-copy =
      let
        S = t.submodule {
          options.a = gm.mkOption {
            type = t.int;
            default = 1;
          };
        };
        rejected = v: if (v.a or 2) != 1 then null else "rejected by p";
        opt =
          ty: v:
          (gm.evalModuleTree { } [
            { options.x = gm.mkOption { type = ty; }; }
            { x = v; }
          ]).config.x;
        msg = "^gen-merge: a definition for option `x' is not of the expected type: rejected by p$";
      in
      {
        test-a-verify-copy-of-a-gen-submodule-refuses-a-defaulted-field-by-name = {
          expr = opt (S // { verify = rejected; }) { };
          expectedError = {
            type = "ThrownError";
            inherit msg;
          };
        };
        test-a-verify-copy-of-a-gen-submodule-through-define-type-refuses-by-name = {
          expr = opt (t.defineType (S // { verify = rejected; })) { };
          expectedError = {
            type = "ThrownError";
            inherit msg;
          };
        };
      };
    # A held check below a container that crossed `mkOptionType` is refused by name (`../tests/attrtag-tag-carriage.nix` and `../tests/door-verify-copy.nix` hold the values): a leaf held at a tag
    # or an element, redeclared, is refused with the meet's text at the held option, and a verify copy held below
    # a stock container, declared alone, with the copy's own `verify` text
    flake.testsError.held-check-through-mk-option-type =
      let
        np = nixpkgsLib.types;
        opt =
          ts: v:
          builtins.deepSeq
            (gm.evalModuleTree { } (map (ty: { options.x = gm.mkOption { type = ty; }; }) ts ++ [ { x = v; } ]))
            .config.x
            null;
        tagOf = ty: np.attrTag { t = nixpkgsLib.mkOption { type = ty; }; };
        leaf = np.addCheck np.int (v: v != 1);
        LL = mk: v: opt [ (gm.mkOptionType (mk leaf)) (gm.mkOptionType (mk leaf)) ] v;
        meet = at: {
          type = "ThrownError";
          msg = "^A definition for option `${at}' is not of type `signed integer'[.] Definition values:";
        };
        copy = t.int // {
          verify = v: if v < 10 then null else "the copy rejects ${toString v}";
        };
        A = mk: v: opt [ (gm.mkOptionType (mk copy)) ] v;
        verified = at: {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `${at}' is not of the expected type: the copy rejects 20$";
        };
      in
      {
        test-a-leaf-tag-redeclared-refuses-by-name = {
          expr = LL tagOf { t = 1; };
          expectedError = meet "x[.]t";
        };
        test-a-leaf-tag-in-a-list-redeclared-refuses-by-name = {
          expr = LL (s: np.listOf (tagOf s)) [ { t = 1; } ];
          expectedError = meet "x[.]\"\\[definition 1-entry 1\\]\"[.]t";
        };
        test-a-leaf-tag-in-a-tag-redeclared-refuses-by-name = {
          expr = LL (s: np.attrTag { u = nixpkgsLib.mkOption { type = tagOf s; }; }) { u.t = 1; };
          expectedError = meet "x[.]u[.]t";
        };
        test-a-leaf-list-element-redeclared-refuses-by-name = {
          expr = LL np.listOf [ 1 ];
          expectedError = meet "x[.]\"\\[definition 1-entry 1\\]\"";
        };
        test-a-leaf-attrs-element-redeclared-refuses-by-name = {
          expr = LL np.attrsOf { k = 1; };
          expectedError = meet "x[.]k";
        };
        test-a-verify-copy-in-attrs-of-refuses-by-name = {
          expr = A np.attrsOf { k = 20; };
          expectedError = verified "x[.]k";
        };
        test-a-verify-copy-in-lazy-attrs-of-refuses-by-name = {
          expr = A np.lazyAttrsOf { k = 20; };
          expectedError = verified "x[.]k";
        };
        test-a-verify-copy-in-list-of-refuses-by-name = {
          expr = A np.listOf [ 20 ];
          expectedError = verified "x[.]\"\\[definition 1-entry 1\\]\"";
        };
        test-a-verify-copy-in-null-or-refuses-by-name = {
          expr = A np.nullOr 20;
          expectedError = verified "x";
        };
        test-a-verify-copy-in-either-refuses-by-name = {
          expr = A (s: np.either s np.str) 20;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `x' has definitions no single `either' member accepts [(]`int' rejects ";
          };
        };
      };
    # A non-v2 copy crossing a door is lifted into the v2 protocol (`interface.rebuildClosed.verifiedMerge.lifted`):
    # its check is read on every definition as its `headError`, and the refusal names the
    # definitions it rejects, as nixpkgs' `checkDefsForError` does (`../tests/verify-carriage.nix` holds the values).
    flake.testsError.verify-carriage =
      let
        Xn = t.defineType (
          nixpkgsLib.types.attrs
          // {
            verify = v: if (v.a or 0) < 10 then null else "rejected";
          }
        );
        defs = [
          {
            _file = "def.nix";
            x = 5;
          }
        ];
        msg = "^A definition for option `x' is not of type `attribute set'\\. TypeError: Definition values:[^-]+- In `def\\.nix': 5$";
      in
      {
        test-a-lifted-copy-refusal-names-the-definitions-its-check-rejects-in-nixpkgs = {
          expr =
            (nixpkgsLib.evalModules {
              modules = [ { options.x = nixpkgsLib.mkOption { type = Xn; }; } ] ++ defs;
            }).config.x;
          expectedError = {
            type = "ThrownError";
            inherit msg;
          };
        };
        test-a-lifted-copy-refusal-names-the-definitions-its-check-rejects-in-gen = {
          expr = (gm.evalModuleTree { } ([ { options.x = gm.mkOption { type = Xn; }; } ] ++ defs)).config.x;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `x' is not of type `attribute set'\\. TypeError: Definition values:[^-]+- In `def\\.nix': 5$";
          };
        };
      };
    # A `verify` is read on the settled value through a threaded nixpkgs wrapper and at the meet (ADR-0039: a
    # verify refines the settled value), so a value it rejects is refused by its own text where nixpkgs, which reads no `verify`,
    # serves it. The shapes are `./tests/_fixtures/threaded-verify-carriage.nix`; the served cells are
    # `./tests/threaded-verify-carriage.nix`. A wrapper's own check over a threaded copy stays the wrapper's, refused
    # under the wrapper's name. RED before the landing: the 16 cells refusing by the verify's text, but in gen's engine
    # the door copies declared last (refused there already) and in nixpkgs' `uniqUniqDoorCopyFirst`; the wrapper-check
    # cells were green there, and hold that the wrapper's check is kept. Each one-edit revert of the construction reds
    # its own cells: the thread's functor rebuild handed back whole (the six wrapper-check cells over a copy), the met
    # record's `typeMerge` re-meeting the bare meet (the four door-copy and met-record cells in nixpkgs' engine), a met
    # record not closed below the thread (`attrsUniqDoorMember` and `uniqUniqDoorCopy*` in gen's engine), and the
    # recursive arm's walk asking for a copy only (`uniqUniqDoorCopy*` in gen's engine).
    flake.testsError.threaded-verify-carriage =
      let
        fx = import ./tests/_fixtures/threaded-verify-carriage.nix {
          gm = genMerge;
          nl = nixpkgsLib;
        };
        refused = engine: name: msg: {
          expr = fx.run engine name;
          expectedError = {
            type = "ThrownError";
            inherit msg;
          };
        };
        byVerify =
          at:
          "^gen-merge: a definition for option `${at}' is not of the expected type: the verify rejects a = 2$";
        byMember =
          at:
          "^gen-merge: a definition for option `${at}' is not of the expected type: the verify rejects b = 5$";
        byUnique =
          at: "^gen-merge: a definition for option `${at}' is not of type `unique', in `<unknown-file>'";
        byEither =
          prefix: at: tail:
          "^${prefix}definition for option `${at}' is not of type `\\(submodule\\) or string'\\. TypeError: ${tail}";
      in
      {
        test-a-threaded-copy-refuses-by-its-verify = refused "gen" "uniqCopy" (byVerify "x");
        test-a-copy-threaded-twice-refuses-by-its-verify = refused "gen" "uniqUniqCopy" (byVerify "x");
        # reading one member forces no other (the served `lazy` cell); forcing the whole value reaches the throw
        test-a-threaded-copy-forced-whole-reaches-the-unread-member =
          refused "gen" "uniqCopyLazy"
            "threaded-verify-carriage: b forced";
        test-a-met-door-copy-refuses-by-its-verify = refused "gen" "doorBoth" (byVerify "x\\.k");
        test-a-met-types-door-copy-refuses-by-its-verify = refused "gen" "typesDoorBoth" (byVerify "x\\.k");
        test-a-raw-copy-third-of-three-refuses-by-its-verify = refused "gen" "rawThird" (byVerify "x\\.k");
        test-a-raw-copy-third-of-three-refuses-by-its-verify-in-nixpkgs = refused "np" "rawThird" (
          byVerify "x\\.k"
        );
        test-a-both-copy-declared-last-refuses-by-its-check =
          refused "gen" "doorBothLast"
            "^gen-merge: a definition for option `x\\.k' is not of type `\\(submodule\\) or string', in `<unknown-file>'";
        test-a-both-copy-declared-last-refuses-by-its-check-in-nixpkgs = refused "np" "doorBothLast" (
          byEither "A " "x\\.k" "a definition is rejected by the check of a declaration"
        );
        test-a-member-reading-verify-refuses-a-rejected-member = refused "gen" "rawThirdMemberBad" (
          byMember "x\\.k"
        );
        test-a-member-reading-verify-refuses-a-rejected-member-in-nixpkgs =
          refused "np" "rawThirdMemberBad"
            (byMember "x\\.k");
        test-a-wrapper-check-over-a-threaded-copy-refuses-by-the-wrapper =
          refused "gen" "checkOverUniqCopy"
            (byUnique "x");
        test-a-wrapper-overlay-over-a-threaded-copy-refuses-by-the-wrapper =
          refused "gen" "overlayOverUniqCopy"
            (byUnique "x");
        test-a-wrapper-check-over-a-threaded-copy-in-attrs-refuses-by-the-wrapper =
          refused "gen" "checkOverUniqCopyInAttrs"
            (byUnique "x\\.k");
        test-a-wrapper-check-over-a-threaded-door-copy-refuses-by-the-wrapper =
          refused "gen" "checkOverUniqDoorCopy"
            (byUnique "x");
        test-a-wrapper-check-over-a-plain-element-refuses-by-the-wrapper =
          refused "gen" "checkOverUniqPlain"
            (byUnique "x");
        test-a-wrapper-overlay-over-a-plain-element-refuses-by-the-wrapper =
          refused "gen" "overlayOverUniqPlain"
            (byUnique "x");
        test-a-wrapper-check-over-a-plain-element-in-attrs-refuses-by-the-wrapper =
          refused "gen" "checkOverUniqPlainInAttrs"
            (byUnique "x\\.k");
        test-a-wrapper-check-closed-in-place-refuses-by-the-wrapper =
          refused "gen" "uniqCheckOverUniqCopy"
            (byUnique "x");
        test-a-wrapper-check-closed-in-place-over-a-door-copy-refuses-by-the-wrapper =
          refused "gen" "uniqCheckOverUniqDoorCopy"
            (byUnique "x");
        test-a-wrapper-check-closed-in-place-refuses-by-the-verify =
          refused "gen" "uniqCheckOverUniqCopyVerify"
            (byVerify "x");
        test-door-copies-declared-last-refuse-by-the-verify = refused "gen" "twoDoorCopiesLast" (
          byVerify "x"
        );
        test-door-copies-declared-last-refuse-by-the-verify-in-nixpkgs = refused "np" "twoDoorCopiesLast" (
          byEither "A " "x" "the verify rejects a = 2"
        );
        test-a-door-copy-declared-last-refuses-by-the-verify = refused "gen" "oneDoorCopyLast" (
          byVerify "x"
        );
        test-a-door-copy-declared-last-refuses-by-the-verify-in-nixpkgs = refused "np" "oneDoorCopyLast" (
          byEither "A " "x" "the verify rejects a = 2"
        );
        test-a-met-record-below-a-threaded-wrapper-refuses-by-the-member-verify =
          refused "gen" "attrsUniqDoorMember"
            (byMember "x\\.k");
        test-a-met-record-below-a-threaded-wrapper-refuses-by-the-member-verify-in-nixpkgs =
          refused "np" "attrsUniqDoorMember"
            (byMember "x\\.k");
        test-a-met-record-below-two-threaded-wrappers-refuses-by-the-verify =
          refused "gen" "uniqUniqDoorCopyThird"
            (byVerify "x");
        test-a-met-record-below-two-threaded-wrappers-refuses-by-the-verify-in-nixpkgs =
          refused "np" "uniqUniqDoorCopyThird"
            (byVerify "x");
        test-a-met-record-first-below-two-threaded-wrappers-refuses-by-the-verify =
          refused "gen" "uniqUniqDoorCopyFirst"
            (byVerify "x");
        test-a-met-record-first-below-two-threaded-wrappers-refuses-by-the-verify-in-nixpkgs =
          refused "np" "uniqUniqDoorCopyFirst"
            (byVerify "x");
      };
    # A `carries` stated by hand that a read has no answer of the record's own for is refused by name,
    # catchably, at the read (ADR-0025 item 1): each cell below was an uncatchable
    # `attribute … missing`, `expected a set` or `elemAt` abort before. The refusal text is one file,
    # `lib/carries-text.nix`, imported at each read with that read's name and role, so a cell pins the
    # text and the arguments of the read it reaches.
    # The served shapes are in `./tests/hand-made-carriage.nix`.
    flake.testsError.hand-made-carriage =
      let
        subModule = {
          key = "hand-made-carriage-sub";
          options.a = gm.mkOption {
            type = t.int;
            default = 0;
          };
        };
        sub = t.submodule subModule;
        # A submodule refusing a base module argument, built by `mkSubmodule`'s other record.
        rsub = gm.refusingSubmodule null [ "config" ] subModule;
        v1.a = 1;
        notSet = ty: ty // { carries = 5; };
        noElem = ty: ty // { carries.alternatives = [ sub ]; };
        # `x` declared once (`ty` at a gen `attrsOf`, or at the root) or twice, in gen's engine or
        # nixpkgs'.
        gen =
          decls: v:
          builtins.deepSeq (gm.evalModuleTree { } (decls gm.mkOption ++ [ { x = v; } ])).config.x null;
        np =
          decls: v:
          builtins.deepSeq
            (nixpkgsLib.evalModules { modules = decls nixpkgsLib.mkOption ++ [ { x = v; } ]; }).config.x
            null;
        once = ty: mkOption: [ { options.x = mkOption { type = ty; }; } ];
        twice = ty: mkOption: once ty mkOption ++ once ty mkOption;
        msg =
          name: role:
          "^gen-merge: the option type `${name}' states a `carries' gen cannot read at `${role}': `carries' "
          + "states by role what a type carries \\(`element', `alternatives' or `moduleSet'\\), as an attribute "
          + "set its constructor writes beside its `recarry' and its fold, so a `carries' stated by hand \\(a "
          + "`//' over a constructed type, or a descriptor's own\\) must state the role its readers ask for\\. "
          + "Build the type with its constructor over what it should carry, or state `carries' and `recarry' "
          + "together in `types\\.mkType'$";
        refused = expr: name: role: {
          inherit expr;
          expectedError = {
            type = "ThrownError";
            msg = msg name role;
          };
        };
      in
      {
        # `interface.importedWrapped`: the roles it lists are not a set.
        test-a-carries-that-is-no-set-under-gen-attrs-is-refused-by-name = refused (gen (once (
          t.attrsOf (notSet (t.attrsOf sub))
        )) { k.j = v1; }) "attrsOf" "carries";
        # `interface.importedDecidable`: its one-element arm tests the element, and the general arm refuses.
        test-a-carries-that-is-no-set-declared-twice-is-refused-by-name = refused (gen (twice (
          t.defineType (notSet (t.attrsOf sub))
        )) { j = v1; }) "attrsOf" "carries";
        # `interface.roleOf`, through `exportTypeWith`: the export reads the role it carries.
        test-a-carries-that-is-no-set-declared-twice-in-nixpkgs-is-refused-by-name = refused (np (twice (
          t.defineType (notSet (t.attrsOf sub))
        )) { j = v1; }) "attrsOf" "carries";
        # `interface.joinRenames`: a role with no spelling is refused at that role.
        test-a-carries-of-an-unknown-role-declared-twice-is-refused-by-name = refused (gen (twice (
          gm.mkOptionType (sub // { carries.foo = sub; })
        )) v1) "submodule" "foo";
        # `interface.joinRenames`: the roles it spells are not a set.
        test-a-carries-that-is-no-set-joined-twice-is-refused-by-name =
          refused (gen (twice (gm.mkOptionType (notSet sub))) v1) "submodule"
            "carries";
        # Each constructor's `recarry`, its own role absent from what a nixpkgs redeclaration hands it.
        test-a-tree-type-carrying-no-module-set-declared-twice-in-nixpkgs-is-refused-by-name = refused (np (
          twice
            (
              t.defineType (
                noElem (gm.evalModuleTree { } [ { options.a = gm.mkOption { type = t.int; }; } ]).type
              )
            )
        ) v1) "submodule" "moduleSet";
        test-a-submodule-carrying-no-module-set-declared-twice-in-nixpkgs-is-refused-by-name =
          refused (np (twice (t.defineType (noElem sub))) v1) "submodule"
            "moduleSet";
        test-a-list-carrying-no-element-declared-twice-in-nixpkgs-is-refused-by-name = refused (np (twice (
          t.defineType (noElem (t.listOf sub))
        )) [ v1 ]) "listOf" "element";
        test-an-attrs-carrying-no-element-declared-twice-in-nixpkgs-is-refused-by-name = refused (np
          (twice (t.defineType (noElem (t.attrsOf sub))))
          { j = v1; }
        ) "attrsOf" "element";
        test-a-nullor-carrying-no-element-declared-twice-in-nixpkgs-is-refused-by-name =
          refused (np (twice (t.defineType (noElem (t.nullOr sub)))) v1) "nullOr"
            "element";
        test-an-either-carrying-one-alternative-declared-twice-in-nixpkgs-is-refused-by-name =
          refused (np (twice (t.defineType (noElem (t.either sub t.str)))) v1) "either"
            "alternatives";
        test-a-refusing-submodule-carrying-no-module-set-declared-twice-in-nixpkgs-is-refused-by-name =
          refused (np (twice (t.defineType (noElem rsub))) v1) "submodule"
            "moduleSet";
        test-a-post-fold-carrying-no-element-declared-twice-in-nixpkgs-is-refused-by-name = refused (np (
          twice
            (t.defineType (noElem (t.postFold (v: v) sub)))
        ) v1) "postFold" "element";
        # The published path: a fresh descriptor through `types.mkType` whose `carries` is no set.
        test-a-fresh-descriptor-whose-carries-is-no-set-is-refused-by-name =
          let
            crate = {
              name = "crate";
              carries = 5;
              recarry = _: crate;
              substructure = {
                declares = _: { };
                modules = null;
                rebuild = _: null;
              };
              admits = builtins.isInt;
              mergeDefs = _: defs: (builtins.head defs).value;
            };
          in
          refused (gen (once (t.defineType (t.mkType crate))) 1) "crate" "carries";
      };

    # A `//` copy of a gen container that takes another container's FOLD (`split`, `mergeDefs`,
    # nixpkgs' `merge`) keeps its own `check` and witness, and its fold keeps the witness of the record it was
    # completed with, so the two disagree and the copy's own `check` is owed (`modules.nix` `ownFold`,
    # `threadedAs`, `interface.importedFold`). Each cell served the definition at 67c98f5, where nixpkgs' twin
    # refuses it (its `mergeDefinitions` reads the copy's `check` per definition).
    # A RECORD'S `admits` IS REFUSED OUTSIDE WHEREVER THE FOLD THE ENGINE RUNS GUARDS NONE OF IT. A record
    # stating gen's `admits` and no `verify` is refused by name where its fold carries no guard of that `admits`: through
    # each door, as a `//` copy taking a fold of its own over a completed record and re-entered through a door, as a raw
    # record spelling `_type`, and as a copy of gen's `attrs` taking a fold. Each refusal sits beside its served twin.
    flake.testsError.caller-admits =
      let
        even = v: builtins.isInt v && nixpkgsLib.mod v 2 == 0;
        fold = loc: defs: nixpkgsLib.mergeEqualOption loc defs;
        rec0 = {
          name = "evenT";
          admits = even;
        };
        copy = t.defineType rec0 // {
          mergeDefs = fold;
        };
        read =
          ty: v:
          (cfg {
            modules = [
              { options.x = gm.mkOption { type = ty; }; }
              {
                _file = "a.nix";
                x = v;
              }
            ];
          }).x;
        refused = ty: v: name: {
          expr = builtins.deepSeq (read ty v) null;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: option `x' has definitions `${name}' cannot consume \\(a\\.nix\\)$";
          };
        };
        served = ty: v: {
          expr = read ty v;
          expected = v;
        };
        cases = {
          mkType = t.mkType rec0;
          defineType = t.defineType rec0;
          mkOptionType = gm.mkOptionType rec0;
          raw = rec0;
          rawFold = rec0 // {
            mergeDefs = fold;
          };
          copy = copy;
          redoorDefineType = t.defineType copy;
          redoorMkType = t.mkType copy;
          forgedType = rec0 // {
            _type = "option-type";
            mergeDefs = fold;
          };
        };
        attrsCopy = t.attrs // {
          mergeDefs = fold;
        };
        # A library constant's fold is a record stating its completion, so a copy rewriting only the
        # fold's function keeps `completed`; the engine compares the fold slot too. Raw, the copy keeps its witness. Through
        # `defineType` the witness is re-minted: Lix compares the two equal (functions by object), so the fold slot
        # decides; Nix and Determinate compare them unequal (functions by cell), so the witness alone leaves the copy uncertified.
        foldExtend = {
          attrs = t.attrs;
          optionType = t.optionType;
          deferredModule = t.deferredModule;
        };
        fnCopy =
          c:
          c
          // {
            mergeDefs = c.mergeDefs // {
              __functor =
                _: loc: defs:
                (nixpkgsLib.last defs).value;
            };
          };
        fnDoors = {
          raw = c: c;
          defineType = t.defineType;
        };
        fnCells = nixpkgsLib.concatMapAttrs (
          k: c:
          nixpkgsLib.concatMapAttrs (dn: door: {
            "test-${k}-fold-function-copy-${dn}-refuses-outside" = refused (door (fnCopy c)) "s" k;
          }) fnDoors
        ) foldExtend;
        # A raw `//` copy of a constant restating a narrower `admits` keeps the constant's witness and fold, so the guard
        # compares its `admits` slot with the completion's and reads the narrower one, served inside, refused outside.
        narrowed = {
          attrs = {
            ty = t.attrs // {
              admits = v: builtins.isAttrs v && v ? a;
            };
            inside.a = 1;
            outside.b = 1;
            show = v: v;
            shown.a = 1;
          };
          deferredModule = {
            ty = t.deferredModule // {
              admits = builtins.isAttrs;
            };
            inside = { };
            outside = { ... }: { };
            show = builtins.typeOf;
            shown = "set";
          };
          optionType = {
            ty = t.optionType // {
              admits = v: (v.name or null) == "int";
            };
            inside = t.int;
            outside = t.str;
            show = v: v.name;
            shown = "int";
          };
        };
        narrowedCells = nixpkgsLib.concatMapAttrs (k: c: {
          "test-${k}-copy-restating-a-narrower-admits-refuses-outside" = refused c.ty c.outside k;
          "test-${k}-copy-restating-a-narrower-admits-serves-inside" = {
            expr = c.show (read c.ty c.inside);
            expected = c.shown;
          };
        }) narrowed;
        # The compare's operands and forcing order. A copy whose `admits` is null aborts at the re-read, as the
        # comparison of two key sets of different sizes leaves it uncertified. With a shared `mergeDefs` slot the
        # record's `admits`, the left operand, is forced before the completion's, whichever name the evaluator
        # interned first (which slot a compare forces first otherwise follows that order, so no cell here reads it).
        nullAdmits = ty: {
          expr = builtins.deepSeq (read (ty // { admits = null; }) 1) null;
          expectedError = {
            type = "TypeError";
            msg = "^attempt to call something which is not a function but null: null";
          };
        };
        sharedFold =
          let
            md = {
              __functor = _: t.attrs.mergeDefs;
              completed = C;
            };
            C = t.attrs // {
              admits = abort "x";
              mergeDefs = md;
            };
          in
          t.attrs
          // {
            admits = throw "t";
            mergeDefs = md;
          };
        operandCells = {
          test-anything-copy-with-null-admits-aborts-at-the-re-read = nullAdmits t.anything;
          test-unspecified-copy-with-null-admits-aborts-at-the-re-read = nullAdmits t.unspecified;
          test-a-shared-fold-forces-the-records-admits-first = {
            expr = builtins.deepSeq (read sharedFold { a = 1; }) null;
            expectedError = {
              type = "ThrownError";
              msg = "^t$";
            };
          };
        };
        # A nesting fold is the record's own only while it is the fold the record was completed with
        # (the completion's tie). A `//` copy of a submodule rewriting `threaded`, or replacing the fold whole, is
        # refused outside by the record's own check, raw, through `defineType` and as a container's element; so is an
        # evaluation's own type rewriting `threaded`, as an element, while at the top it keeps its reporting fold's value.
        subOpts.a = gm.mkOption {
          type = t.int;
          default = 0;
        };
        nesting = {
          submodule = t.submodule { options = subOpts; };
          evaluation-type = (gm.evalModuleTree { } [ { options = subOpts; } ]).type;
        };
        lastVal = _loc: defs: (nixpkgsLib.last defs).value;
        nestCopies = {
          threaded =
            r:
            r
            // {
              mergeDefs = r.mergeDefs // {
                threaded = _: lastVal;
              };
            };
          fold =
            r:
            r
            // {
              mergeDefs = {
                __functor = _: lastVal;
                threaded = _: lastVal;
              };
            };
        };
        notSubmodule = ty: v: {
          expr = builtins.deepSeq (read ty v) null;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `x' is not of type `submodule', in `a\\.nix'$";
          };
        };
        refusedElement = ty: v: {
          expr = (builtins.tryEval (builtins.deepSeq (read ty v) null)).success;
          expected = false;
        };
        nestCells =
          nixpkgsLib.concatMapAttrs (
            cn: copy:
            nixpkgsLib.concatMapAttrs (dn: door: {
              "test-submodule-${cn}-copy-${dn}-refuses-outside" =
                notSubmodule (door (copy nesting.submodule)) "s";
              "test-submodule-${cn}-copy-${dn}-serves-inside" = served (door (copy nesting.submodule)) { a = 1; };
            }) fnDoors
            // {
              "test-submodule-${cn}-copy-as-listOf-element-refuses-outside" = refusedElement (t.listOf (
                copy nesting.submodule
              )) [ "s" ];
              "test-submodule-${cn}-copy-as-attrsOf-element-refuses-outside" = refusedElement (t.attrsOf (
                copy nesting.submodule
              )) { k = "s"; };
            }
          ) nestCopies
          // nixpkgsLib.concatMapAttrs (dn: door: {
            "test-evaluation-type-threaded-copy-${dn}-as-listOf-element-refuses-outside" =
              refusedElement (t.listOf (door (nestCopies.threaded nesting.evaluation-type)))
                [ "s" ];
            "test-evaluation-type-threaded-copy-${dn}-as-attrsOf-element-refuses-outside" =
              refusedElement (t.attrsOf (door (nestCopies.threaded nesting.evaluation-type)))
                { k = "s"; };
            "test-evaluation-type-threaded-copy-${dn}-serves-its-empty-value-at-the-top" = {
              expr = read (door (nestCopies.threaded nesting.evaluation-type)) { };
              expected.a = 0;
            };
            "test-evaluation-type-threaded-copy-${dn}-serves-inside-at-the-top" = served (door (
              nestCopies.threaded nesting.evaluation-type
            )) { a = 1; };
          }) fnDoors;
        # An import's checked fold is the record's own only while the door that completes the import
        # names it. A `//` copy taking ANOTHER import's fold, as that import completed it or rebuilt without its
        # completion, is refused outside by its own check, raw and through each door, and as a container's element;
        # so is a whole-replaced nesting fold stating `unchecked`. Each serves its in-domain twin.
        evenImport = gm.mkOptionType {
          name = "evenT";
          check = even;
        };
        anyImport = gm.mkOptionType {
          name = "anyT";
          check = _: true;
        };
        npIntFold = (gm.mkOptionType nixpkgsLib.types.int).mergeDefs;
        importCopies = {
          swap-import = evenImport // {
            mergeDefs = anyImport.mergeDefs;
          };
          swap-import-np = cases.defineType // {
            mergeDefs = npIntFold;
          };
          rebuilt-swap-import = evenImport // {
            mergeDefs = builtins.removeAttrs anyImport.mergeDefs [ "completed" ];
          };
          rebuilt-swap-import-np = cases.defineType // {
            mergeDefs = builtins.removeAttrs npIntFold [ "completed" ];
          };
        };
        importDoors = fnDoors // {
          mkOptionType = gm.mkOptionType;
          types-mkOptionType = t.mkOptionType;
        };
        uncheckedFoldCopy = nesting.submodule // {
          mergeDefs = {
            __functor = _: lastVal;
            threaded = _: lastVal;
            unchecked = lastVal;
          };
        };
        notEvenT = ty: v: {
          expr = builtins.deepSeq (read ty v) null;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `x' is not of type `evenT', in `a\\.nix'$";
          };
        };
        # where no fold the door builds judges the copy's check, the engine reads its `admits`, and refuses as raw
        byAdmits = [
          "rebuilt-swap-import-defineType"
          "rebuilt-swap-import-np-defineType"
          "rebuilt-swap-import-np-mkOptionType"
          "rebuilt-swap-import-np-types-mkOptionType"
        ];
        importCells =
          nixpkgsLib.concatMapAttrs (
            cn: copy:
            nixpkgsLib.concatMapAttrs (dn: door: {
              "test-${cn}-copy-${dn}-refuses-outside" =
                if dn == "raw" || builtins.elem "${cn}-${dn}" byAdmits then
                  refused (door copy) 3 "evenT"
                else
                  notEvenT (door copy) 3;
              "test-${cn}-copy-${dn}-serves-inside" = served (door copy) 4;
            }) importDoors
          ) importCopies
          // {
            test-swap-import-copy-as-listOf-element-refuses-outside =
              refusedElement (t.listOf importCopies.swap-import)
                [
                  3
                ];
            test-swap-import-copy-as-attrsOf-element-refuses-outside =
              refusedElement (t.attrsOf importCopies.swap-import)
                {
                  k = 3;
                };
            test-submodule-unchecked-fold-copy-defineType-refuses-outside = notSubmodule (t.defineType uncheckedFoldCopy) "s";
            test-submodule-unchecked-fold-copy-defineType-serves-inside =
              served (t.defineType uncheckedFoldCopy)
                {
                  a = 1;
                };
          };
      in
      nixpkgsLib.mapAttrs' (
        k: ty: nixpkgsLib.nameValuePair "test-${k}-refuses-outside" (refused ty 3 "evenT")
      ) cases
      // nixpkgsLib.mapAttrs' (
        k: ty: nixpkgsLib.nameValuePair "test-${k}-serves-inside" (served ty 4)
      ) cases
      // {
        test-attrs-fold-copy-refuses-outside = refused attrsCopy 1 "attrs";
        test-attrs-fold-copy-serves-inside = served attrsCopy { a = 1; };
        test-attrs-fold-function-copy-serves-inside = served (fnCopy t.attrs) { a = 1; };
      }
      // fnCells
      // narrowedCells
      // operandCells
      // nestCells
      // importCells;

    flake.testsError.fold-rewrite-check =
      let
        sub = t.submodule {
          key = "fold-rewrite-check-sub";
          options.a = gm.mkOption {
            type = t.int;
            default = 0;
          };
        };
        foldOf =
          b: x:
          b
          // builtins.intersectAttrs {
            split = null;
            mergeDefs = null;
            merge = null;
          } x;
        gen =
          ty: v:
          force
            (gm.evalModuleTree { } [
              { options.x = gm.mkOption { type = ty; }; }
              { x = v; }
            ]).config.x;
        refused = expr: at: name: {
          inherit expr;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `${at}' is not of type `${name}', in `<unknown-file>'$";
          };
        };
        attrsAsList = foldOf (t.attrsOf sub) (t.listOf sub);
        strsOverListFold = {
          name = "strs";
          admits = v: builtins.isList v && builtins.all builtins.isString v;
        }
        // builtins.intersectAttrs {
          split = null;
          mergeDefs = null;
          carries = null;
          substructure = null;
          recarry = null;
          whenEmpty = null;
        } (t.listOf t.int);
      in
      {
        test-an-attrs-with-a-list-fold-is-refused-by-its-own-check = refused (gen attrsAsList [
          { a = 1; }
        ]) "x" "attribute set of \\(submodule\\)";
        test-an-attrs-with-a-list-fold-through-mk-option-type-is-refused-by-its-own-check = refused (gen
          (gm.mkOptionType attrsAsList)
          [ { a = 1; } ]
        ) "x" "attribute set of \\(submodule\\)";
        test-an-attrs-with-a-list-fold-through-derive-type-is-refused-by-its-own-check = refused (gen (
          gm.deriveType
            { }
            "fold-rewrite-check"
            attrsAsList
        ) [ { a = 1; } ]) "x" "attribute set of \\(submodule\\)";
        test-an-attrs-with-a-list-fold-under-gen-attrs-is-refused-by-its-own-check = refused (gen
          (t.attrsOf attrsAsList)
          { k = [ { a = 1; } ]; }
        ) "x[.]k" "attribute set of \\(submodule\\)";
        test-a-nullor-with-a-list-fold-is-refused-by-its-own-check = refused (gen (foldOf (t.nullOr sub) (
          t.listOf sub
        )) [ { a = 1; } ]) "x" "null or \\(submodule\\)";
        test-a-list-with-an-attrs-fold-is-refused-by-its-own-check = refused (gen (foldOf (t.listOf sub) (
          t.attrsOf sub
        )) { j.a = 1; }) "x" "list of \\(submodule\\)";
        # A container's fold stating no witness (a hand-written fold, gen `attrs`' bare fold) owes the check too.
        test-an-attrs-with-a-hand-written-fold-is-refused-by-its-own-check = refused (gen (
          t.attrsOf sub // { mergeDefs = _loc: defs: map (d: d.value) defs; }
        ) [ 1 ]) "x" "attribute set of \\(submodule\\)";
        test-an-attrs-with-a-hand-written-threaded-fold-through-define-type-is-refused-by-its-own-check =
          refused
            (gen (t.defineType (
              t.attrsOf sub
              // {
                mergeDefs = {
                  __functor =
                    _: _loc: defs:
                    map (d: d.value) defs;
                  threaded =
                    _ev: _loc: defs:
                    map (d: d.value) defs;
                };
              }
            )) [ 1 ])
            "x"
            "attribute set of \\(submodule\\)";
        test-a-list-with-the-attrs-fold-is-refused-by-its-own-check = refused (gen (
          t.listOf sub // { inherit (t.attrs) mergeDefs; }
        ) { a = 1; }) "x" "list of \\(submodule\\)";
        # ADR-0039 (b′)'s CHECK oracle over a copy served beyond nixpkgs: `null` is inside the `nullOr` fold's
        # domain and outside the copy's own `check`, so only that check can refuse it.
        test-an-attrs-with-a-nullor-fold-refuses-null-by-its-own-check =
          refused (gen (foldOf (t.attrsOf sub) (t.nullOr sub)) null) "x"
            "attribute set of \\(submodule\\)";
        # A record that never held a witness, assembled around a stock container's COMPLETED fold, did not
        # complete that fold: no door re-ties it, so the record's own `check` is owed (`admits`, a list of
        # strings, rejects the `[ 1 ]` the `listOf int` fold accepts).
        test-a-witness-less-record-around-a-completed-fold-through-define-type-is-refused-by-its-own-check =
          refused (gen (t.defineType strsOverListFold) [ 1 ]) "x"
            "strs";
        test-a-witness-less-record-around-a-completed-fold-through-mk-option-type-is-refused-by-its-own-check =
          refused (gen (gm.mkOptionType strsOverListFold) [ 1 ]) "x"
            "strs";
        # A record stating `verify` is refused by its verify's reason, never by its base's name: the verify is
        # its declared domain (`ci/tests/fold-witness-verify.nix` serves the split).
        test-a-verify-copy-of-attrs-is-refused-by-its-verify-reason = {
          expr = gen (gm.mkOptionType (
            builtins.removeAttrs (t.attrsOf t.int) [
              "functor"
              "typeMerge"
              "__mint"
              "__okAt"
              "__payload"
              "__sealed"
              "__typeSelf"
            ]
            // {
              verify = v: if v ? a && v ? b then null else "needs a and b";
            }
          )) { a = 1; };
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a definition for option `x' is not of the expected type: needs a and b$";
          };
        };
      };
    # A `//` copy of a completed gen container that rewrites its `admits` states a domain its fold
    # never closed over, and the published doors hand it on as the check rewrite it states (`check && admits`, as
    # nixpkgs' `addCheck` conjoins). A value inside the container's own domain and outside the new `admits` is refused
    # by the container's name, in gen's engine and in nixpkgs' `evalModules`, declared once and twice. At a9b46ce
    # every gen cell and every `mkOptionType` cell served the value, and so did `defineType` declared twice in
    # nixpkgs' engine; only `defineType` declared once in nixpkgs' engine refused it (nixpkgs reads the door's
    # published `check`). The inside values these copies serve are `ci/tests/admits-rewrite-door.nix`'s.
    flake.testsError.admits-rewrite-door =
      let
        noB = v: builtins.isAttrs v && !(v ? b);
        containers = {
          listOf = {
            t = t.listOf t.int;
            n = v: builtins.isList v && builtins.length v <= 1;
            out = [
              1
              2
            ];
          };
          attrsOf = {
            t = t.attrsOf t.int;
            n = noB;
            out = {
              a = 1;
              b = 2;
            };
          };
          lazyAttrsOf = {
            t = t.lazyAttrsOf t.int;
            n = noB;
            out = {
              a = 1;
              b = 2;
            };
          };
          nullOr = {
            t = t.nullOr t.int;
            n = v: v == null || (builtins.isInt v && v < 5);
            out = 7;
          };
          either = {
            t = t.either t.int t.str;
            n = builtins.isInt;
            out = "s";
          };
          # The completed records whose fold carried no completion record until it was tied at their
          # constructor (the five constants and `deferredModule`) or at the door that completes them (`submodule`),
          # and `raw`, whose fold is the engine's leaf fold and closes over no domain
          submodule = {
            t = t.submodule {
              options.a = gm.mkOption {
                type = t.int;
                default = 0;
              };
              options.b = gm.mkOption {
                type = t.int;
                default = 0;
              };
            };
            n = noB;
            out = {
              a = 1;
              b = 2;
            };
            # declared twice through `mkOptionType` in nixpkgs' engine, the two copies' module sets are
            # concatenated, and the options both stating `default` are refused at their declarations
            # before any value (nixpkgs' `bothHave`), as nixpkgs refuses its own submodule's pair
            declaredTwice.mk-option-type.nixpkgs = "^gen-merge: The option `x\\.b' in `<unknown-file>' is already declared in `<unknown-file>': both declarations state `default'$";
          };
          # a `deferredModule` copy declared twice through `defineType` is refused at its declarations, before any
          # value, as nixpkgs' `addCheck` of it is through the same door
          deferredModule = {
            t = t.deferredModule;
            n = builtins.isAttrs;
            out = "/nonexistent.nix";
            declaredTwice.define-type = {
              gen = "^gen-merge: option `x' is declared with types that do not merge \\(`deferredModule' and a same-named partner that states no relation this type embeds in\\); declared in <unknown-file>, <unknown-file>$";
              nixpkgs = "^The option `x' in `<unknown-file>' is already declared in `<unknown-file>'\\.$";
            };
          };
          attrs = {
            t = t.attrs;
            n = noB;
            out = {
              a = 1;
              b = 2;
            };
          };
          anything = {
            t = t.anything;
            n = builtins.isInt;
            out = "s";
          };
          raw = {
            t = t.raw;
            n = builtins.isInt;
            out = "s";
          };
          unspecified = {
            t = t.unspecified;
            n = builtins.isInt;
            out = "s";
          };
          optionType = {
            t = t.optionType;
            n = v: (v.name or null) == t.int.name;
            out = t.str;
          };
        };
        doors = {
          define-type = t.defineType;
          mk-option-type = gm.mkOptionType;
        };
        engines = {
          gen = {
            read = mods: (gm.evalModuleTree { } mods).config.x;
            inherit (gm) mkOption;
            msg =
              T:
              "^gen-merge: a definition for option `x' is not of type `${nixpkgsLib.escapeRegex T.description}', in `<unknown-file>'$";
          };
          nixpkgs = {
            read = mods: (nixpkgsLib.evalModules { modules = mods; }).config.x;
            inherit (nixpkgsLib) mkOption;
            msg = T: "^A definition for option `x' is not of type `${nixpkgsLib.escapeRegex T.description}'\\.";
          };
        };
        times = {
          once = 1;
          twice = 2;
        };
        cell =
          cn: dn: en: tn:
          let
            C = containers.${cn};
            E = engines.${en};
            T = doors.${dn} (C.t // { admits = C.n; });
          in
          {
            name = "test-an-admits-rewrite-of-${cn}-through-${dn}-declared-${tn}-in-${en}-refuses-by-name";
            value = {
              expr = force (
                E.read (
                  builtins.genList (_: { options.x = E.mkOption { type = T; }; }) times.${tn} ++ [ { x = C.out; } ]
                )
              );
              expectedError = {
                type = "ThrownError";
                msg = if tn == "twice" then C.declaredTwice.${dn}.${en} or (E.msg C.t) else E.msg C.t;
              };
            };
          };
        names = builtins.attrNames;
      in
      builtins.listToAttrs (
        builtins.concatMap (
          cn:
          builtins.concatMap (
            dn: builtins.concatMap (en: map (cell cn dn en) (names times)) (names engines)
          ) (names doors)
        ) (names containers)
      );
    # A descriptor handed to the published `defineType` stating the foreign protocol's `check` beside
    # gen's words has that check imported, as the import door imports one, so the value only the check rejects (3) is
    # refused by the descriptor's name, in gen's engine and in nixpkgs' `evalModules`, declared once and twice. At
    # 5a3977a every cell served it: the export derived `check` from `verify | admits` alone, and fell back to `_: true`.
    # The values every predicate admits are `ci/tests/foreign-check-define-type.nix`'s.
    flake.testsError.foreign-check-define-type =
      let
        fields = {
          check = v: builtins.isInt v && v != 3;
          admits = v: builtins.isInt v && v != 5;
          verify = v: if builtins.isInt v && v != 7 then null else "not an int other than 7";
          mergeDefs = loc: defs: nixpkgsLib.mergeEqualOption loc defs;
        };
        descriptors = builtins.listToAttrs (
          map
            (ks: {
              name = builtins.concatStringsSep "-" ks;
              value = {
                name = "evenT";
              }
              // nixpkgsLib.getAttrs ks fields;
            })
            (
              map (s: [ "check" ] ++ s) [
                [ ]
                [ "admits" ]
                [ "verify" ]
                [ "mergeDefs" ]
                [
                  "admits"
                  "verify"
                ]
                [
                  "admits"
                  "mergeDefs"
                ]
                [
                  "verify"
                  "mergeDefs"
                ]
                [
                  "admits"
                  "verify"
                  "mergeDefs"
                ]
              ]
            )
        );
        engines = {
          gen = {
            read = mods: (gm.evalModuleTree { } mods).config.x;
            inherit (gm) mkOption;
            msg = "^gen-merge: a definition for option `x' is not of type `evenT', in `<unknown-file>'$";
          };
          nixpkgs = {
            read = mods: (nixpkgsLib.evalModules { modules = mods; }).config.x;
            inherit (nixpkgsLib) mkOption;
            msg = "^A definition for option `x' is not of type `evenT'\\.";
          };
        };
        times = {
          once = 1;
          twice = 2;
        };
        cell =
          dn: en: tn:
          let
            E = engines.${en};
            T = t.defineType descriptors.${dn};
          in
          {
            name = "test-a-foreign-check-on-${dn}-through-define-type-declared-${tn}-in-${en}-refuses-by-name";
            value = {
              expr = force (
                E.read (
                  builtins.genList (_: { options.x = E.mkOption { type = T; }; }) times.${tn} ++ [ { x = 3; } ]
                )
              );
              expectedError = {
                type = "ThrownError";
                msg = E.msg;
              };
            };
          };
        names = builtins.attrNames;
      in
      builtins.listToAttrs (
        builtins.concatMap (dn: builtins.concatMap (en: map (cell dn en) (names times)) (names engines)) (
          names descriptors
        )
      );
    # A gen record stating the foreign protocol's `check` beside its own `mergeDefs`, and no check
    # witness, has that check applied to each definition before its fold, as nixpkgs' `mergeDefinitions` applies a
    # descriptor's (`checkedAndMerged`), so the value only the check rejects (3) is refused by the record's name at each
    # position gen's engine folds it, raw and through `mkType`. Its twin, the same descriptor stated as `check` and
    # `merge`, refuses 3 in nixpkgs' `evalModules`. A union whose next member takes 3 serves it, in both. At 03f17a6
    # every refusal cell served 3: the fold the record brought ran unchecked.
    flake.testsError.foreign-check-beside-fold =
      let
        fold = loc: defs: nixpkgsLib.mergeEqualOption loc defs;
        fields = {
          admits = builtins.isInt;
          verify = v: if builtins.isInt v then null else "not an int";
        };
        records = builtins.listToAttrs (
          map
            (ks: {
              name = builtins.concatStringsSep "-" ([ "check" ] ++ ks);
              value = {
                name = "evenT";
                check = v: builtins.isInt v && v != 3;
                mergeDefs = fold;
              }
              // nixpkgsLib.getAttrs ks fields;
            })
            [
              [ ]
              [ "admits" ]
              [ "verify" ]
              [
                "admits"
                "verify"
              ]
            ]
        );
        doors = {
          raw = r: r;
          mkType = t.mkType;
        };
        positions = {
          root = {
            ty = r: r;
            v = x: x;
          };
          list-of = {
            ty = t.listOf;
            v = x: [ x ];
          };
          attrs-of = {
            ty = t.attrsOf;
            v = x: { a = x; };
          };
          submodule = {
            ty = r: t.submodule { options.y = gm.mkOption { type = r; }; };
            v = x: { y = x; };
          };
        };
        read =
          ty: v:
          (gm.evalModuleTree { } [
            { options.x = gm.mkOption { type = ty; }; }
            { x = v; }
          ]).config.x;
        twin = nixpkgsLib.types.mkOptionType {
          name = "evenT";
          check = v: builtins.isInt v && v != 3;
          merge = fold;
        };
        readN =
          ty: v:
          (nixpkgsLib.evalModules {
            modules = [
              { options.x = nixpkgsLib.mkOption { type = ty; }; }
              { x = v; }
            ];
          }).config.x;
        cell =
          rn: dn: pn:
          let
            P = positions.${pn};
            T = P.ty (doors.${dn} records.${rn});
          in
          {
            "test-a-foreign-check-on-${rn}-beside-its-fold-${dn}-at-${pn}-refuses-by-name" = {
              expr = force (read T (P.v 3));
              expectedError = {
                type = "ThrownError";
                msg = "^gen-merge: a definition for option `x[^']*' is not of type `evenT', in `<unknown-file>'$";
              };
            };
            "test-a-foreign-check-on-${rn}-beside-its-fold-${dn}-at-${pn}-serves-inside" = {
              expr = read T (P.v 4);
              expected = P.v 4;
            };
          };
        union = rn: dn: {
          "test-a-foreign-check-on-${rn}-beside-its-fold-${dn}-in-a-union-takes-the-next-member" = {
            expr = read (t.either (doors.${dn} records.${rn}) t.int) 3;
            expected = 3;
          };
        };
        names = builtins.attrNames;
      in
      nixpkgsLib.foldl' (a: b: a // b) { } (
        builtins.concatMap (
          rn: builtins.concatMap (dn: map (cell rn dn) (names positions) ++ [ (union rn dn) ]) (names doors)
        ) (names records)
      )
      // {
        test-the-twin-refuses-in-nixpkgs = {
          expr = force (readN twin 3);
          expectedError = {
            type = "ThrownError";
            msg = "^A definition for option `x' is not of type `evenT'\\.";
          };
        };
        test-the-twin-takes-the-next-member-in-nixpkgs = {
          expr = readN (nixpkgsLib.types.either twin nixpkgsLib.types.int) 3;
          expected = 3;
        };
      }
      # The check is applied before the record's OWN fold, never by swapping in another: a record stating a `merge`
      # beside its `mergeDefs`, or a nixpkgs v2 type given a `mergeDefs`, folds by the `mergeDefs` with a check stated
      # as without one (at 7150ca1 the first folded by its `merge`, the second by its v2 merge or the ad-hoc refusal).
      // (
        let
          hybrid = check: {
            name = "hybT";
            inherit check;
            mergeDefs = loc: defs: "MD";
            merge = loc: defs: "M";
          };
          v2 = nixpkgsLib.types.listOf nixpkgsLib.types.int // {
            mergeDefs = loc: defs: [ "MD" ];
          };
        in
        {
          test-a-hybrid-record-with-an-admitting-check-folds-by-its-own-mergeDefs = {
            expr = read (hybrid (_: true)) 1;
            expected = "MD";
          };
          test-a-hybrid-record-with-an-admitting-check-folds-by-its-own-mergeDefs-in-a-list = {
            expr = read (t.listOf (hybrid (_: true))) [ 1 ];
            expected = [ "MD" ];
          };
          test-a-hybrid-record-with-a-rejecting-check-refuses-by-name = {
            expr = force (read (hybrid (v: v != 3)) 3);
            expectedError = {
              type = "ThrownError";
              msg = "^gen-merge: a definition for option `x' is not of type `hybT', in `<unknown-file>'$";
            };
          };
          test-a-hybrid-record-with-a-rejecting-check-refuses-by-name-in-a-list = {
            expr = force (read (t.listOf (hybrid (v: v != 3))) [ 3 ]);
            expectedError = {
              type = "ThrownError";
              msg = "^gen-merge: a definition for option `x[^']*' is not of type `hybT', in `<unknown-file>'$";
            };
          };
          test-a-v2-type-given-a-mergeDefs-folds-by-it = {
            expr = read v2 [ 1 ];
            expected = [ "MD" ];
          };
          test-a-v2-type-given-a-mergeDefs-and-an-ad-hoc-check-folds-by-it = {
            expr = read (v2 // { check = builtins.isList; }) [ 1 ];
            expected = [ "MD" ];
          };
        }
      )
      # The threaded position: a nesting container whose witness is gone and which states a `check` has the check
      # applied before its threaded fold (`threadedAs`), at the root and inside a submodule; at 7150ca1 both served
      # the rejected value.
      // (
        let
          C =
            builtins.removeAttrs (t.attrsOf (t.submodule { options.y = gm.mkOption { type = t.int; }; })) [
              "_checkWitness"
            ]
            // {
              name = "nestT";
              description = "nestT";
              check = v: builtins.isAttrs v && !(v ? bad);
            };
          inSub = t.submodule { options.z = gm.mkOption { type = C; }; };
        in
        {
          test-a-witness-less-nesting-container-checks-before-its-threaded-fold = {
            expr = force (read C { bad.y = 1; });
            expectedError = {
              type = "ThrownError";
              msg = "^gen-merge: a definition for option `x' is not of type `nestT', in `<unknown-file>'$";
            };
          };
          test-a-witness-less-nesting-container-checks-before-its-threaded-fold-in-a-submodule = {
            expr = force (read inSub { z.bad.y = 1; });
            expectedError = {
              type = "ThrownError";
              msg = "^gen-merge: a definition for option `x\\.z' is not of type `nestT', in `<unknown-file>'$";
            };
          };
          test-a-witness-less-nesting-container-serves-inside-its-check = {
            expr = read C { ok.y = 1; };
            expected = {
              ok.y = 1;
            };
          };
          test-a-witness-less-nesting-container-serves-inside-its-check-in-a-submodule = {
            expr = read inSub { z.ok.y = 1; };
            expected = {
              z.ok.y = 1;
            };
          };
        }
      );

    # ── THE WHOLE-VALUE JUDGEMENT'S PROPAGATED THROWS ─────────────────────────────
    # `verifyValue` answers `null` or a refusal string, except where the fold itself throws something no position
    # publishes: a payload the type's depth forces (G6′, the value's own error), and a foreign nixpkgs record whose
    # refusal nixpkgs throws below its head (its `headError` is shallow, and its v1 `check` is per definition), which
    # propagates as nixpkgs' own text rather than reading as `null` (OQ1 as ruled). `ci/tests/verify-value.nix` reads
    # these as "not served"; here, which throw each is.
    # Red at gen-merge main f251ddb: `verifyValue` is absent, so each cell aborts on the missing attribute.
    flake.testsError.verify-value =
      let
        nl = nixpkgsLib;
        nt = nl.types;
        nS = nt.submodule { options.port = nl.mkOption { type = nt.int; }; };
        judged = T: v: force (gm.verifyValue T v);
      in
      {
        test-a-payload-the-key-set-forces-propagates-its-own-throw = {
          expr = judged (t.attrsOf t.raw) { a = throw "a payload of its own"; };
          expectedError = {
            type = "ThrownError";
            msg = "^a payload of its own$";
          };
        };
        test-a-foreign-container-refusal-below-its-head-propagates = {
          expr = judged (nt.attrsOf nt.int) { a = "x"; };
          expectedError = {
            type = "ThrownError";
            msg = "^A definition for option `a' is not of type `signed integer'\\. Definition values:";
          };
        };
        test-a-foreign-container-inside-a-gen-one-propagates-at-its-path = {
          expr = judged (t.attrsOf (nt.attrsOf nt.int)) { a.b = "x"; };
          expectedError = {
            type = "ThrownError";
            msg = "^A definition for option `a\\.b' is not of type `signed integer'\\. Definition values:";
          };
        };
        test-a-foreign-submodule-inside-a-gen-container-propagates-at-its-path = {
          expr = judged (t.attrsOf nS) { a.port = "x"; };
          expectedError = {
            type = "ThrownError";
            msg = "^A definition for option `a\\.port' is not of type `signed integer'\\. Definition values:";
          };
        };
      };

    # ── `refusingSubmodule` states only a base module argument the evaluation supplies ──
    # A key outside `baseArgNames` (lib/modules.nix) is no argument any evaluation of the type supplies, so a
    # refusal of it would give a false reason and refuse a value nixpkgs serves. Refused at construction, by
    # name; the instance-type set and the other engine keys still state. Read by TEXT.
    flake.testsError.refusing-submodule-keys = {
      # A stated constructor is qualified in its own library's namespace, since its mint
      # keeps the spelling as stated
      test-an-unqualified-stated-constructor-is-refused = {
        expr =
          force
            (gm.refusingSubmodule {
              ctor = "inst";
              members = [ ];
              args = _: { };
              sealed = [ ];
            } [ ] [ ]).refusedArgs;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `refusingSubmodule' takes a stated constructor qualified in the stating library's namespace";
        };
      };
      test-a-stated-constructor-in-gen-merge-namespace-is-refused = {
        expr =
          force
            (gm.refusingSubmodule {
              ctor = "gen-merge.submodule";
              members = [ ];
              args = _: { };
              sealed = [ ];
            } [ ] [ ]).refusedArgs;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `refusingSubmodule' takes a stated constructor qualified in the stating library's namespace";
        };
      };
      # The construction is the first operand, so a call written before it existed hands
      # the key list first and is refused by name where it is written
      test-an-unmigrated-two-operand-call-is-refused = {
        expr = force (gm.refusingSubmodule [ "config" ] [ ]).refusedArgs;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `refusingSubmodule' takes the construction its module set is built from first .*; got list first$";
        };
      };
      test-a-key-the-engine-never-supplies-is-refused-at-construction = {
        expr = force (gm.refusingSubmodule null [ "pkgs" ] [ ]).refusedArgs;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `refusingSubmodule' refuses only a base module argument the evaluation itself supplies \\(.*\\); `pkgs' is not one";
        };
      };
      test-the-engine-keys-state-control = {
        expr = force (
          assert
            (gm.refusingSubmodule null [ "prefix" "config" "options" "config" ] [ ]).refusedArgs == [
              "config"
              "options"
              "prefix"
            ];
          assert
            (gm.refusingSubmodule null genMergeCore.baseArgNames [ ]).refusedArgs == genMergeCore.baseArgNames;
          throw "stated"
        );
        expectedError = {
          type = "ThrownError";
          msg = "^stated$";
        };
      };
    };

    # ── A stated key a foreign partner's `specialArgs` supply is refused at the join ──
    # A redeclaration beside a nixpkgs `submoduleWith` joins to nixpkgs' record, which carries no refused
    # set, so `typeMergeRel`'s foreign branch refuses by presence, in β's union words, whichever declaration
    # comes first. A non-stated key, and a partner stating no `specialArgs`, are served. Read by TEXT.
    flake.testsError.refusing-submodule-foreign-join =
      let
        stating = gm.refusingSubmodule null [ "config" ] [ ];
        foreign =
          specialArgs:
          nixpkgsLib.types.submoduleWith {
            modules = [ ];
            inherit specialArgs;
          };
        refused = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(a redeclaration supplies the base module argument `config' to a `submodule' that refuses it from a caller \\(`refusingSubmodule'\\): the type states it as an argument its own evaluation supplies, so a caller's value would replace the evaluation's own\\); declared in a\\.nix, b\\.nix$";
        };
        servedBothOrders =
          partner:
          force (
            assert declaredTwice stating partner == "submodule";
            assert declaredTwice partner stating == "submodule";
            throw "served"
          );
      in
      {
        test-a-stated-key-the-foreign-partner-supplies-is-refused-gen-first = {
          expr = declaredTwice stating (foreign {
            config = { };
          });
          expectedError = refused;
        };
        test-a-stated-key-the-foreign-partner-supplies-is-refused-foreign-first = {
          expr = declaredTwice (foreign { config = { }; }) stating;
          expectedError = refused;
        };
        test-a-key-the-type-does-not-state-crosses-the-foreign-join-control = {
          expr = servedBothOrders (foreign {
            argand = 1;
          });
          expectedError = {
            type = "ThrownError";
            msg = "^served$";
          };
        };
        test-a-foreign-partner-stating-no-specialargs-is-served-control = {
          expr = servedBothOrders (nixpkgsLib.types.submoduleWith { modules = [ ]; });
          expectedError = {
            type = "ThrownError";
            msg = "^served$";
          };
        };
      };

    # ── The record the foreign join returns keeps the stated keys ──
    # The join above returns nixpkgs' record, re-wrapped so that every later join it decides, and every
    # rebuild of it, answers a partner supplying a stated key with no merge. `chain` declares a partner
    # carrying the caller's set, a plain partner, then the stating type (a.nix, b.nix, c.nix); `rejoin`
    # redeclares the type a first evaluation of [plain partner, stating type] publishes after the partner
    # carrying the caller's set. Both engines; gen's names the pair, nixpkgs' the declarations. Read by TEXT.
    flake.testsError.refusing-submodule-foreign-join-kept =
      let
        stating = gm.refusingSubmodule null [ "config" ] [ ];
        foreign =
          specialArgs:
          nixpkgsLib.types.submoduleWith {
            modules = [ ];
            inherit specialArgs;
          };
        decls =
          mkOption: ts:
          lib.imap0 (i: type: {
            _file = "${builtins.elemAt [ "a" "b" "c" ] i}.nix";
            options.x = mkOption { inherit type; };
          }) ts;
        gen = ts: (gm.evalModuleTree { } (decls gm.mkOption ts)).options.x.type;
        np = ts: (nixpkgsLib.evalModules { modules = decls nixpkgsLib.mkOption ts; }).options.x.type;
        chain =
          ev: sa:
          (ev [
            (foreign sa)
            (foreign { })
            stating
          ]).name;
        rejoin =
          ev: sa:
          (ev [
            (foreign sa)
            (ev [
              (foreign { })
              stating
            ])
          ]).name;
        pin = text: {
          type = "ThrownError";
          msg = "^" + prelude.escapeRegex text + "$";
        };
        served =
          name:
          force (
            assert name == "submodule";
            throw "served"
          );
      in
      {
        test-a-chain-supplying-a-stated-key-is-refused-gen-engine = {
          expr = chain gen { config = { }; };
          expectedError = pin "gen-merge: option `x' is declared with types that do not merge (`submodule' and `submodule'); declared in a.nix, b.nix, c.nix";
        };
        test-a-chain-supplying-a-stated-key-is-refused-nixpkgs-engine = {
          expr = chain np { config = { }; };
          expectedError = pin "The option `x' in `a.nix' is already declared in `c.nix' and `b.nix'.";
        };
        test-a-rebuild-redeclared-supplying-a-stated-key-is-refused-gen-engine = {
          expr = rejoin gen { config = { }; };
          expectedError = pin "gen-merge: option `x' is declared with types that do not merge (`submodule' and `submodule'); declared in a.nix, b.nix";
        };
        test-a-rebuild-redeclared-supplying-a-stated-key-is-refused-nixpkgs-engine = {
          expr = rejoin np { config = { }; };
          expectedError = pin "The option `x' in `a.nix' is already declared in `b.nix'.";
        };
        test-a-chain-supplying-a-key-the-type-does-not-state-is-served-gen-engine-control = {
          expr = served (chain gen { argand = 1; });
          expectedError = pin "served";
        };
        test-a-chain-supplying-a-key-the-type-does-not-state-is-served-nixpkgs-engine-control = {
          expr = served (chain np { argand = 1; });
          expectedError = pin "served";
        };
        test-a-rebuild-supplying-a-key-the-type-does-not-state-is-served-gen-engine-control = {
          expr = served (rejoin gen { argand = 1; });
          expectedError = pin "served";
        };
        test-a-rebuild-supplying-a-key-the-type-does-not-state-is-served-nixpkgs-engine-control = {
          expr = served (rejoin np { argand = 1; });
          expectedError = pin "served";
        };
      };

    # A refused evaluation's value-carrying gen-only attributes refuse with the refusal its `config` carries, and the
    # warm continuation `warmDecision.next` refuses what the published door refuses, by the door's name
    # (`ci/tests/genonly-attrs-gated.nix` pins each read refused; this suite pins which refusal fires).
    flake.testsError.genonly-attrs-gated =
      let
        fx = import ./tests/_fixtures/genonly-attrs-gated.nix { inherit gm; };
        pin = text: {
          type = "ThrownError";
          msg = "^" + prelude.escapeRegex text + "$";
        };
        evalOptions = [
          "specialArgs"
          "check"
          "prefix"
          "coreShortCircuit"
          "warmFrom"
          "editedModules"
          "class"
        ];
      in
      {
        test-an-orphaned-evaluation-option-defs-refuse-by-the-orphan = {
          expr = fx.raw.s1Values;
          expectedError = {
            type = "ThrownError";
            msg = "^The option `bogus' does not exist[.] Definition values:";
          };
        };
        test-a-check-refused-evaluation-freeform-config-refuses-by-the-check = {
          expr = fx.raw.s2Free;
          expectedError = pin "genonly-plant-check";
        };
        test-an-identity-refused-evaluation-option-defs-refuse-by-the-identity = {
          expr = fx.raw.idmValues;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-memo[.]identitiesHeld: minted identity moved on a warm re-compose at ''";
          };
        };
        test-the-warm-continuation-refuses-the-internal-root-by-the-door = {
          expr = fx.raw.nextRoot;
          expectedError = pin (prelude.refusals.unknownOption "gen-merge.evalModuleTree" evalOptions "root");
        };
        test-the-warm-continuation-refuses-a-misspelt-option-by-the-door = {
          expr = fx.raw.nextMisspelt;
          expectedError = pin (prelude.refusals.unknownOption "gen-merge.evalModuleTree" evalOptions "chekc");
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
        fx = import ./tests/_fixtures/module-args-whole-set.nix {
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

    # A DOOR RETURN BESIDE ITS BARE TYPE (ci/tests/door-partner.nix): the door's record states its relation beside
    # gen's role and is joined in that relation, so THE MEET holds the element's check. A value the door element's
    # check rejects is refused by the meet, by name, where nixpkgs' engine drops the check and serves; an element
    # clash names the element pair; a laziness clash keeps its own reason; a door return whose own join is an ad-hoc
    # override, at its top or nested, names the override. RED (each `msg`): "a partner that states no element type of
    # its own", where the pair guards read `? carries` alone; the override pins also with "whose own relation does not
    # join this one's parameters", where the refusal does not name the door return's own answer.
    flake.testsError.door-partner =
      let
        np = nixpkgsLib.types;
        door = gm.mkOptionType;
        sub = np.submodule { options.a = nixpkgsLib.mkOption { type = np.int; }; };
        p = v: !(builtins.isAttrs v) || (v.a or 0) != 1;
        # an ad-hoc override whose functor rebuilds it: at the top (`attrsWith` with a parameter no embedding row has),
        # and one element down
        rawExtra = np.mkOptionType {
          name = "attrsOf";
          check = builtins.isAttrs;
          merge = (np.attrsOf np.int).merge;
          functor = {
            name = "attrsWith";
            wrapped = null;
            payload = {
              elemType = np.int;
              lazy = false;
              placeholder = "name";
              extra = 1;
            };
            type = _: rawExtra;
            binOp =
              a: b:
              let
                m = a.elemType.typeMerge b.elemType.functor;
              in
              if m == null then null else a // { elemType = m; };
          };
          nestedTypes.elemType = np.int;
        };
        shortList = np.mkOptionType {
          name = "listOf";
          check = v: builtins.isList v && builtins.length v < 2;
          inherit (np.listOf np.int) merge;
          functor = {
            name = "listOf";
            wrapped = null;
            payload.elemType = np.int;
            type = _: shortList;
            binOp =
              a: b:
              let
                m = a.elemType.typeMerge b.elemType.functor;
              in
              if m == null then null else { elemType = m; };
          };
          nestedTypes.elemType = np.int;
        };
        # a partner stating no override of its own whose functor answers every join with `attrsOf X`: the override sits
        # in the join only, in an `attrTag` tag, or past the walk's fuel (`importedTypeWalkFuel`, 32)
        joinsAs =
          X:
          np.mkOptionType {
            inherit (np.attrsOf np.int) name merge check;
            functor = (np.attrsOf np.int).functor // {
              type = _: np.attrsOf X;
            };
            nestedTypes.elemType = np.int;
          };
        nestList = n: e: if n == 0 then e else np.listOf (nestList (n - 1) e);
        overrides =
          of:
          "${of} whose own relation joins this pair with an ad-hoc `type // \\{ check = \\.\\.\\.; }' override, which the v2 merge protocol refuses";
        x =
          ts: v:
          let
            r =
              (gm.evalModuleTree { } (map (ty: { options.x = gm.mkOption { type = ty; }; }) ts ++ [ { x = v; } ]))
              .config.x;
          in
          builtins.deepSeq r r;
        notOf = at: {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `${at}' is not of type `submodule', in `<unknown-file>'$";
        };
        undeclared = why: {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(${why}\\); declared in <unknown-file>, <unknown-file>$";
        };
      in
      {
        test-r5-bad-bare-first = {
          expr = x [ (t.attrsOf sub) (door (t.attrsOf (np.addCheck sub p))) ] { k.a = 1; };
          expectedError = notOf "x.k";
        };
        test-r5-bad-door-first = {
          expr = x [ (door (t.attrsOf (np.addCheck sub p))) (t.attrsOf sub) ] { k.a = 1; };
          expectedError = notOf "x.k";
        };
        test-lazy-attrs-of-bad-through-the-vocabulary-door = {
          expr = x [ (t.lazyAttrsOf sub) (t.mkOptionType (t.lazyAttrsOf (np.addCheck sub p))) ] { k.a = 1; };
          expectedError = notOf "x.k";
        };
        test-a-nested-door-return-bad = {
          expr = x [ (t.attrsOf (t.attrsOf sub)) (t.attrsOf (door (t.attrsOf (np.addCheck sub p)))) ] {
            j.k.a = 1;
          };
          expectedError = notOf "x.j.k";
        };
        test-an-element-clash-names-the-element-pair = {
          expr = x [ (t.attrsOf np.int) (door (t.attrsOf np.str)) ] { k = 2; };
          expectedError = undeclared "`attrsOf' over `int' and `attrsOf' over `str', whose element types do not merge";
        };
        test-a-laziness-clash-keeps-its-reason = {
          expr = x [ (door (t.attrsOf np.int)) (t.lazyAttrsOf np.int) ] { k = 2; };
          expectedError = undeclared "`attrsOf' and `lazyAttrsOf', which the first type's own `functor' does not reconcile";
        };
        test-a-door-return-whose-own-join-is-an-override-names-it = {
          expr = x [ (door rawExtra) (t.attrsOf np.int) ] { k = 2; };
          expectedError = undeclared (overrides "`attrsOf' over `int' and a partner over `int'");
        };
        test-a-door-return-whose-own-join-states-an-override-in-an-attrtag-tag-names-it = {
          expr = x [
            (t.attrsOf np.int)
            (door (joinsAs (np.attrTag { a = nixpkgsLib.mkOption { type = shortList; }; })))
          ] { };
          expectedError = undeclared (overrides "`attrsOf' over `int' and a partner over `int'");
        };
        test-a-door-return-whose-own-join-wraps-past-the-walk-fuel-is-refused-as-stating-an-override = {
          expr = x [ (t.attrsOf np.int) (door (joinsAs (nestList 32 shortList))) ] { };
          expectedError = undeclared (overrides "`attrsOf' over `int' and a partner over `int'");
        };
        test-a-door-return-whose-own-join-nests-an-override-names-it = {
          expr = x [ (t.mkOptionType (np.attrsOf shortList)) (t.attrsOf (t.listOf np.int)) ] { k = [ 2 ]; };
          expectedError = undeclared (overrides "`attrsOf' over `listOf' and a partner over `listOf'");
        };
      };

    # nixpkgs' `bothHave` guard: two declarations both stating `default`, `example`, `description` or
    # `apply` are refused, naming the field, the earliest declaration stating it and the one that states it
    # again, ahead of the type decision; the text keeps nixpkgs' "is already declared in", so modules.sh's
    # own pattern matches it. The values both engines read are `ci/tests/bothhave-guard.nix`'s.
    flake.testsError.bothhave-guard =
      let
        deep =
          decls:
          builtins.deepSeq
            (gm.evalModuleTree { } (
              map (d: {
                _file = d.file;
                options.deep = d.opt;
              }) decls
              ++ [ { config.deep = 1; } ]
            )).config.deep
            null;
        d = file: opt: { inherit file opt; };
        text =
          earlier: later: k:
          "^"
          + prelude.escapeRegex "gen-merge: The option `deep' in `${earlier}' is already declared in `${later}': both declarations state `${k}'"
          + "$";
        refuses = expr: msg: {
          inherit expr;
          expectedError = {
            type = "ThrownError";
            inherit msg;
          };
        };
      in
      {
        test-two-defaults-refused-by-name = refuses (deep [
          (d "dup-a.nix" (
            gm.mkOption {
              type = t.int;
              default = 2;
            }
          ))
          (d "dup-b.nix" (
            gm.mkOption {
              type = t.int;
              default = 2;
            }
          ))
        ]) (text "dup-a.nix" "dup-b.nix" "default");
        test-two-descriptions-refused-by-name = refuses (deep [
          (d "dup-a.nix" (
            gm.mkOption {
              type = t.int;
              description = "a";
            }
          ))
          (d "dup-b.nix" (
            gm.mkOption {
              type = t.int;
              description = "b";
            }
          ))
        ]) (text "dup-a.nix" "dup-b.nix" "description");
        test-two-examples-refused-by-name = refuses (deep [
          (d "dup-a.nix" (
            gm.mkOption {
              type = t.int;
              example = 1;
            }
          ))
          (d "dup-b.nix" (
            gm.mkOption {
              type = t.int;
              example = 2;
            }
          ))
        ]) (text "dup-a.nix" "dup-b.nix" "example");
        test-two-applies-refused-by-name = refuses (deep [
          (d "dup-a.nix" (
            gm.mkOption {
              type = t.int;
              apply = x: x + 1;
            }
          ))
          (d "dup-b.nix" (gm.mkOption { apply = x: x * 10; }))
        ]) (text "dup-a.nix" "dup-b.nix" "apply");
        # the raw form, no `mkOption` door on either side
        test-two-raw-defaults-refused-by-name = refuses (deep [
          (d "dup-a.nix" {
            _type = "option";
            type = t.int;
            default = 2;
          })
          (d "dup-b.nix" {
            _type = "option";
            type = t.int;
            default = 2;
          })
        ]) (text "dup-a.nix" "dup-b.nix" "default");
        # nixpkgs' `lib.mkOption` door
        test-two-nixpkgs-door-defaults-refused-by-name = refuses (deep [
          (d "dup-a.nix" (
            nixpkgsLib.mkOption {
              type = t.int;
              default = 2;
            }
          ))
          (d "dup-b.nix" (
            nixpkgsLib.mkOption {
              type = t.int;
              default = 2;
            }
          ))
        ]) (text "dup-a.nix" "dup-b.nix" "default");
        # N = 3, the pair not adjacent, and adjacent at the end; N = 4, the pair at the ends
        test-a-non-adjacent-pair-names-both-ends = refuses (deep [
          (d "dup-a.nix" (
            gm.mkOption {
              type = t.int;
              default = 2;
            }
          ))
          (d "dup-b.nix" (gm.mkOption { type = t.int; }))
          (d "dup-c.nix" (gm.mkOption { default = 3; }))
        ]) (text "dup-a.nix" "dup-c.nix" "default");
        test-an-adjacent-pair-at-the-end-names-it = refuses (deep [
          (d "dup-a.nix" (gm.mkOption { type = t.int; }))
          (d "dup-b.nix" (gm.mkOption { default = 2; }))
          (d "dup-c.nix" (gm.mkOption { default = 3; }))
        ]) (text "dup-b.nix" "dup-c.nix" "default");
        test-a-pair-at-the-ends-of-four-names-them = refuses (deep [
          (d "dup-a.nix" (
            gm.mkOption {
              type = t.int;
              default = 2;
            }
          ))
          (d "dup-b.nix" (gm.mkOption { type = t.int; }))
          (d "dup-c.nix" (gm.mkOption { description = "c"; }))
          (d "dup-d.nix" (gm.mkOption { default = 4; }))
        ]) (text "dup-a.nix" "dup-d.nix" "default");
        # both state `default` over types that do not merge: the guard fires first, as nixpkgs' does
        test-the-guard-fires-ahead-of-the-type-decision = refuses (deep [
          (d "dup-a.nix" (
            gm.mkOption {
              type = t.int;
              default = 2;
            }
          ))
          (d "dup-b.nix" (
            gm.mkOption {
              type = t.str;
              default = "x";
            }
          ))
        ]) (text "dup-a.nix" "dup-b.nix" "default");
      };

    # THE SHARED CLOSURE DECISION (lib/modules.nix, `removal.closure` over a record): a later walk of one collection
    # environment re-applies along the guard's decision, and decides every dropped occurrence against its own holder
    # (`keyedDrop`'s first arm, the same path), else walks in full. A module that CATCHES the guard's refused read
    # moves its own collection between environments; each shape below aborts as base does, on the infinite-recursion
    # channel, because the value stratum's read of it recurses (ADR-0008 §3). RED: a re-walk that keeps a different
    # file under a held key (no holder path at a dropped-whole level) serves `catchDropWhole` and
    # `catchDropWholeStaged`; one that skips the key-list check serves `catchKeyStaged`. The two cycle cells are the
    # depth control: a staged declaration reading its own type refuses by name, through the passes as base does.
    flake.testsError.closure-decision =
      let
        fx = ./tests/_fixtures/closure-decision;
        int = t.int;
        a0 = gm.mkOption {
          type = int;
          default = 0;
        };
        plain = {
          key = "plain";
          options.a = a0;
          config.b = 2;
          options.c = a0;
        };
        plainA = {
          key = "plain";
          options.a = a0;
        };
        leaf = {
          key = "leaf";
          options.b = gm.mkOption { type = int; };
        };
        imp = {
          key = "imp";
          imports = [ leaf ];
          config.a = 1;
        };
        staged =
          { options, ... }:
          {
            options.d =
              gm.mkOption { default = 5; }
              // (if options.a.type != null then { type = options.a.type; } else { });
          };
        caught = options: (builtins.tryEval (options ? a)).value;
        catcher =
          { options, ... }:
          {
            disabledModules = if caught options then [ { key = "leaf"; } ] else [ ];
          };
        catchImp =
          { options, ... }:
          {
            imports =
              if caught options then
                [
                  {
                    key = "extra";
                    config.c = 7;
                  }
                ]
              else
                [ ];
          };
        catchKey =
          { options, ... }:
          {
            key = if caught options then "k1" else "k0";
          };
        shiftImp =
          { options, ... }:
          {
            imports =
              if caught options then
                [
                  (fx + "/y.nix")
                  (fx + "/w.nix")
                ]
              else
                [
                  (fx + "/x.nix")
                  (fx + "/w.nix")
                ];
          };
        spy =
          { ... }:
          {
            key = "spy";
            config.c = 3;
          };
        disShift =
          { options, ... }: if caught options then { disabledModules = [ { key = "spy"; } ]; } else { };
        cyc =
          { options, ... }:
          {
            options.d = builtins.seq options.d.type (
              gm.mkOption {
                default = 5;
                type = int;
              }
            );
          };
        tree = c: ms: builtins.deepSeq (gm.evalModuleTree c ms).config null;
        # The uncatchable abort, on either channel: which one a cycle reaches is the evaluator's frame accounting,
        # not gen's (ADR-0033 L31-32, ledger OQ7); Determinate 3.24.3 counts selections towards max-call-depth.
        recurses = expr: {
          inherit expr;
          expectedError = {
            type = "EvalError";
            msg = "infinite recursion encountered|max-call-depth exceeded";
          };
        };
        refusesByName = expr: {
          inherit expr;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: a module read `options' while its own declarations were being folded";
          };
        };
      in
      {
        test-a-catching-removal-recurses = recurses (
          tree { } [
            plain
            imp
            catcher
          ]
        );
        test-a-catching-removal-under-the-passes-recurses = recurses (
          tree { } [
            plain
            imp
            staged
            catcher
          ]
        );
        test-a-catching-key-under-the-passes-recurses = recurses (
          tree { } [
            plain
            imp
            staged
            catchKey
          ]
        );
        test-a-catching-import-under-the-passes-recurses = recurses (
          tree { } [
            plain
            imp
            staged
            catchImp
          ]
        );
        test-a-catching-import-recurses = recurses (
          tree { } [
            plain
            imp
            catchImp
          ]
        );
        test-a-different-file-at-a-level-dropped-whole-recurses = recurses (
          tree { } [
            plainA
            (fx + "/dx.nix")
            (fx + "/da.nix")
          ]
        );
        test-a-different-file-at-a-level-dropped-whole-under-the-passes-recurses = recurses (
          tree { } [
            plainA
            staged
            (fx + "/dx.nix")
            (fx + "/da.nix")
          ]
        );
        test-an-import-shifting-files-under-one-key-recurses = recurses (
          tree { class = "nixos"; } [
            plain
            imp
            staged
            shiftImp
          ]
        );
        test-a-removal-shifting-between-passes-recurses = recurses (
          tree { } [
            plain
            imp
            staged
            spy
            disShift
          ]
        );
        test-a-staged-declaration-reading-its-own-type-refuses-by-name = refusesByName (
          tree { } [
            {
              options.e = a0;
            }
            cyc
          ]
        );
        test-a-staged-declaration-reading-its-own-type-beside-a-recorded-level-refuses-by-name =
          refusesByName
            (
              tree { } [
                {
                  options.e = a0;
                }
                cyc
                {
                  key = "k1";
                  config.e = 1;
                }
                { key = "k2"; }
              ]
            );
      };

    # A CATCH BELOW THE READ SERVES, ON A STAGED CHAIN (ADR-0033: divergence is inherited, never added). `c` reads
    # `w1`, each `w` the next, and the last reads `x`; `x` catches its own pass-0 refusal of `options ? o` and takes
    # `abort` only while `y`'s type is still refused. nixpkgs serves `c` at every chain length m. A ladder that reads
    # `x` only below the read serves it too; one that forces each pass's pending nodes before the next (an iterative
    # bottom-up ladder) meets `x` while `y` is refused and aborts uncatchably at every m, and no other cell here
    # sees it. Each cell's expected value is nixpkgs' own evaluation of the same modules. The m reach the ladder's
    # height: past about 290 the read aborts where nixpkgs serves, the filed ceiling, not pinned
    # here. The controls: an `x` that aborts once past pass 0, whatever `y` reads, aborts on both engines, so the
    # serving cells are not a harness reading an abort as a value.
    flake.testsError.staged-midchain =
      let
        chain =
          engine: always: m:
          let
            mk = engine.mkOption;
            bool = engine.types.bool;
            rd = options: k: if (options.${k}.type.name or "x") == "y" then { } else { };
            w = k: "w${toString k}";
          in
          [
            (
              { options, ... }:
              {
                options = {
                  o = mk {
                    type = bool;
                    default = true;
                  };
                  y =
                    mk {
                      type = bool;
                      default = true;
                    }
                    // rd options "o";
                  x =
                    mk {
                      type = bool;
                      default = true;
                    }
                    // (
                      if !(builtins.tryEval (options ? o)).success then
                        throw "p0"
                      else if !always && (builtins.tryEval (options.y.type.name or "x")).success then
                        { }
                      else
                        abort "mid-pass"
                    );
                  c =
                    mk {
                      type = bool;
                      default = true;
                    }
                    // rd options (w 1);
                }
                // builtins.listToAttrs (
                  builtins.genList (k: {
                    name = w (k + 1);
                    value =
                      mk {
                        type = bool;
                        default = true;
                      }
                      // rd options (if k + 1 == m then "x" else w (k + 2));
                  }) m
                );
              }
            )
          ];
        gmRead =
          always: m: (gm.evalModuleTree { specialArgs.lib = nixpkgsLib; } (chain gm always m)).config.c;
        npRead = always: m: (nixpkgsLib.evalModules { modules = chain nixpkgsLib always m; }).config.c;
        serves = m: {
          expr = gmRead false m;
          expected = npRead false m;
        };
        aborts = expr: {
          inherit expr;
          expectedError = {
            type = "Abort";
            msg = "mid-pass";
          };
        };
      in
      {
        test-a-catch-below-the-read-serves-at-m-1 = serves 1;
        test-a-catch-below-the-read-serves-at-m-50 = serves 50;
        test-a-catch-below-the-read-serves-at-m-150 = serves 150;
        test-a-catch-below-the-read-serves-at-m-290 = serves 290;
        test-an-abort-past-pass-0-aborts-at-m-1-control = aborts (gmRead true 1);
        test-an-abort-past-pass-0-aborts-at-m-150-control = aborts (gmRead true 150);
        test-nixpkgs-aborts-the-same-chain-control = aborts (npRead true 1);
      };

    # THE OUTPUT SLOT OVER `raw` REFUSES BY NAME (`tests/output-slot-over-raw.nix` holds its law): a
    # definition pair its law cannot serve is refused with gen-merge's conflict text, at the full location
    # and naming both files, on nixpkgs' engine and on gen-merge's alike. Five shapes: unequal scalars, an
    # unequal key below the top level (`x.p.a`), two derivations with two `outPath`s, a list beside an
    # attrset, and a construction beside a plain body (a construction is never rebuilt). RED: the leaf that
    # serves the head (`tests/_fixtures/output-slot-relatives.nix` `serveHead`) serves all five; den v1's
    # copy refuses in its own words and names no file.
    flake.testsError.output-slot-over-raw =
      let
        slot = import ./tests/_fixtures/output-slot-over-raw.nix {
          lib = nixpkgsLib;
          inherit genMerge;
        };
        drv = op: {
          type = "derivation";
          outPath = op;
          name = "d";
        };
        cases = {
          scalarNe = {
            defs = [
              1
              2
            ];
            at = "x";
            shown = [
              "2"
              "1"
            ];
          };
          nestedNe = {
            defs = [
              { p.a = 1; }
              { p.a = 2; }
            ];
            at = "x\\.p\\.a";
            shown = [
              "2"
              "1"
            ];
          };
          drvNe = {
            defs = [
              (drv "/nix/store/aaaa-d")
              (drv "/nix/store/bbbb-d")
            ];
            at = "x";
            shown = [
              "<a set>"
              "<a set>"
            ];
          };
          mixed = {
            defs = [
              [ 1 ]
              { a = 1; }
            ];
            at = "x";
            shown = [
              "<a set>"
              "<a list>"
            ];
          };
          mintMixed = {
            defs = [
              {
                __mint = "m";
                l = [ 1 ];
              }
              { l = [ 2 ]; }
            ];
            at = "x";
            shown = [
              "<a set>"
              "<a set>"
            ];
          };
        };
        mods =
          L: c:
          [
            {
              _file = "/decl.nix";
              options.x = L.mkOption { type = slot; };
            }
          ]
          ++ nixpkgsLib.imap1 (i: v: {
            _file = "/def${toString i}.nix";
            config.x = v;
          }) c.defs;
        value =
          eng: c:
          let
            cfg =
              if eng == "np" then
                (nixpkgsLib.evalModules { modules = mods nixpkgsLib c; }).config
              else
                (genMerge.evalModuleTree { } (mods genMerge c)).config;
          in
          force cfg.x;
      in
      nixpkgsLib.listToAttrs (
        nixpkgsLib.concatMap
          (
            eng:
            nixpkgsLib.mapAttrsToList (
              n: c:
              nixpkgsLib.nameValuePair "test-${eng}-${n}-refuses-at-its-location-naming-both-files" {
                expr = value eng c;
                expectedError = {
                  type = "ThrownError";
                  msg = "^gen-merge: the option `${c.at}' has conflicting definitions:\n- In `/def2\\.nix': ${builtins.elemAt c.shown 0}\n- In `/def1\\.nix': ${builtins.elemAt c.shown 1}$";
                };
              }
            ) cases
          )
          [
            "np"
            "gen"
          ]
      );

    # A copy of a built submodule record re-entered through gen's `mkOptionType` door, its
    # `substSubModules` rewritten to a value that cannot be applied, is refused by name when an option
    # of its type is rebuilt, in both engines, where nixpkgs aborts on its own twin (parity-defect rule
    # (3): silent or abort to a named refusal). Before, `5`, `{ }` and `null` kept the base's rebuild
    # unannounced and a functor returning `5` aborted. A functor returning itself is not here: it aborts
    # (stack overflow) as on main and in nixpkgs, since refusing it would need a depth bound, barred at this
    # interface (ADR-0033; abort for abort). The served rows, an applicable rewrite and a copy stating no module
    # set: `ci/tests/nixpkgs-protocol.nix`.
    flake.testsError.copy-rebuild =
      let
        base = t.submodule {
          options.x = gm.mkOption {
            type = t.int;
            default = 1;
          };
        };
        rewrites = {
          null = null;
          an-integer = 5;
          a-set = { };
          a-functor-returning-an-integer = {
            __functor = _: 5;
          };
        };
        door =
          v:
          gm.mkOptionType (
            builtins.removeAttrs (base // { substSubModules = v; }) [
              "functor"
              "typeMerge"
              "__mint"
              "__okAt"
              "__payload"
              "__sealed"
              "__typeSelf"
            ]
          );
        read =
          eng: v:
          let
            mods = mkOption: [
              {
                options.o = mkOption {
                  type = door v;
                  default = { };
                };
                config.o.x = 2;
              }
            ];
          in
          force (
            if eng == "np" then
              (nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption; }).config.o
            else
              (gm.evalModuleTree { } (mods gm.mkOption)).config.o
          );
      in
      nixpkgsLib.listToAttrs (
        nixpkgsLib.concatMap
          (
            eng:
            nixpkgsLib.mapAttrsToList (
              n: v:
              nixpkgsLib.nameValuePair "test-${eng}-a-copy-rewriting-its-rebuild-to-${n}-is-refused-by-name" {
                expr = read eng v;
                expectedError = {
                  type = "ThrownError";
                  msg = "^gen-merge: `mkOptionType': the option type `submodule' is a copy of a built record whose `substSubModules' is rewritten to a value that cannot be applied ";
                };
              }
            ) rewrites
          )
          [
            "np"
            "gen"
          ]
      );

    # A door's return for an unmarked `// { check; verify }` copy of a v2 nixpkgs container states the coherence
    # that copy declared (`rebuildClosed.root`), so its refusal is the raw copy's, by name: in
    # nixpkgs' `lib.evalModules` nixpkgs' own coherence guard, at the root and inside a union; in gen's engine at
    # the root, `adHocFold`'s. Both doors, the admitted definition. Red, every cell, with the door's check stating
    # `isV2MergeCoherent = true` whatever its copy declared: each is then served. `defineType` over the same copies
    # returns the stock record closed under its rebuilds, its own check stating the coherence a module-set copy declared
    # (`rebuildClosed.top`). Red, its union cell, with that door routed to `rebuildClosed` alone: it is then
    # served.
    flake.testsError.door-container-verify-copy =
      let
        gs = t.submodule {
          key = "door-container-verify-copy-error-gs";
          options.a = gm.mkOption {
            type = t.int;
            default = 0;
          };
        };
        ns = nixpkgsLib.types.submodule {
          key = "door-container-verify-copy-error-ns";
          options.a = nixpkgsLib.mkOption {
            type = nixpkgsLib.types.int;
            default = 0;
          };
        };
        checkVerify =
          ty:
          ty
          // {
            check = v: ty.check v && !(builtins.isAttrs v && (v.a or null) == 2);
            verify = _: null;
          };
        inUnion = ty: nixpkgsLib.types.either ty nixpkgsLib.types.int;
        npRead =
          ty: v:
          force
            (nixpkgsLib.evalModules {
              modules = [
                { options.x = nixpkgsLib.mkOption { type = ty; }; }
                { x = v; }
              ];
            }).config.x;
        genRead =
          ty: v:
          force
            (gm.evalModuleTree { } [
              { options.x = gm.mkOption { type = ty; }; }
              { x = v; }
            ]).config.x;
        guard =
          d:
          "^The option `x' has a type `${d}' that uses\nan ad-hoc `type // \\{ check = \\.\\.\\.; \\}' override, which is incompatible with\nthe v2 merge mechanism\\.\n";
        cells = door: {
          "test-${door.name}-attrsOf-of-a-nixpkgs-submodule-in-a-union-meets-nixpkgs-guard" = {
            expr = npRead (inUnion (door.f (checkVerify (nixpkgsLib.types.attrsOf ns)))) { k.a = 1; };
            expectedError = {
              type = "ThrownError";
              msg = guard "attribute set of \\(submodule\\)";
            };
          };
          "test-${door.name}-either-of-a-gen-submodule-at-the-root-meets-nixpkgs-guard" = {
            expr = npRead (door.f (checkVerify (nixpkgsLib.types.either gs nixpkgsLib.types.str))) { a = 1; };
            expectedError = {
              type = "ThrownError";
              msg = guard "\\(submodule\\) or string";
            };
          };
          "test-${door.name}-either-of-a-gen-submodule-at-the-root-is-refused-by-name-in-gen" = {
            expr = genRead (door.f (checkVerify (nixpkgsLib.types.either gs nixpkgsLib.types.str))) { a = 1; };
            expectedError = {
              type = "ThrownError";
              msg = "^gen-merge: the option `x' has a type `\\(submodule\\) or string' that uses an ad-hoc `type // \\{ check = \\.\\.\\.; \\}' override, which the v2 merge protocol refuses; state the check with `addCheck' instead$";
            };
          };
        };
      in
      cells {
        name = "mkOptionType";
        f = gm.mkOptionType;
      }
      // cells {
        name = "types-mkOptionType";
        f = t.mkOptionType;
      }
      // cells {
        name = "defineType";
        f = t.defineType;
      };

    # A stock container of a gen submodule, copied `// { check; verify }`, is stock-owned: `deriveType` over it states the
    # incoherence the copy declared, and a door over a stock union holding that derivation is homed as the union raw.
    # In nixpkgs' `lib.evalModules` each route meets nixpkgs' own coherence guard, by the phrase it meets raw, with the
    # admitted definition (`tests/stock-owned-door-coherence.nix` reads the same rows by value). Red, every cell but the
    # two raw copies (controls), with the stock-owned door stating gen's constant coherence: each is then served.
    flake.testsError.stock-owned-door-coherence =
      let
        np = nixpkgsLib.types;
        gs = t.submodule {
          key = "stock-owned-door-coherence-error-gs";
          options.a = gm.mkOption {
            type = t.int;
            default = 0;
          };
        };
        copy =
          ty:
          ty
          // {
            check = v: ty.check v && !(builtins.isAttrs v && (v.a or null) == 3);
            verify = _: null;
          };
        derive = ty: gm.deriveType { } "stock-owned-door-coherence-error" ty;
        npRead =
          ty: v:
          force
            (nixpkgsLib.evalModules {
              modules = [
                { options.x = nixpkgsLib.mkOption { type = ty; }; }
                { x = v; }
              ];
            }).config.x;
        guard =
          d:
          "^The option `x' has a type `${d}' that uses\nan ad-hoc `type // \\{ check = \\.\\.\\.; \\}' override, which is incompatible with\nthe v2 merge mechanism\\.\n";
        refused = d: {
          type = "ThrownError";
          msg = guard d;
        };
        routes = {
          raw = ty: ty;
          mkOptionType = gm.mkOptionType;
          defineType = t.defineType;
        };
        ten = np.attrsOf gs;
      in
      {
        test-derive-of-a-stock-union-at-the-root-meets-nixpkgs-guard = {
          expr = npRead (derive (copy (np.either gs np.str))) { a = 1; };
          expectedError = refused "\\(submodule\\) or string";
        };
        test-a-stock-union-at-the-root-meets-nixpkgs-guard-raw = {
          expr = npRead (copy (np.either gs np.str)) { a = 1; };
          expectedError = refused "\\(submodule\\) or string";
        };
        test-derive-of-a-stock-attrsOf-in-a-union-meets-nixpkgs-guard = {
          expr = npRead (np.either (derive (copy ten)) np.str) { n.a = 1; };
          expectedError = refused "attribute set of \\(submodule\\)";
        };
        test-a-stock-attrsOf-in-a-union-meets-nixpkgs-guard-raw = {
          expr = npRead (np.either (copy ten) np.str) { n.a = 1; };
          expectedError = refused "attribute set of \\(submodule\\)";
        };
      }
      // nixpkgsLib.mapAttrs' (
        n: f:
        nixpkgsLib.nameValuePair "test-${n}-of-a-stock-union-of-a-stock-derivation-meets-nixpkgs-guard" {
          expr = npRead (f (np.either (derive (copy ten)) np.int)) { n.a = 1; };
          expectedError = refused "attribute set of \\(submodule\\)";
        }
      ) routes;

    # ── A RE-HOMED NIXPKGS `either` / `oneOf` REFUSES AN AD-HOC v2 MEMBER BY GEN'S AD-HOC RULE ──
    # The value plane (`tests/either-ad-hoc-rehome.nix`) pins that the union refuses, as the twin does; these pin WHICH
    # refusal: gen's `adHocFold`, naming the member's type, in the twin's refusal family (nixpkgs'
    # `checkV2MergeCoherence`), and not the union's own "no single `either' member accepts". A widened check admits the
    # definition and the member's v2 merge rejects it. The adjacent negative is the same union over the member's own
    # coherent check, whose own merge keeps its refusal.
    flake.testsError.either-ad-hoc-rehome =
      let
        np = nixpkgsLib.types;
        sub = t.submodule {
          key = "either-ad-hoc-rehome-sub";
          options.a = gm.mkOption {
            type = np.int;
            default = 0;
          };
          options.b = gm.mkOption {
            type = np.int;
            default = 0;
          };
        };
        widen = ty: ty // { check = _: true; };
        at =
          ty: v:
          builtins.deepSeq
            (gm.evalModuleTree { } [
              {
                _file = "a.nix";
                options.x = gm.mkOption { type = ty; };
              }
              {
                _file = "b.nix";
                x = v;
              }
            ]).config.x
            null;
        adHoc = d: {
          type = "ThrownError";
          msg = "^gen-merge: the option `x' has a type `${d}' that uses an ad-hoc `type // \\{ check = \\.\\.\\.; \\}' override, which the v2 merge protocol refuses; state the check with `addCheck' instead$";
        };
      in
      {
        # a definition the union once served through the submodule
        test-a-widened-member-refuses-a-definition-the-other-member-takes = {
          expr = at (np.either (widen (np.listOf np.int)) sub) { a = 1; };
          expectedError = adHoc "list of signed integer";
        };
        # a definition neither member's merge takes: the ad-hoc refusal, not the union's
        test-a-widened-member-refuses-a-definition-no-member-takes-by-the-ad-hoc-rule = {
          expr = at (np.either (widen (np.listOf np.int)) sub) 1.5;
          expectedError = adHoc "list of signed integer";
        };
        test-a-widened-member-of-a-one-of-refuses-by-the-ad-hoc-rule = {
          expr = at (np.oneOf [
            (widen (np.listOf np.int))
            sub
          ]) 1.5;
          expectedError = adHoc "list of signed integer";
        };
        # a module set nulled to state none, through a door, is judged as no module set
        test-a-widened-nulled-module-set-through-derive-type-refuses-by-the-ad-hoc-rule = {
          expr = at (np.either (gm.deriveType { } "either-ad-hoc-rehome" (
            t.nullOr sub
            // {
              check = _: true;
              getSubModules = null;
            }
          )) t.int) 1.5;
          expectedError = adHoc "null or \\(submodule\\)";
        };
        # the adjacent negative: a definition the coherent member's check admits and its own merge rejects keeps that
        # merge's refusal, not the ad-hoc one
        test-control-the-coherent-member-keeps-its-own-merge-refusal = {
          expr = at (np.either (np.listOf np.int) sub) [ "s" ];
          expectedError = {
            type = "ThrownError";
            msg = "^A definition for option `x\\.\"\\[definition 1-entry 1\\]\"' is not of type `signed integer'\\. Definition values:\n- In `b\\.nix': \"s\"$";
          };
        };
      };
  };
}
