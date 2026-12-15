{
  inputs = {
    gen-harness.url = "github:sini/gen-harness";
    gen-prelude.url = "github:sini/gen-prelude";
    gen-types.url = "github:sini/gen-types";
    # The comparison MACHINERY (ci/tests/differential.nix, consumer.nix, subjects.nix). It enters on the TEST plane and not on
    # the library's, which is the same placement `nixpkgs` gets below and for the same reason: an
    # instrument the engine is measured by must not become a node in the engine's own lock. It is
    # dependency-free — its whole surface is written in `builtins` — so pinning it adds exactly one
    # node here and nothing to `../flake.nix`.
    gen-differential.url = "github:sini/gen-differential";
    # The incremental plane (ADR-0008 item 2) — see `../flake.nix`'s own comment. Pinned again here
    # because the CI flake does not follow the library flake's inputs (same precedent as
    # gen-prelude/gen-types above, each pinned independently at both layers).
    gen-memo.url = "github:sini/gen-memo";
    # The ONE universal graph evaluator (ADR-0006) — see `../flake.nix`'s own comment. Pinned again
    # here for the reason gen-prelude/gen-types/gen-memo are: the CI flake does not follow the
    # library flake's inputs, and a `../lib` constructed BY PATH reaches no flake output, so every
    # construction below has to supply `scope` itself.
    gen-scope.url = "github:sini/gen-scope";
    # nixpkgs is the CI runner's dependency (nix-unit harness, treefmt) and supplies the `lib` the
    # test modules use — including the evalModules-equivalence ORACLE's reference side (spec §3).
    # The library itself (../lib) is nixpkgs-lib-free (ci/tests/purity.nix enforces this).
    nixpkgs.url = "https://channels.nixos.org/nixos-unstable/nixexprs.tar.xz";
    # The replacement bar's stage-3 subject (ADR-0039, `hm-bar.nix`): home-manager's source tree, its
    # test suite and its option docs, evaluated on the nixpkgs above. A REFERENCE pin, as nixpkgs is:
    # environment both arms evaluate, never the change under test. `flake = false`: the arm reads the
    # tree and never the flake's outputs, so the lock gains this one node and home-manager's own nixpkgs
    # pin has no node to enter through. master tracks nixpkgs unstable, as the input above does.
    home-manager = {
      url = "github:nix-community/home-manager";
      flake = false;
    };
    # The replacement bar's stage-4 subjects (ADR-0039, `fp-bar.nix`): flake-parts' own tests and
    # templates, and two real flakes built on it. REFERENCE pins, as home-manager is. `flake = false`:
    # the arm calls each tree's `flake.nix` itself, handing every real flake this flake-parts and the
    # nixpkgs above, so no real flake's own lock enters this one. flake-parts' tree is `flake-parts-src`: an
    # input named `flake-parts` is gen-harness' tool override (`mkCi.nix`'s `resolve`), the flake-parts that
    # builds this flake.
    flake-parts-src = {
      url = "github:hercules-ci/flake-parts";
      flake = false;
    };
    nix-fast-build = {
      url = "github:Mic92/nix-fast-build";
      flake = false;
    };
    hercules-ci-effects = {
      url = "github:hercules-ci/hercules-ci-effects";
      flake = false;
    };
  };

  outputs =
    inputs@{
      gen-harness,
      gen-prelude,
      gen-types,
      gen-differential,
      gen-memo,
      gen-scope,
      ...
    }:
    let
      # ★ ONE BINDING FOR THE SUBSTRATE, and here that is load-bearing rather than tidy. The standalone
      # -entry cell compares the ROOT `default.nix`'s applied surface against the flake's `lib` output,
      # and that comparison is only a reading of the SHIM if both sides are built over the same
      # substrate. Two separate `gen-prelude.lib` expressions would let the cell pass while comparing
      # two different builds, which is the shape of a tautology rather than a test.
      #
      # It also cannot come from the harness: `genPrelude` there is a VENDORED single function
      # (`hasInfix`), deliberately not the library, and a suite needing more supplies its own from
      # gen-prelude at its own root — which this is.
      prelude = gen-prelude.lib;
      genTypes = gen-types.lib;
      # The gen-types FLAKE itself, for the one cell asserting that passing it where its `lib` belongs
      # refuses by name (tests-error.nix, `linkset-vocabulary`).
      genTypesFlake = gen-types;
      # gen-algebra, the library gen-types is built over, for the cells handing its `either` (a combinator record,
      # not a type) to this library's `either` (tests/member-read.nix, tests-error-member-read.nix).
      genAlgebra = import "${inputs.gen-types.inputs.gen-algebra}/lib";
      # ADR-0008 item 2 — the ONE incremental plane. Bound once, same substrate precedent as
      # `prelude` above: every `../lib` instance this file builds shares this one `genMemo`.
      genMemo = gen-memo.lib;
      # ADR-0006 — the ONE universal graph evaluator, bound once for the same reason as `prelude`
      # and `genMemo`: every `../lib` instance this file builds drives its module-tree knot on THIS
      # value, so "one instance" is a property of this binding rather than of a convention.
      genScope = gen-scope.lib;
      genMerge = import ../lib {
        inherit prelude;
        types = genTypes;
        memo = genMemo;
        scope = genScope;
      };
      # The engine as a nixpkgs-shaped REQUEST function, `{ modules; specialArgs?; … }`. The published
      # door takes its options first and the module list last, and nixpkgs'
      # `lib.evalModules` takes one record; the suites that run the two engines side by side, or that
      # build a request as data, call this bridge for the gen arm so both arms take one request.
      evalRequest = r: genMerge.evalModuleTree (removeAttrs r [ "modules" ]) r.modules;
      # nixpkgs' `lib`, for the reference side of the oracles and for nixpkgs types run on the engine
      # (ci/tests/compat-nixpkgs-types.nix). A nixpkgs type enters as a FOREIGN VALUE at an option,
      # through the protocol boundary, and never as the `types` vocabulary: that slot is gen-types',
      # and `../lib` stays nixpkgs-free (purity.nix).
      nixpkgsLib = import "${inputs.nixpkgs}/lib";
      # Internal core seam (lib/modules.nix) — the collection predicates that are NOT on the public
      # `lib/default.nix` surface (the lint-predicate export precedent: additive to core, public surface
      # unchanged). The shipped API (`pureModule`, `evalModuleTree`) is exercised via `genMerge`.
      genLinkset = import ../lib/linkset.nix { inherit prelude; };
      genMergeCore = import ../lib/modules.nix {
        inherit prelude;
        priority = import ../lib/priority.nix { inherit prelude; };
        memo = genMemo;
        scope = genScope;
        # The vocabulary over this core: the knot `lib/default.nix` ties, tied the same way here.
        strategies = genMergeVocab;
        # gen-types, for the check-witness protocol the core builds and reads every export by.
        types = genTypes;
        # The published leaves, the knot `lib/default.nix` ties as `completedLeaves`.
        leaves = genMerge.types;
        # `genMerge`'s instantiation: no `lib`.
      };
      # The protocol boundary (lib/interface.nix) and the type VOCABULARY, on the internal seam. The
      # boundary is reached through the core rather than re-imported, so the suite reads the same
      # binding the library does; the vocabulary is imported directly for `mkType`, the gen record
      # WITHOUT its foreign expression, which is the operand every C-2 reading is taken on.
      inherit (genMergeCore) interface;
      genMergeVocab = import ../lib/types.nix {
        inherit prelude;
        types = genTypes;
        core = genMergeCore;
      };
      # A gen-merge instance over a CALLER-SUPPLIED leaf vocabulary. The `types` parameter is this
      # library's UNCONTROLLED input — it means the gen-types library, and whatever a caller hands it
      # instead is refused by name or assembled — and the namespace assembly has to be total over it. This is the only way a suite can reach the
      # PUBLISH path's refusal at all: `genMerge` above is built over the shipped roster, and a roster
      # that behaves cannot exercise a refusal.
      genMergeWith =
        types:
        import ../lib {
          inherit prelude types;
          memo = genMemo;
          scope = genScope;
        };
      # A gen-merge instance over a CALLER-SUPPLIED incremental plane (spec §3 O1 — the seam test):
      # `memo` is the other uncontrolled input `lib/default.nix` names, so a suite substituting an
      # adversarial `warmDecision` (always-dirty / always-clean) reaches gen-merge's SPLICE gate
      # through the same `../lib` entry point every other instance here uses, rather than a private
      # bypass that only exercises the substitution and not the seam.
      genMergeWithMemo =
        memo:
        import ../lib {
          inherit prelude memo;
          types = genTypes;
          scope = genScope;
        };
      # A gen-merge instance over a CALLER-SUPPLIED evaluator. `scope` is the third uncontrolled
      # input `lib/default.nix` names, and this is the only way a suite can reach its DOOR at all:
      # `genMerge` above is built over the real gen-scope, and an evaluator that answers cannot
      # exercise a refusal. Same `../lib` entry point as every other instance here, never a private
      # bypass that would exercise the door's reason function without exercising the door.
      genMergeWithScope =
        scope:
        import ../lib {
          inherit prelude scope;
          types = genTypes;
          memo = genMemo;
        };
      # A gen-merge instance over a CALLER-SUPPLIED `lib`, the instantiation parameter every module
      # receives as its `lib` argument. Same `../lib` entry point as the instances
      # above; `genMerge` is the one built with none.
      genMergeWithLib =
        lib:
        import ../lib {
          inherit prelude lib;
          types = genTypes;
          memo = genMemo;
          scope = genScope;
        };
      # The replacement bar's bridge itself (`modules-sh-lib.nix`, the file stages 1-3 run): nixpkgs'
      # `lib` with `evalModules` replaced by this engine, wired as `modules-sh.nix` wires it. A cell
      # over it reads what the bar's modules read, so an edit to the bridge moves the cell.
      modulesShLib = import ./modules-sh-lib.nix {
        orig = nixpkgsLib;
        libSrc = ../lib;
        genPreludeSrc = inputs.gen-prelude;
        genIdentitySrc = inputs.gen-scope.inputs.gen-identity;
        genGraphSrc = inputs.gen-scope.inputs.gen-graph;
        genTypesSrc = inputs.gen-types;
        genAlgebraSrc = inputs.gen-types.inputs.gen-algebra;
        genMemoSrc = inputs.gen-memo;
        genScopeSrc = inputs.gen-scope;
      };
      # The comparison machinery, bound once so the differential suite and any later consumer read
      # the same instrument. `lib` (nixpkgs, harness-supplied) is the REFERENCE side there, exactly
      # as it is for the equivalence oracle — the two instruments assert over one reference by
      # construction rather than by two files agreeing about which nixpkgs they meant.
      differential = gen-differential.lib;
      # gen-differential's own subject (its `ci/tests/_arms.nix`, read from the pinned source), the
      # first entry of the two-subject roster `subjects.nix` guards. Its seam re-imports nixpkgs'
      # module source into nixpkgs' own fixpoint, so path and `lib` come from the one `nixpkgs` above.
      differentialArms = import "${gen-differential}/ci/tests/_arms.nix" {
        inherit nixpkgsLib;
        nixpkgsSrc = inputs.nixpkgs;
        genDifferential = differential;
      };
    in
    gen-harness.lib.mkCi {
      inherit inputs;
      name = "gen-merge";
      # `testModules` is the whole of `flake.tests`, and `flake.tests` is the whole of what the
      # batch asserter behind `checks.default` quantifies over. Cells that assert an ERROR cannot
      # live there — the asserter forces `expr` unconditionally, so a throwing `expr` crashes the
      # gate rather than failing a cell. They are therefore outside this tree by construction, on
      # their own output: `./tests-error.nix`, read by `ci --tests-error` and `checks.tests-error`.
      testModules = ./tests;
      readRoots = [ ./tests-error ];
      specialArgs = {
        inherit
          genMerge
          evalRequest
          genTypes
          prelude
          nixpkgsLib
          genMergeCore
          genLinkset
          genMergeVocab
          genMergeWith
          genMergeWithMemo
          genMergeWithScope
          genMergeWithLib
          modulesShLib
          genMemo
          genTypesFlake
          genAlgebra
          genScope
          interface
          differential
          differentialArms
          ;
      };
      extraModules = [
        ./tests-error.nix
        # `types.postFold`'s refusals, over the cases its value cells read (`tests/post-fold.nix`).
        ./tests-error-post-fold.nix
        # P5's scanner: one generated error-plane cell per (public operation, wrong-shape arm), and
        # its exceptions register beside it.
        ./tests-error-p5-scan.nix
        # `tests/null-chain-witness.nix`'s K-lcyc finite unfolding evidence, by its message.
        ./tests-error-null-chain.nix
        # A union's checked membership: a member that is no type, refused at `check` and named at the fold.
        ./tests-error-member-read.nix
        # A door declared beside a gen-native type: the refusals, the aborts, and the key agreement's conjuncts.
        ./tests-error-door-earlier-key.nix
        # A foreign `addCheck` over a gen submodule below chains of nixpkgs containers, and a two-position container.
        ./tests-error-foreign-depth-attribution.nix
        # A null instance's type evaluated inside another instance's evaluation: its `lib` read refused by name.
        ./tests-error-nested-instance.nix
        # One option redeclared through the `mkOptionType` door: which check refuses, in which order, and its `verify` gate.
        ./tests-error-redeclared-door.nix
        # Forcing inclusion: the functor read at a second typed declaration, where nixpkgs reads it too.
        ./tests-error-forcing-inclusion.nix
        # `tests/refusal-carry.nix`'s refusal texts: one text wherever a leaf's refusal is thrown, both `verify` forms.
        ./tests-error-refusal-carry.nix
        # The per-process cells: verdicts that are PROCESS EXITS (uncatchable aborts), one
        # fixture per evaluator process. Exposed as `apps.<system>.tests-process` and run by
        # `ci --tests-process` under the column's evaluator, never as a sandboxed check.
        ./tests-process.nix
        # Every bar's `--fold`, run with no evaluator: a sandboxed check (`checks.bar-fold`).
        ./bar-fold.nix
        # hm-bar's and fp-bar's memory budget over planted cgroup trees: a sandboxed check (`checks.bar-budget`).
        ./bar-budget.nix
        # Verbatim `gen-types` namespaces re-handed on `lib.types`; each is a foreign eval's surface,
        # so `checks.root-surface` forces the re-export site to WHNF and stops without descending.
        {
          gen.ci.rootSurface.foreign = {
            "types.mkValidator" = "gen-types lib.mkValidator";
            "types.refinements" = "gen-types lib.refinements";
            "types.typeWitness" = "gen-types lib.typeWitness";
          };
        }
      ];
    };
}
