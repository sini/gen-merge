# gen-merge public API — the byte-mode module MERGE engine (`evalModuleTree`).
#
# The MERGE half of the pure-gen module system: reproduces `lib.evalModules` + `lib.types`-merge
# OUTPUT for den's surface with zero nixpkgs (design spec
# `gen-specs/gen-resolve/2026-07-02-evalmoduletree-byte-mode-design.md`). Checking is gen-types'
# job (spec §4); gen-merge owns the def→value fold + the structural strategies.
#
# Class layering: gen-prelude → gen-types → **gen-merge** → { gen-schema, gen-aspects }; BELOW
# gen-resolve (the schedule-only conductor). Function <=> deps (convention §8): this file has deps,
# so it is a function of named VALUES.
#
#   prelude : gen-prelude.lib (the pure builtins/utility base)
#   types   : gen-types.lib (the injected leaf CHECKERS — { <name> = { verify; check; } }).
#             REQUIRED, no default — the `memo` precedent below. A defaulted vocabulary cannot be
#             told apart from a forgotten one: `{ }` now publishes a strategies-only namespace (it
#             once threw from inside), so a `types ? { }` default would hand a caller who forgot the
#             argument a namespace with no leaves, where a missing required formal aborts AT THE
#             CALL SITE naming `types`. Every construction in this repo and every by-path consumer
#             already passes it explicitly, swept. The checker contract is
#             `verify : v -> null|err`.
#             It is the gen-types LIBRARY, bound by its roster key, and not a pluggable leaf
#             vocabulary: the core builds every exported type through gen-types' check-witness
#             protocol (`witnessRecord`, `witnessedCheck`, `rewritesCheck`), so a `types` without it is refused by
#             name at construction (owner-ruled). A nixpkgs `lib.types` value is
#             still accepted wherever a type is, as a FOREIGN VALUE through the protocol boundary
#             (`lib/interface.nix`); it is never the vocabulary. The foreign-vocabulary mode this
#             formal once documented is withdrawn, and a consumer needing one gets a parameter of
#             its own rather than this slot.
#             WHAT THE ASSEMBLY CHECKS OF IT, and no more: that it is an untagged attribute set
#             (`vocabularyDefect` below — a null, a list, or a tagged value such as a flake's
#             outputs refuses by name), that it carries the check-witness protocol and that the
#             protocol agrees with the test this library restates inline (the same door), that
#             each type-shaped member imports through the refusing import environment
#             (`importLeaf`), and that every name it shares with this library's strategies is
#             declared in `types-allowlist.nix`. Beyond the protocol, which names it carries is
#             not judged: a name it shares UNdeclared with the strategies refuses, by name, when
#             demanded, and every other name still publishes. Members that are neither a type
#             record nor a function pass through unexamined, and a function member is examined
#             only when applied.
#   memo    : gen-memo.lib (ADR-0008 item 2 — the ONE incremental plane's reuse DECISION,
#             `warmDecision`). REQUIRED, no default: gen-merge computes the bipartite
#             contribution-relation FACT (design spec §2.1) and hands it to gen-memo, which decides
#             `isClean` over it — this library no longer decides reuse on its own footprint set.
#   scope   : gen-scope.lib (ADR-0006, ADR-0008 §1 — the ONE universal graph evaluator). REQUIRED,
#             no default, and bound HERE rather than at `evalModuleTree` because that is the only
#             channel reaching `lib/types.nix`'s structural folds: `submodule`'s `mergeDefs` is a
#             2-arity protocol field (`loc: defs`) the engine invokes through `ownFold` from the
#             top-level binding `mergeDefsWith`, over a type value `strategies` constructs before
#             any per-call argument exists. `core` closes over it once, `types.nix` inherits
#             `evalModuleTree` from `core`, and every nested invocation acquires the evaluator
#             without naming it — so NO call site anywhere changes. Measured both ways:
# a per-call formal reddens `types.submodule` with
#             `called without required argument 'scope'` through `lib/types.nix:298`.
#             The foreclosed arm is a DEFAULT: a defaulted formal cannot refuse, and the door below
#             is the component. The convention `types`/`memo` state above governs here too.
#   lib     : the library every module receives as its `lib` argument, as nixpkgs'
#             `lib/modules.nix` is `{ lib }:` (owner-ruled). An instantiation
#             PARAMETER, not a dependency: nothing here reads it. Omitted, it injects no `lib`, so a
#             module reading one is refused by name as before. Given, it is what its modules receive.
#             A given `null` is no library: nixpkgs' module system, which reads its `lib` itself, aborts
#             every evaluation over one; this engine reads it nowhere, so it refuses it by name exactly
#             where a module reads it, and an evaluation no module of which reads `lib` is served. A
#             caller's `specialArgs.lib = null` is still delivered, as there. Whether it was given is the
#             argument set's key, read through `args` (an already-interned name) and never by testing
#             the value, which would force it.
#
# The entry is the instance constructor (`./instance.nix`) on the surface this library publishes, so these formals are
# its formals and the argument set reaches it as given (whether `lib` was passed stays the set's key, `args ? lib`).
import ./instance.nix false
