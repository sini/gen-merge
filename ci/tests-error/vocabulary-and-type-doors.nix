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
    declaredTwice
    gm
    realize
    t
    ;
in
{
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
}
