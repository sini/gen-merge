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
    skeleton
    t
    ;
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
in
{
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
          msg = "^gen-merge: a definition for option `o' is not of type `tally'\\. Definition values:\n- In `a\\.nix': \"a\"\nexpected type 'tally' but value \"a\" is of type 'string'$";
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
        msg = "^gen-merge: option `x' has definitions `attrs' cannot consume \\(a\\.nix\\)[.] Definition values:\n- In `";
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
        msg = "^gen-merge: option `x' has definitions `attrsOf' cannot consume \\(a\\.nix\\)[.] Definition values:\n- In `";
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
        msg = "^gen-merge: option `users.u0' has definitions `submodule' cannot consume \\(${files}\\)[.] Definition values:\n- In `";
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
        msg = "^gen-merge: option `${o}' has definitions `${ty}' cannot consume \\(${file}\\)[.] Definition values:\n- In `";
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
}
