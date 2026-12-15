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
    force
    gm
    realize
    t
    ;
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
in
{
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
      priority = import ../../lib/priority.nix { inherit prelude; };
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
}
