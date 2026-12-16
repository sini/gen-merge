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
    force
    gm
    t
    ;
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
in
{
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
        msg = "^gen-merge: option `x' has definitions no single `either' member accepts \\(`listOf' rejects str\\.nix; `string' rejects list\\.nix\\)[.] Definition values:\n- In `";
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
        msg = "^gen-merge: option `x' has definitions no single `either' member accepts \\(`int' rejects b\\.nix; `string' rejects a\\.nix; `bool' rejects b\\.nix, a\\.nix\\)[.] Definition values:\n- In `";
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
        msg = "^gen-merge: option `x' has definitions no single `either' member accepts \\(`int' rejects b\\.nix; `string' rejects a\\.nix; `bool' rejects b\\.nix, a\\.nix\\)[.] Definition values:\n- In `";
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
        msg = "^gen-merge: option `x' has definitions no single `either' member accepts \\(`nullOr' takes null beside a value \\(b\\.nix, a\\.nix\\); `bool' rejects b\\.nix, a\\.nix\\)[.] Definition values:\n- In `";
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
        msg = "^gen-merge: option `x' has definitions no single `either' member accepts \\(`either' rejects a\\.nix; `bool' rejects a\\.nix\\)[.] Definition values:\n- In `";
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
        msg = "^gen-merge: option `x' has definitions no single `either' member accepts \\(`listOf' rejects three\\.nix; `string' rejects two\\.nix, one\\.nix\\)[.] Definition values:\n- In `";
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
        msg = "^gen-merge: option `rack\\.slot' has definitions no single `either' member accepts \\(`listOf' rejects str\\.nix; `string' rejects list\\.nix\\)[.] Definition values:\n- In `";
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
      fx = import ../tests/_fixtures/genonly-attrs-gated.nix { inherit gm; };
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
      slot = import ../tests/_fixtures/output-slot-over-raw.nix {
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
}
