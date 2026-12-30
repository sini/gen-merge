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
  inherit (H) force gm t;
in
{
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
          msg = "^gen-merge: a definition for option `p' is not of type `string'[.] Definition values:\n- In `bad[.]nix': 1$";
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
    # control's but for the value; the last two cells pin gen-merge's own wording, which is not nixpkgs'. Without the
    # check these bases' raw merges abort uncatchably (`{ } // 5`, `concatStrings`).
    // (
      let
        np = nixpkgsLib.types;
        copy = T: T // { verify = _: null; };
        refusedAt = loc: T: {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `${loc}' is not of type `${nixpkgsLib.escapeRegex T.description}', in `bad[.]nix'$";
        };
        printedAt = loc: T: value: {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `${loc}' is not of type `${nixpkgsLib.escapeRegex T.description}'[.] Definition values:\n- In `bad[.]nix': ${value}$";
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
                # the engine folds these three by their own check and prints the value; a module set is mounted
                expectedError =
                  if bn == "submodule" then refusedAt "p" bases.${bn} else printedAt "p" bases.${bn} "5";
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
      fsdr = import ../tests/_fixtures/foreign-split-def-record.nix { inherit genMerge nixpkgsLib; };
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
          msg = "^gen-merge: graph: option `xs': the nested trees at and below `xs[.]p' are folded by the foreign merge of `attrsOf'";
        };
      };
      test-declat-refused-awuser-stock-ba = {
        expr = builtins.deepSeq (fsdr.addresses "awuser" "stock" "at" "ba") null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: graph: option `xs': the nested trees at and below `xs[.]p' are folded by the foreign merge of `attrsOf'";
        };
      };
      test-declat-refused-ncogatt-stock-ab = {
        expr = builtins.deepSeq (fsdr.addresses "ncogatt" "stock" "at" "ab") null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: graph: option `xs': the nested trees at and below `xs[.]p' are folded by the foreign merge of `coercedTo'";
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
          msg = "^gen-merge: a definition for option `x' is not of type `${ty}'";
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
}
