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
    ;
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
in
{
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
        expectedError = thrown "^gen-merge: option `x' has definitions no single `either' member accepts \\(`<a name of type int>' rejects <unknown-file>; `int' rejects <unknown-file>\\)[.] Definition values:\n- In `";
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
        expectedError = thrown "^gen-merge: a definition for option `x' is not of type `<a name of type int>'[.] Definition values:\n- In `<unknown-file>':[^`]*$";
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
}
