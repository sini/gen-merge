{
  evalRequest,
  genMerge,
  genTypes,
  ...
}:
let
  H = import ./_fixtures/merge-helpers.nix { inherit evalRequest genMerge; };
  inherit (H)
    cfg
    mkForce
    mkOption
    t
    ;
in
{
  # ── `anything`'s non-structural arm consults the leaf fold ────────────────────
  # The arm ended `prelude.last vals` and now ends `mergeLeaf`. These are the VALUE half of that
  # oracle — the arms that must still produce a value — and they are the live controls for the
  # refusal cells in `ci/tests-error.nix`, which cannot state a value at all. Every one of them
  # passed against the OLD fold too, which is exactly what makes them controls rather than the test:
  # they are what fails if the refusal was bought by making the arm refuse too much.
  #
  # ★ THE STRUCTURAL ARMS ARE HERE BECAUSE THE REWRITE TOUCHED THEM. `loc` and `file` are now
  # threaded through the list and per-key recursion that used to run over bare values, so the arms
  # that were never the defect are the ones with a fresh way to break, and nothing else in the suite
  # exercises them.
  flake.tests.anything.test-control-anything-equal-definitions-merge = {
    expr = cfg {
      modules = [
        { options.o = mkOption { type = t.anything; }; }
        {
          _file = "A";
          o = "x";
        }
        {
          _file = "B";
          o = "x";
        }
      ];
    };
    expected = {
      o = "x";
    };
  };
  # Definitions at DISTINCT priorities still resolve BY PRIORITY: `filterOverrides` drops the loser
  # before the arm sees it, so exactly one winner reaches the fold and no agreement is demanded.
  # This is what fails if the refusal were placed above the priority pass instead of inside the fold.
  flake.tests.anything.test-control-anything-distinct-priorities-resolve-by-priority = {
    expr = cfg {
      modules = [
        { options.o = mkOption { type = t.anything; }; }
        {
          _file = "A";
          o = "x";
        }
        {
          _file = "B";
          o = mkForce "y";
        }
      ];
    };
    expected = {
      o = "y";
    };
  };
  # ★★ A STATED DIVERGENCE FROM THE FOREIGN PROTOCOL, ASSERTED RATHER THAN INHERITED.
  # Nixpkgs' `anything` has NO list arm: `commonType` agrees on `"list"`, the
  # `mergeFunction` table has no entry for it, and it falls to `mergeEqualOption` — so `[ 1 ]` and
  # `[ 2 ]` are a REFUSAL there (measured at the pinned rev) and a CONCATENATION here. gen-merge's
  # divergence is declared in the type's own header ("lists concat") and is deliberate, but a
  # divergence with no cell is one nobody can find; this is the cell. It records WHAT IS and changes
  # nothing — the arm was left exactly as it was.
  #
  # ★ ITS RED IS ANY CHANGE TO THE LIST ARM, in either direction: adopting nixpkgs' refusal, or
  # folding lists some other way. A characterisation cell passes today by construction, so what
  # earns it its lines is that it is what goes red — deliberately — the day someone closes the
  # divergence, rather than the divergence closing unremarked.
  flake.tests.anything.test-list-definitions-concatenate-where-nixpkgs-refuses = {
    expr = cfg {
      modules = [
        { options.o = mkOption { type = t.anything; }; }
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
    # Reverse module order, as everywhere else on the def path.
    expected = {
      o = [
        2
        1
      ];
    };
  };
  # The structural arms: all-list definitions concatenate, all-attrset definitions recurse per key,
  # and a key only one definition supplies passes through as the sole winner. The nested `same` key
  # is defined twice and EQUALLY — the descent's own agree-or-refuse, one level down, answering with
  # a value.
  flake.tests.anything.test-control-anything-structural-arms-fold = {
    expr = cfg {
      modules = [
        {
          options.l = mkOption { type = t.anything; };
          options.a = mkOption { type = t.anything; };
        }
        {
          _file = "A";
          l = [ 1 ];
          a = {
            onlyA = "a";
            deep.same = "s";
          };
        }
        {
          _file = "B";
          l = [ 2 ];
          a = {
            onlyB = "b";
            deep.same = "s";
          };
        }
      ];
    };
    expected = {
      # Reverse module order, as everywhere else on the def path.
      l = [
        2
        1
      ];
      a = {
        onlyA = "a";
        onlyB = "b";
        deep.same = "s";
      };
    };
  };
  # ── `anything` carries a value carrying `__mint` whole ─────────────────────────────────────────
  # The attrset arm used to rebuild every attrset with `listToAttrs`, so a CONSTRUCTION came out as
  # a different value with the same fields. A minted identity (a digest) survives that copy; a
  # decided one does not, because it compares the reified value under `==`, and upstream Nix and
  # Determinate equate a function only by its Value cell, which the rebuild moves. `posT` is SEALED
  # (`__mint` tagged `unmintable`), so `typeEq` decides it by comparing the record. Before the carry
  # arm these cells answered `false` on nix and Determinate (a SILENT wrong answer) and refused on
  # Lix, or — the type-equals-itself cell — overflowed the stack uncatchably on Lix.
  flake.tests.anything.test-anything-carries-a-minted-value-whole =
    let
      posT = t.refined t.int {
        check = v: v > 0;
        message = "positive";
      };
      via =
        ty: v:
        (cfg {
          modules = [
            { options.o = mkOption { type = ty; }; }
            { o = v; }
          ];
        }).o;
    in
    {
      expr = {
        anything = t.typeEq posT (via t.anything posT);
        attrsOf = t.typeEq posT (via (t.attrsOf t.anything) { x = posT; }).x;
        listOf = t.typeEq posT (builtins.head (via (t.listOf t.anything) [ posT ]));
        nested = t.typeEq posT (via t.anything { deep.x = posT; }).deep.x;
      };
      expected = {
        anything = true;
        attrsOf = true;
        listOf = true;
        nested = true;
      };
    };
  # A gen-types NULLARY type through `anything` is the same value it was. Its red state on Lix is an
  # uncatchable stack overflow, which aborts the whole run rather than failing this cell.
  flake.tests.anything.test-anything-a-transported-type-equals-itself = {
    expr =
      (cfg {
        modules = [
          { options.o = mkOption { type = t.anything; }; }
          { o = t.int; }
        ];
      }).o == t.int;
    expected = true;
  };
  # The arm fires only when EVERY definition carries the mark: a minted value merged with a plain
  # attrset is still rebuilt per key, and the plain definition's key is in the result.
  flake.tests.anything.test-anything-mixed-minted-and-plain-is-rebuilt =
    let
      posT = t.refined t.int {
        check = v: v > 0;
        message = "positive";
      };
      r =
        (cfg {
          modules = [
            { options.o = mkOption { type = t.anything; }; }
            { o = posT; }
            { o.extra = 1; }
          ];
        }).o;
    in
    {
      expr = r ? extra && r ? __mint;
      expected = true;
    };
  # Two definitions of ONE minted value fold exactly as `raw` folds them, on every evaluator. The
  # answer itself is evaluator-split — `mergeLeaf` compares definitions with `==`, a sealed type has
  # throwing fields, and nix and Determinate reach a throw where Lix short-circuits (the residue the
  # README states for `mergeLeaf`) — so the cell asserts the AGREEMENT, not the answer. Before the
  # carry arm Lix answered `false` through `anything` against `true` through `raw`.
  flake.tests.anything.test-anything-two-minted-definitions-fold-as-raw =
    let
      posT = t.refined t.int {
        check = v: v > 0;
        message = "positive";
      };
      decide =
        ty:
        let
          r = builtins.tryEval (
            t.typeEq posT
              (cfg {
                modules = [
                  { options.o = mkOption { type = ty; }; }
                  { o = posT; }
                  { o = posT; }
                ];
              }).o
          );
        in
        if r.success then r.value else "refused";
    in
    {
      expr = decide t.anything == decide t.raw;
      expected = true;
    };
  # The controls for the twin refusal in `ci/tests-error.nix` (`anything-carry`): two INDEPENDENT
  # constructions of one minted type ARE one identity, and one value defined twice still folds to a
  # readable value. What refuses there is the fold demanding `==` of two distinct records, not the
  # identity.
  flake.tests.anything.test-control-anything-twin-identity-and-one-value-twice =
    let
      mkE =
        _:
        t.enum "e" [
          "a"
          "b"
        ];
      e = mkE 1;
    in
    {
      expr = {
        twinsAreOneIdentity = t.typeEq e (mkE 2);
        oneValueTwice =
          (cfg {
            modules = [
              { options.o = mkOption { type = t.anything; }; }
              { o = e; }
              { o = e; }
            ];
          }).o.__mint.minted == e.__mint.minted;
      };
      expected = {
        twinsAreOneIdentity = true;
        oneValueTwice = true;
      };
    };
  # ── the engine's own leaf fold: the equal-winner collapse ────────────────────
  # `mergeLeaf` (lib/modules.nix) is the fold every type with NO `.merge` of its own rides, and that
  # is a CLASS rather than one type's arm: `raw` — the only strategy in lib/types.nix that brings no
  # `mergeDefs` — plus the WHOLE gen-types checker vocabulary, which carries no merge notion at all.
  # A completed gen-types export does publish a leaf `merge` so it can mount in a foreign module
  # system, but it is marked `_protoLeafMerge`, so `ownFold` reads null through it and the
  # definitions arrive back at this fold.
  #
  # Until 2026-08-29 NOTHING in this suite exercised the collapse: disabling it turned exactly two
  # cells red and both were `anything`'s, incidental to another landing and deletable with it. These
  # are cells written FOR the surface, so the guard does not ride another arc's fixtures.
  #
  # ★ THEY ASSERT VALUES, AND THAT IS THE WHOLE POINT. The collapse is a SILENT SUCCESS PATH: when
  # it works the definitions merge, when it breaks they still merge — DIFFERENTLY. `str` and `list`
  # carry the discrimination. Two EQUAL definitions collapse to that one value, where the
  # shape-directed law sitting BESIDE `mergeLeaf` (`mergeDefaultOption`, which nothing routes a leaf
  # through) concatenates and would answer `"aa"` and `[ 1 2 1 2 ]`, and a fold that returned its
  # winners would answer the pair. All three COMPLETE, so a success-only cell separates none of them
  # — which is how the rest of this suite passed over the path.
  #
  # The refusal half of the same fold — UNEQUAL winners — can state no value and lives on the other
  # plane, in `ci/tests-error.nix`'s `leaf-fold-tie` group.
  flake.tests.leafFold.test-raw-equal-winners-collapse-to-that-value = {
    expr = cfg {
      modules = [
        { options.o = mkOption { type = t.raw; }; }
        {
          _file = "A";
          o = "x";
        }
        {
          _file = "B";
          o = "x";
        }
      ];
    };
    expected = {
      o = "x";
    };
  };
  # A gen-types NULLARY leaf, and the most common one there is.
  flake.tests.leafFold.test-leaf-str-equal-winners-collapse-rather-than-concatenate = {
    expr = cfg {
      modules = [
        { options.o = mkOption { type = t.str; }; }
        {
          _file = "A";
          o = "a";
        }
        {
          _file = "B";
          o = "a";
        }
      ];
    };
    expected = {
      o = "a";
    };
  };
  # The same leaf class over a LIST value, which is where the discrimination is widest: this is a
  # gen-types `list` CHECKER and not gen-merge's `listOf` strategy, so the fold that reaches it is
  # the engine's own and the answer is the definition, not the concatenation.
  flake.tests.leafFold.test-leaf-list-equal-winners-collapse-rather-than-concatenate = {
    expr = cfg {
      modules = [
        { options.o = mkOption { type = t.list; }; }
        {
          _file = "A";
          o = [
            1
            2
          ];
        }
        {
          _file = "B";
          o = [
            1
            2
          ];
        }
      ];
    };
    expected = {
      o = [
        1
        2
      ];
    };
  };
  # A PARAMETRIC gen-types checker — a different sub-population from the nullary leaves above,
  # because the export completion has to descend THROUGH the application to reach a type at all
  # (lib/default.nix `completedLeaves`), and a constructor whose result reached a consumer bare is
  # the crash that completion exists for. Its result rides the same fold.
  flake.tests.leafFold.test-parametric-leaf-enum-equal-winners-collapse = {
    expr = cfg {
      modules = [
        {
          options.o = mkOption {
            type = t.enum "colour" [
              "red"
              "green"
            ];
          };
        }
        {
          _file = "A";
          o = "red";
        }
        {
          _file = "B";
          o = "red";
        }
      ];
    };
    expected = {
      o = "red";
    };
  };
  # ★ THE UNSEEDED CONTROLS FOR THIS GROUP'S ORACLE. Both resolve to a SINGLE winner, so they take
  # the fast path ABOVE the collapse and stay green in the run where the collapse is disabled —
  # which is what makes that run a reading rather than a uniformly red suite.
  flake.tests.leafFold.test-control-raw-sole-definition-passes-through = {
    expr = cfg {
      modules = [
        { options.o = mkOption { type = t.raw; }; }
        {
          _file = "A";
          o = "x";
        }
      ];
    };
    expected = {
      o = "x";
    };
  };
  flake.tests.leafFold.test-control-leaf-distinct-priorities-resolve-without-agreement = {
    expr = cfg {
      modules = [
        { options.o = mkOption { type = t.str; }; }
        {
          _file = "A";
          o = "a";
        }
        {
          _file = "B";
          o = mkForce "b";
        }
      ];
    };
    expected = {
      o = "b";
    };
  };
}
