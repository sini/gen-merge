{
  evalRequest,
  genMerge,
  genMergeCore,
  genTypes,
  nixpkgsLib,
  ...
}:
let
  H = import ./_fixtures/merge-helpers.nix { inherit evalRequest genMerge; };
  inherit (H)
    attrsOf
    cfg
    listOf
    mkDefault
    mkOption
    mkOptionType
    t
    ;
  inherit (genMerge) evalModuleTree;
  # ── freeform-selection fixtures ───────────────────────────────────────────────
  # Shared by the cells near `test-freeformType-priority`. Each carries its own `_file` because the
  # refusal arm names every contributing file, and the value arm's cells read better against the
  # same vocabulary the refusal cells in ci/tests-error.nix use.
  ffSubA = {
    _file = "A";
    freeformType = t.attrsOf (
      t.submodule {
        options.a = mkOption {
          type = t.str;
          default = "a";
        };
      }
    );
  };
  ffSubB = {
    _file = "B";
    freeformType = t.attrsOf (
      t.submodule {
        options.b = mkOption {
          type = t.str;
          default = "b";
        };
      }
    );
  };
  ffSubC = {
    _file = "C";
    freeformType = t.attrsOf (
      t.submodule {
        options.c = mkOption {
          type = t.str;
          default = "c";
        };
      }
    );
  };
  ffStrA = {
    _file = "A";
    freeformType = t.attrsOf t.str;
  };
  ffUseK = {
    _file = "Z";
    config.k = { };
  };
  ffUseX = {
    _file = "Z";
    config.x = "s";
  };
in
{
  # nixpkgs-parity introspection — structural types expose `nestedTypes.elemType` so a consumer's
  # type-tree walker (gen-schema's mkCoerceChain reads `t.nestedTypes.elemType`) recurses unchanged.
  flake.tests.introspection = {
    test-listOf-nestedTypes = {
      expr = (listOf t.str).nestedTypes.elemType.name;
      expected = "string";
    };
    test-attrsOf-nestedTypes = {
      expr = (attrsOf t.str).nestedTypes.elemType.name;
      expected = "string";
    };
    # the recursive walk gen-schema does: listOf (attrsOf str) → down two levels
    test-nested-walk = {
      expr = (listOf (attrsOf t.str)).nestedTypes.elemType.nestedTypes.elemType.name;
      expected = "string";
    };
  };
  # freeformType is priority-resolved (nixpkgs treats it as an option). A `_module.freeformType =
  # mkDefault throwType` (the strict/closed-world default, gen-schema strict.nix) must YIELD to a
  # kind's own bare top-level freeformType.
  flake.tests.freeform.test-freeformType-priority = {
    expr = cfg {
      modules = [
        {
          _module.freeformType = mkDefault (mkOptionType {
            name = "strict";
            merge = loc: _defs: throw "STRICT: unexpected key at ${genMerge.showOption loc}";
          });
        }
        { freeformType = genMerge.types.lazyAttrsOf t.str; }
        { anything = "goes"; }
      ];
    };
    expected = {
      anything = "goes";
    };
  };
  # ── freeform selection consults the type algebra (spec §2) ────────────────────
  # Two equal-priority `freeformType` contributions used to be resolved by `prelude.last`: one
  # declaration was destroyed, in every order, with `undeclared` still reading `[ ]`. They now fold
  # through `mergeTypes` — the same relation `redeclareDecl` runs one plane over.
  #
  # THE CELLS ASSERT THE WHOLE VALUE, NOT THAT THE EVAL SUCCEEDED. The old site succeeded and was
  # wrong, so a success-only cell passes the defect. Both orders are asserted because the old site
  # gave two DIFFERENT wrong answers (`{ k.b }` for `[A B]`, `{ k.a }` for `[B A]`), so a one-order
  # cell would only ever catch half of it.
  flake.tests.freeform.test-freeform-mergeable-pair-merges-in-both-orders = {
    expr = {
      ab = cfg {
        modules = [
          ffSubA
          ffSubB
          ffUseK
        ];
      };
      ba = cfg {
        modules = [
          ffSubB
          ffSubA
          ffUseK
        ];
      };
      # The loss report is now TRUTHFUL rather than merely quiet. It read `[ ]` while option `a` was
      # being destroyed, so on its own this literal discriminates nothing — it is asserted HERE,
      # beside the value it is a claim about, and not as a cell of its own.
      undeclared =
        (evalModuleTree { } [
          ffSubA
          ffSubB
          ffUseK
        ]).undeclared;
    };
    expected = {
      ab = {
        k = {
          a = "a";
          b = "b";
        };
      };
      ba = {
        k = {
          a = "a";
          b = "b";
        };
      };
      undeclared = [ ];
    };
  };
  # A fold, not a pair: three contributions all survive. The old site kept only the last.
  flake.tests.freeform.test-freeform-mergeable-triple-folds = {
    expr = cfg {
      modules = [
        ffSubA
        ffSubB
        ffSubC
        ffUseK
      ];
    };
    expected = {
      k = {
        a = "a";
        b = "b";
        c = "c";
      };
    };
  };
  # ── controls for the above, live in the same run ──────────────────────────────────────────────
  # A SINGLE contribution attempts no merge and keeps its current identity — what catches a fold
  # that mishandles the singleton.
  flake.tests.freeform.test-control-freeform-single-contribution = {
    expr = cfg {
      modules = [
        ffStrA
        ffUseX
      ];
    };
    expected = {
      x = "s";
    };
  };
  # Two contributions at DISTINCT priorities still resolve BY PRIORITY. `filterOverrides` drops the
  # `mkDefault` before the fold sees it, so this is what fails if the fold is given `candidates`
  # instead of `winners` — a slip that would turn every priority-shadowed freeform type into a merge
  # partner and make `strict.nix`'s throw-on-unknown default refuse against a kind's own freeform.
  # It restates `test-freeformType-priority` above on this vocabulary; both must stay green.
  flake.tests.freeform.test-control-freeform-distinct-priorities-resolve-by-priority = {
    expr = cfg {
      modules = [
        ffStrA
        {
          _file = "B";
          config._module.freeformType = mkDefault (t.attrsOf t.int);
        }
        ffUseX
      ];
    };
    expected = {
      x = "s";
    };
  };
  # The `_module` feeder is collected PER MODULE, so the weaker contribution arriving LAST no longer
  # collapses over the stronger one before the priority pass runs. Under the old `recursiveUpdate`
  # feeder this fixture threw: `mkDefault (attrsOf int)` won the collapse and then rejected `"s"`.
  flake.tests.freeform.test-module-freeform-collected-per-module-not-collapsed = {
    expr = cfg {
      modules = [
        {
          _file = "A";
          config._module.freeformType = t.attrsOf t.str;
        }
        {
          _file = "B";
          config._module.freeformType = mkDefault (t.attrsOf t.int);
        }
        ffUseX
      ];
    };
    expected = {
      x = "s";
    };
  };
  # Every arm of the per-entry freeform collection and the per-key leaf test at once: a module whose
  # `_module` carries a freeformType, one whose `_module` carries none, and one with no `_module`; a
  # declared leaf, a declared group, and a freeform key. Without the freeform module the key is refused.
  flake.tests.freeform.test-freeform-entries-and-leaf-test-arms =
    let
      decls = {
        _file = "D";
        options.o = mkOption {
          type = t.str;
          default = "o";
        };
        options.g.h = mkOption {
          type = t.int;
          default = 1;
        };
      };
      noFreeform = {
        _file = "N";
        _module.args.unused = 0;
      };
      ff = {
        _file = "F";
        _module.freeformType = t.attrsOf t.str;
      };
      modules = [
        decls
        noFreeform
        ffUseX
      ];
    in
    {
      expr = {
        withFreeform = cfg { modules = modules ++ [ ff ]; };
        withoutFreeform = (builtins.tryEval (builtins.deepSeq (cfg { inherit modules; }) null)).success;
      };
      expected = {
        withFreeform = {
          o = "o";
          g.h = 1;
          x = "s";
        };
        withoutFreeform = false;
      };
    };
  # `declaredPairs` spells the leaf test without `isAttrs`, on the evaluator's rule that selecting from a
  # non-attrset with `or` yields the default. This pins that rule on every evaluator the suite runs under:
  # each non-attrset reads as no leaf, the option tag as a leaf, and a throwing value still throws.
  flake.tests.leaf-test.test-leaf-test-on-non-attrsets =
    let
      leaf = v: v._type or null == "option";
    in
    {
      expr = {
        nonAttrsets = map leaf [
          1
          1.5
          "option"
          null
          true
          [ { _type = "option"; } ]
          (x: x)
          builtins.add
          ./.
        ];
        tagged = map leaf [
          { _type = "option"; }
          { _type = "if"; }
          { _type = null; }
          { }
        ];
        throws = (builtins.tryEval (leaf (throw "leaf"))).success;
      };
      expected = {
        nonAttrsets = [
          false
          false
          false
          false
          false
          false
          false
          false
          false
        ];
        tagged = [
          true
          false
          false
          false
        ];
        throws = false;
      };
    };
  # The two leaf predicates' law (`lib/modules.nix`, above `isOptLeaf`): the spelling each hot site uses in place answers
  # what the definition answers, read differentially at each predicate's boundary, a throw read as "throws" on both
  # sides. `isOptLeaf` is read beside nixpkgs' own leaf test (`lib.isOption`), the twin its walks mirror; a value
  # tagged `option` through `or ""` rather than `or null` answers alike, so the twin pins the domain, not the spelling.
  flake.tests.leaf-test.test-leaf-predicates-in-place-answer-as-defined =
    let
      read =
        f: v:
        let
          r = builtins.tryEval (f v);
        in
        if r.success then r.value else "throws";
      leafBoundary = [
        1
        "option"
        null
        [ { _type = "option"; } ]
        (x: x)
        ./.
        { _type = "option"; }
        { _type = "Option"; }
        { _type = "option "; }
        { _type = "if"; }
        { _type = null; }
        { }
        { type = "option"; }
        (genMerge.mkOption { })
        (nixpkgsLib.mkOption { })
        { _type = throw "the tag"; }
        (throw "the value")
      ];
      pathBoundary = [
        "/"
        "/a"
        "//"
        ""
        "a"
        "a/"
        "./a"
        " /a"
        ./.
        (toString ./.)
        null
        1
        { outPath = "/a"; }
        [ "/a" ]
        (throw "the value")
      ];
      inPlaceLeaf = v: ((v._type or null) == "option");
      inPlacePath = m: (builtins.isString m && builtins.substring 0 1 m == "/");
    in
    {
      expr = {
        leaf = map (read genMergeCore.isOptLeaf) leafBoundary;
        leafInPlace = map (read inPlaceLeaf) leafBoundary;
        leafNixpkgs = map (read nixpkgsLib.isOption) leafBoundary;
        path = map (read genMergeCore.isPathString) pathBoundary;
        pathInPlace = map (read inPlacePath) pathBoundary;
      };
      expected =
        let
          leaf = [
            false
            false
            false
            false
            false
            false
            true
            false
            false
            false
            false
            false
            false
            true
            true
            "throws"
            "throws"
          ];
          path = [
            true
            true
            true
            false
            false
            false
            false
            false
            false
            true
            false
            false
            false
            false
            "throws"
          ];
        in
        {
          inherit leaf path;
          leafInPlace = leaf;
          leafNixpkgs = leaf;
          pathInPlace = path;
        };
    };
  flake.tests.freeform.test-mergeOneOption = {
    expr = genMerge.mergeOneOption [ "x" ] [ { value = "solo"; } ];
    expected = "solo";
  };
}
