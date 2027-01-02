# AN AUTHOR'S MERGE ON A CONTAINER OR A UNION IS THE MERGE THAT RUNS (`lib/interface.nix`, `standing`): `t // { merge; }`
# over `listOf`, `attrsOf`, `lazyAttrsOf`, `either`, `oneOf`, `nullOr`, `uniq`. Each program is read on gen's engine, and
# `runs` and `keeps` on nixpkgs' types on nixpkgs' engine too.
#   runs        the author's operation, at the option and below another container or union, as nixpkgs runs it
#   keeps       what stays the constructor's: where an author's merge is not run, no replaced merge below it runs
#   limits      the cases that the README names ("When a container merge is skipped")
#   rejects     `uniq` and a merge calling its base hand on an author's rejecting head (`ci/tests-error/container-merge.nix`
#               holds the text); a recovery accepts only what the union's own `check` does
#   passed      a union that passes over, by `check`, a member whose authored head takes the definitions keeps the
#               constructor's answer
#   unread      what nobody asks for is not read
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  np = nixpkgsLib;
  g = gm.types;
  n = np.types;
  onGen = {
    T = g;
    inherit (gm) mkOption;
    run = modules: gm.evalModuleTree { } modules;
  };
  onStock = {
    T = n;
    inherit (np) mkOption;
    run = modules: np.evalModules { inherit modules; };
  };
  tried =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  # `times` modules declare the option
  at =
    times: E: type: values:
    (E.run (
      builtins.genList (_: { options.o = E.mkOption { inherit type; }; }) times
      ++ map (o: { config.o = o; }) values
    )).config.o;
  free =
    E: type: value:
    removeAttrs
      (E.run [
        { freeformType = type; }
        { config = value; }
      ]).config
      [ "_module" ];

  # the edits, over nixpkgs' types as over gen's
  tag = b: b // { merge = loc: defs: { t = b.merge loc defs; }; };
  first = b: b // { merge = _: defs: (builtins.head defs).value; };
  constant = b: b // { merge = _: _: "K"; };
  through = b: b // { merge = loc: defs: b.merge loc defs; };
  last = b: b // { merge = loc: defs: b.merge loc [ (np.last defs) ]; };
  throws = b: b // { merge = _: _: throw "AUTHOR"; };
  checked = b: n.addCheck b (_: true);
  verified = b: b // { verify = _: null; };
  ask =
    b: args:
    if b.merge ? v2 then
      b.merge.v2 args
    else
      {
        headError = null;
        valueMeta = { };
        value = b.merge args.loc args.defs;
      };
  v2 =
    f: b:
    b
    // {
      merge = {
        __functor =
          self: loc: defs:
          (self.v2 { inherit loc defs; }).value;
        v2 = f b;
      };
    };
  tag2 = v2 (
    b: args:
    let
      r = ask b args;
    in
    r // { value.t = r.value; }
  );
  rejects = v2 (b: args: ask b args // { headError.message = "NO"; });
  masks = v2 (b: args: ask b args // { headError = null; });
  recovers = v2 (
    b: args:
    let
      r = ask b args;
    in
    if r.headError == null then
      r
    else
      {
        headError = null;
        valueMeta = { };
        value = "REC";
      }
  );
  veto = b: b // { verify = v: if v == "bad" then "VETO" else null; };
  deep = f: k: np.foldl' (t: _: f t) (tag (g.listOf g.int)) (np.range 1 k);

  cells =
    table: answer:
    np.mapAttrs' (name: c: {
      name = "test-${name}";
      value = {
        expr = answer c;
        expected = c.is;
      };
    }) table;
  both = c: E: tried (at (c.times or 1) E (c.type E.T) c.defs);

  runs = {
    runs-list = {
      type = T: tag (T.listOf T.int);
      defs = [ [ 1 ] ];
      is.t = [ 1 ];
    };
    runs-attrs-of-a-list = {
      type = T: T.attrsOf (tag (T.listOf T.int));
      defs = [ { a = [ 1 ]; } ];
      is.a.t = [ 1 ];
    };
    runs-lazy-attrs = {
      type = T: T.listOf (tag (T.lazyAttrsOf T.int));
      defs = [ [ { a = 1; } ] ];
      is = [ { t.a = 1; } ];
    };
    runs-either = {
      type = T: T.attrsOf (tag (T.either T.int T.str));
      defs = [ { a = 1; } ];
      is.a.t = 1;
    };
    runs-the-member-taken = {
      type =
        T:
        T.oneOf [
          T.bool
          (tag (T.listOf T.int))
          (tag (T.attrsOf T.int))
        ];
      defs = [ { a = 1; } ];
      is.t.a = 1;
    };
    runs-null-or = {
      type = T: T.nullOr (tag (T.nullOr T.int));
      defs = [ 1 ];
      is.t = 1;
    };
    runs-uniq = {
      type = T: T.listOf (tag (T.uniq T.int));
      defs = [ [ 1 ] ];
      is = [ { t = 1; } ];
    };
    runs-below-uniq = {
      type = T: T.uniq (T.nullOr (tag2 (T.either T.int T.str)));
      defs = [ 1 ];
      is.t = 1;
    };
    runs-a-v2-merge = {
      type = T: T.attrsOf (tag2 (T.either T.int T.str));
      defs = [ { a = "s"; } ];
      is.a.t = "s";
    };
    runs-below-a-nixpkgs-container = {
      type =
        T:
        n.attrsOf (
          n.either (tag (T.listOf T.int)) (T.submodule { options.x = gm.mkOption { type = T.int; }; })
        );
      defs = [ { a = [ 1 ]; } ];
      is.a.t = [ 1 ];
    };
    runs-over-several-definitions = {
      type = T: last (T.listOf T.int);
      defs = [
        [ 1 ]
        [ 2 ]
      ];
      is = [ 1 ];
    };
    runs-one-merge-inside-another = {
      type = T: tag (T.attrsOf (tag (T.listOf T.int)));
      defs = [ { a = [ 1 ]; } ];
      is.t.a.t = [ 1 ];
    };
  };

  keeps = {
    # a type that two modules declare is rebuilt, its members too
    keeps-declared-again = {
      times = 2;
      type = T: checked (T.attrsOf (tag (T.listOf T.int)));
      defs = [ { a = [ 1 ]; } ];
      is.a = [ 1 ];
    };
    keeps-declared-again-in-silence = {
      times = 2;
      type = T: checked (T.attrsOf (first (T.listOf T.int)));
      defs = [ { a = [ "s" ]; } ];
      is = "refused";
    };
    keeps-below-a-merge-that-is-not-run = {
      type = T: first (T.either (tag (T.listOf T.int)) (T.submodule { }));
      defs = [ [ 1 ] ];
      is = [ 1 ];
    };
    keeps-below-a-checked-container = {
      type = T: throws (checked (T.attrsOf (first (T.listOf T.int))));
      defs = [ { a = [ "s" ]; } ];
      is = "refused";
    };
    # `uniq` over a union, below a merge that reads nothing and a check of its own
    keeps-below-uniq = {
      type = T: checked (first (T.either T.bool (T.uniq (T.either (tag2 (T.listOf T.int)) T.int))));
      defs = [ [ 1 ] ];
      is = [ 1 ];
    };
    keeps-a-merge-put-back = {
      type =
        T:
        let
          b = T.listOf T.int;
        in
        constant b // { inherit (b) merge; };
      defs = [ [ 1 ] ];
      is = [ 1 ];
    };
    keeps-through-the-base = {
      type = T: through (T.attrsOf (T.either T.int (T.listOf T.int)));
      defs = [
        {
          a = 1;
          b = [ 2 ];
        }
      ];
      is = {
        a = 1;
        b = [ 2 ];
      };
    };
  };

  # the constructor's answer, where nixpkgs runs the author's merge
  limits = {
    limits-a-member-that-verifies = {
      type = T: tag (T.attrsOf (veto T.str));
      defs = [ { a = "p"; } ];
      is.a = "p";
    };
    limits-a-verify-in-a-nixpkgs-submodule = {
      type = T: first (T.either T.bool (n.submodule { options.a = np.mkOption { type = veto T.str; }; }));
      defs = [ { a = "bad"; } ];
      is = "refused";
    };
    limits-a-verify-in-an-attr-tag = {
      type = T: first (T.listOf (n.attrTag { a = np.mkOption { type = veto T.str; }; }));
      defs = [ [ { a = "bad"; } ] ];
      is = "refused";
    };
    limits-a-nested-tree-below-a-union = {
      type = T: tag (T.either T.int (T.submodule { options.a = gm.mkOption { type = T.int; }; }));
      defs = [ 1 ];
      is = 1;
    };
    limits-a-type-that-closes-on-itself = {
      type =
        T:
        let
          t = tag (T.nullOr (T.attrsOf t));
        in
        t;
      defs = [ { a = null; } ];
      is.a = null;
    };
    limits-a-rewritten-check = {
      type = T: checked (T.either (tag (T.listOf T.int)) T.int);
      defs = [ [ 1 ] ];
      is = [ 1 ];
    };
    limits-a-v2-merge-on-uniq = {
      type = T: tag2 (T.uniq T.int);
      defs = [ 1 ];
      is = 1;
    };
  };

  # An authored head that rejects is what a fold consuming it serves: a refusal
  rejected = {
    rejects-below-uniq = {
      type = T: T.uniq (rejects (T.listOf T.int));
      defs = [ [ 1 ] ];
      is = "refused";
    };
    rejects-below-uniq-and-null-or = {
      type = T: T.uniq (T.nullOr (rejects (T.listOf T.int)));
      defs = [ [ 1 ] ];
      is = "refused";
    };
    rejects-below-uniq-on-nixpkgs-type = {
      type = T: T.uniq (rejects (n.listOf n.int));
      defs = [ [ 1 ] ];
      is = "refused";
    };
    rejects-below-unique = {
      type = T: T.unique { message = "m"; } (rejects (T.listOf T.int));
      defs = [ [ 1 ] ];
      is = "refused";
    };
    rejects-below-a-merge-that-calls-its-base = {
      type = T: through (T.either T.str (rejects (T.listOf T.int)));
      defs = [ [ 1 ] ];
      is = "refused";
    };
    # the controls: no authored rejection, another alternative, a branch not taken, a stated recovery
    rejects-no-ordinary-uniq = {
      type = T: T.uniq (T.listOf T.int);
      defs = [ [ 1 ] ];
      is = [ 1 ];
    };
    rejects-no-stock-uniq = {
      type = _: n.uniq (rejects (n.listOf n.int));
      defs = [ [ 1 ] ];
      is = [ 1 ];
    };
    rejects-no-other-alternative = {
      type = T: T.uniq (T.either (rejects (T.listOf T.int)) (T.listOf T.int));
      defs = [ [ 1 ] ];
      is = [ 1 ];
    };
    rejects-no-null = {
      type = T: T.uniq (T.nullOr (rejects (T.listOf T.int)));
      defs = [ null ];
      is = null;
    };
    rejects-no-branch-left-aside = {
      type = T: T.uniq (T.either (T.listOf T.int) (rejects (T.attrsOf T.int)));
      defs = [ [ 1 ] ];
      is = [ 1 ];
    };
    rejects-no-recovery = {
      type = T: T.uniq (recovers (T.nullOr (rejects (T.listOf T.int))));
      defs = [ [ 1 ] ];
      is = "REC";
    };
    # `uniq` has its element's `check`: a recovery accepts nothing that the union's own refuses, at any depth
    recovers-no-bad-value = {
      type = T: T.uniq (recovers (T.either T.int T.str));
      defs = [ [ ] ];
      is = "refused";
    };
    recovers-no-bad-value-below-null-or = {
      type = T: T.uniq (T.nullOr (recovers (T.either T.int T.str)));
      defs = [ [ ] ];
      is = "refused";
    };
    recovers-no-bad-value-below-two = {
      type = T: T.attrsOf (T.uniq (T.nullOr (T.nullOr (recovers (T.either T.int T.str)))));
      defs = [ { a = [ ]; } ];
      is = "refused";
    };
    recovers-at-its-option = {
      type = T: recovers (T.either T.int T.str);
      defs = [ [ ] ];
      is = "REC";
    };
  };

  passed = {
    passed-over-a-mask = {
      type = T: T.either (masks (T.either T.str T.str)) (tag (T.either T.int T.bool));
      defs = [ true ];
      is = true;
    };
    passed-over-in-a-coerced-type = {
      type =
        T:
        T.oneOf [
          (n.coercedTo n.path (x: x) (masks (T.either T.str T.str)))
          (tag (T.either T.int T.bool))
          T.bool
        ];
      defs = [ true ];
      is = true;
    };
    passed-over-across-layers = {
      type =
        T:
        T.oneOf [
          (T.either (T.either T.str T.bool) (masks (T.either T.str T.bool)))
          (T.either T.int (tag (T.attrsOf T.str)))
          T.raw
        ];
      defs = [ { } ];
      is = { };
    };
    passed-over-on-nixpkgs-leaf = {
      type = T: T.either (masks (v2 ask n.str)) (tag (T.either T.int T.bool));
      defs = [ true ];
      is = true;
    };
    # a union that nixpkgs built, which gen folds as its own because a member nests
    passed-over-in-a-nixpkgs-union = {
      type =
        T:
        n.oneOf [
          (T.submodule { options.x = gm.mkOption { type = T.int; }; })
          (masks (T.either T.str T.str))
          (tag (T.either T.int T.bool))
        ];
      defs = [ true ];
      is = true;
    };
    passed-over-below-a-nixpkgs-either = {
      type =
        T:
        n.either (masks (T.either (T.submodule { options.x = gm.mkOption { type = T.int; }; }) T.str)) (
          tag (T.either T.int T.bool)
        );
      defs = [ true ];
      is = true;
    };
    passed-over-a-recovery = {
      type =
        T:
        T.oneOf [
          (recovers (T.nullOr T.bool))
          (constant (T.listOf T.raw))
          (T.listOf T.str)
        ];
      defs = [
        [ "q" ]
        [ { c = "q"; } ]
      ];
      is = [
        { c = "q"; }
        "q"
      ];
    };
    passed-over-below-the-first-author = {
      type = T: last (T.either (recovers (T.listOf T.int)) (T.nullOr (tag2 (T.attrsOf T.int))));
      defs = [
        [ ]
        { a = 1; }
      ];
      is = "refused";
    };
    passed-over-one-that-throws = {
      type =
        T:
        T.oneOf [
          (T.nullOr (recovers (throws (T.lazyAttrsOf T.int))))
          T.str
          (constant (T.either T.str T.int))
        ];
      defs = [
        1
        "s"
      ];
      is = "refused";
    };
    # no member takes the definitions, and the recovery above is not handed that refusal
    passed-over-with-none-taken = {
      type =
        T:
        recovers (
          T.either (tag2 (T.nullOr (T.either T.str T.int))) (v2 (_: _: throw "HEAD") (T.listOf T.int))
        );
      defs = [ { a = 1; } ];
      is = "refused";
    };
    passed-over-below-a-constant-that-takes-it = {
      type = T: constant (T.either (masks (T.attrsOf T.str)) (last (T.nullOr T.int)));
      defs = [ null ];
      is = "K";
    };
    # the controls: the member stands before the one passed over, or the head refuses as the check does
    passed-over-after-the-one-taken = {
      type = T: T.either (tag (T.either T.int T.bool)) (masks (T.either T.str T.str));
      defs = [ true ];
      is.t = true;
    };
    passed-over-a-head-that-refuses = {
      type = T: T.either (tag2 (T.either T.str T.str)) (tag (T.either T.int T.bool));
      defs = [ true ];
      is.t = true;
    };
    passed-over-with-none-taken-and-heads-that-refuse = {
      type = T: recovers (T.either (tag2 (T.either T.str T.str)) (tag2 (T.either T.int T.int)));
      defs = [ true ];
      is = "REC";
    };
  };

  slot = why: b: b // { merge = throw why; };
in
{
  flake.tests.container-merge =
    cells runs (c: both c onGen)
    // cells keeps (c: both c onGen)
    // cells limits (c: both c onGen)
    // cells rejected (c: both c onGen)
    // cells passed (c: both c onGen)
    // {
      # nixpkgs' types on nixpkgs' engine give the same answers
      test-nixpkgs-runs-and-keeps-the-same = {
        expr = builtins.mapAttrs (_: c: both c onStock) (runs // keeps);
        expected = builtins.mapAttrs (_: c: c.is) (runs // keeps);
      };
      # and gen's types on nixpkgs' engine
      test-gen-types-on-nixpkgs-engine-run = {
        expr = builtins.mapAttrs (_: c: both c (onStock // { T = g; })) runs;
        expected = builtins.mapAttrs (_: c: c.is) runs;
      };

      # a freeform type's own merge is not run; its elements' are
      test-limits-a-freeform-types-own-merge = {
        expr = [
          (free onGen (tag (g.attrsOf g.int)) { a = 1; })
          (free onGen (first (g.attrsOf (tag (g.listOf g.int)))) { a = [ 1 ]; })
          (free onGen (g.attrsOf (tag (g.listOf g.int))) { a = [ 1 ]; })
        ];
        expected = [
          { a = 1; }
          { a = [ 1 ]; }
          { a.t = [ 1 ]; }
        ];
      };

      # The walk that looks for a merge below one that is not run reads 32 levels at once, then level by level, then 256
      # records: no depth gives a wrong answer
      test-a-merge-below-the-walks-limits = {
        expr =
          map
            (
              k:
              let
                value = np.foldl' (v: _: [ v ]) [ 1 ] (np.range 1 k);
                read = type: at 1 onGen type [ value ];
              in
              [
                (read (first (g.either (deep g.listOf k) (g.submodule { }))) == value)
                (read (deep g.listOf k) == np.foldl' (v: _: [ v ]) { t = [ 1 ]; } (np.range 1 k))
              ]
            )
            [
              31
              33
              257
            ];
        expected = np.genList (_: [
          true
          true
        ]) 3;
      };
      # containers alternating with unions, which pass the limit at half the containers
      test-a-merge-below-alternating-levels = {
        expr =
          let
            value = np.foldl' (v: _: [ v ]) [ 1 ] (np.range 1 40);
            type = deep (t: g.listOf (g.either g.bool t)) 40;
          in
          [
            (at 1 onGen (first (g.either type (g.submodule { }))) [ value ] == value)
            (at 1 onGen (first (checked type)) [ value ] == value)
          ];
        expected = [
          true
          true
        ];
      };

      # a slot that nobody runs is not served as a failure
      test-unread-slot-that-throws = {
        expr = [
          (at 2 onGen (verified (g.attrsOf (slot "SLOT" (g.listOf g.int)))) [ { a = [ 1 ]; } ])
          (at 1 onGen (g.either g.str (slot "SLOT" (g.listOf g.int))) [ "s" ])
          (at 1 onGen (checked (g.either (slot "SLOT" (g.listOf g.int)) g.str)) [ "s" ])
        ];
        expected = [
          { a = [ 1 ]; }
          "s"
          "s"
        ];
      };
      test-unread-option-branch-and-names = {
        expr =
          let
            type = g.uniq (rejects (g.listOf g.int));
            tree = gm.evalModuleTree { } [
              {
                options.o = gm.mkOption { inherit type; };
                options.p = gm.mkOption { type = g.int; };
              }
              {
                o = [ 1 ];
                p = 3;
              }
            ];
          in
          [
            tree.config.p
            tree.options.o.isDefined
            tree.options.o.type.name
            (builtins.attrNames (at 1 onGen (g.attrsOf type) [ { a = [ 1 ]; } ]))
          ];
        expected = [
          3
          true
          "unique"
          [ "a" ]
        ];
      };
      # a member refused by its author does not reach a sibling
      test-unread-sibling = {
        expr = (at 1 onGen (g.attrsOf (throws (g.listOf g.int))) [ { a = [ 1 ]; } ]) ? a;
        expected = true;
      };

      # One call for a merge; the producer's value is the one served
      test-uniq-serves-the-producers-own-value = {
        expr = at 1 onGen (g.uniq (constant (g.listOf g.int))) [ [ 1 ] ];
        expected = "K";
      };

      # An authored head that itself fails is met where the head is consumed, and is caught as it is thrown
      test-a-head-that-throws-below-uniq = {
        expr = map (type: tried (at 1 onGen type [ [ 1 ] ])) [
          (g.uniq (v2 (b: a: ask b a // { headError = throw "HEAD"; }) (g.listOf g.int)))
          (g.unique { message = "m"; } (v2 (b: a: ask b a // { headError = throw "HEAD"; }) (g.listOf g.int)))
        ];
        expected = [
          "refused"
          "refused"
        ];
      };
    };
}
