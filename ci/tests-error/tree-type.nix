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
    t
    withControl
    ;
in
{
  # ── THE TREE-AS-A-TYPE MOUNTS ─────────────────────────
  # `(evalModuleTree …).type` is an option type built at the crossing site under nixpkgs' name for
  # a module-set type, `submodule`, so a real `lib.evalModules` mounts it, bare and inside every
  # member-taking combinator. The cells below pin the 264-cell family one cell per mount: a SERVED
  # cell against nixpkgs' fold of the same construction over nixpkgs' own `(evalModules …).type`,
  # and a REFUSED one, which nixpkgs refuses too, by its message. Every refused cell is a string
  # definition: inside a container it reaches the tree's own fold, whose domain guard refuses it
  # before the nested evaluation, naming the position; under `nullOr` alone nixpkgs'
  # check refuses it first. `ci/tests/nixpkgs-protocol.nix` pins the same family's parity in gen's
  # own evaluation.
  flake.testsError.tree-type =
    let
      family = import ../tests/_fixtures/tree-union-family.nix {
        inherit evalRequest;
        genMerge = gm;
        inherit nixpkgsLib;
      };
      T = family.T;
      table = builtins.fromJSON (builtins.readFile ../tests/_fixtures/tree-union-mount-table.json);
      riderRefusal =
        loc: file: "^gen-merge: option `${loc}' has definitions `submodule' cannot consume \\(${file}\\)$";
      calledFoldRefusal = "^gen-merge: `submodule' at option `s': its called `mergeDefs' does not evaluate the nested tree: a nested tree is a child of the one evaluation that holds it [(]`evalModuleTree'[)], read through its fold's threaded sibling, and no second evaluation is made for it$";
      # A caller composite over `el`, its `recarry` rebuilding through `rec_`: `good` rebuilds
      # itself, `bad` rebuilds a `listOf`.
      mkWrap =
        rec_: el:
        t.defineType {
          name = "wrap";
          carries.element = el;
          recarry = c: rec_ c.element;
          admits = _: true;
          mergeDefs = loc: defs: gm.mergeDefs loc el defs;
          substructure = {
            declares = _: { };
            modules = null;
            rebuild = _: null;
          };
        };
      good = el: mkWrap good el;
      bad = mkWrap (el: t.listOf el);
      subOf =
        type:
        t.submodule {
          options.s = gm.mkOption { inherit type; };
        };
      # A refused cell's position: one segment per container the construction nests the tree in.
      # A construction of `nullOr` alone never reaches the tree's fold: nixpkgs' own
      # check refuses the string first. A `listOf` names its element by nixpkgs `listOf`'s
      # segment.
      mountCell =
        c:
        let
          parts = builtins.filter builtins.isString (builtins.split "\\." c.construction);
          segment =
            f:
            if f == "listOf" then
              [ ''"\[definition 1-entry 1\]"'' ]
            else if f == "attrsOf" || f == "lazyAttrsOf" then
              [ "k" ]
            else
              [ ];
          # `postFold` adds no step and no check of its own, so it is transparent here as `nullOr` is
          nullableOnly = builtins.all (
            f:
            builtins.elem f [
              "nullOr"
              "postFold"
              "uniq"
              "unique"
            ]
          ) parts;
          v1 = builtins.elem (builtins.head parts) [
            "uniq"
            "unique"
          ];
          recorded = table.${c.construction}.${c.definition};
        in
        {
          name = "test-mount-${builtins.replaceStrings [ "." ] [ "-" ] c.construction}-${c.definition}";
          value = {
            expr = family.foreign c.gen c.value;
          }
          // (
            if recorded == "SERVED" then
              { expected = family.foreign c.reference c.value; }
            else
              {
                expectedError = {
                  type = "ThrownError";
                  msg =
                    if nullableOnly then
                      "^A definition for option `s' is not of type `${nixpkgsLib.escapeRegex c.reference.description}'\\. ${
                        if v1 then "" else "TypeError: "
                      }Definition values:"
                    else
                      riderRefusal (builtins.concatStringsSep "\\." (
                        [ "s" ] ++ builtins.concatMap segment parts
                      )) "<unknown-file>";
                };
              }
          );
        };
    in
    builtins.listToAttrs (map mountCell family.cells)
    // {
      # THE BOUNDARY CELL: a real nixpkgs `lib.evalModules` mounts a bare tree-type and reads its
      # value, a declared default included.
      test-a-bare-tree-mounts-in-nixpkgs = {
        expr =
          let
            tree = gm.evalModuleTree { } [
              {
                options.a = gm.mkOption {
                  type = t.str;
                  default = "x";
                };
              }
            ];
          in
          (nixpkgsLib.evalModules {
            modules = [
              {
                options.x = nixpkgsLib.mkOption { type = tree.type; };
                config.x = { };
              }
            ];
          }).config.x;
        expected = {
          a = "x";
        };
      };
      # The docs read answers: the tree's declarations under the prefix a foreign engine hands it,
      # each stamped with its `loc`.
      test-protocol-read-answers-the-field = {
        expr = builtins.mapAttrs (_: o: o.loc) (
          builtins.removeAttrs (
            (gm.evalModuleTree { } [ { options.a = gm.mkOption { type = t.str; }; } ]).type.getSubOptions
              [
                "x"
              ]
          ) [ "_module" ]
        );
        expected = {
          a = [
            "x"
            "a"
          ];
        };
      };
      # The published option record answers nixpkgs' evaluated keys (`lib/modules.nix`
      # `serveOptions`; `ci/tests/option-record-keys.nix`); `valueMeta` at a gen type it refuses BY
      # NAME, never as an absent attribute its reader could not catch. The other positions are the
      # `option-record-keys` group.
      test-valueMeta-is-refused-by-name = {
        expr =
          ((gm.evalModuleTree { } [ { options.a = gm.mkOption { type = t.str; }; } ]).type.getSubOptions [
            "x"
          ]).a.valueMeta;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `x.a' does not answer `valueMeta': its type `[^']*' is gen-merge's own, which states no v2-merge metadata$";
        };
      };
      test-every-evaluated-option-key-is-present = {
        expr =
          let
            o =
              ((gm.evalModuleTree { } [ { options.a = gm.mkOption { type = t.str; }; } ]).type.getSubOptions [
                "x"
              ]).a;
          in
          builtins.filter (k: !(o ? ${k})) [
            "value"
            "isDefined"
            "definitions"
            "definitionsWithLocations"
            "files"
            "highestPrio"
            "declarationPositions"
            "options"
            "valueMeta"
            "loc"
            "declarations"
            "__toString"
          ];
        expected = [ ];
      };
      # LIVE CONTROLS, same run: a completed leaf mounts, and the tree's own nesting still merges.
      #
      # (1) A protocol-COMPLETED gen-merge type mounts in a real `lib.evalModules` and its value
      # comes back.
      test-completed-leaf-still-mounts-control = {
        expr =
          (nixpkgsLib.evalModules {
            modules = [
              {
                options.x = nixpkgsLib.mkOption { type = t.str; };
                config.x = "ok";
              }
            ];
          }).config.x;
        expected = "ok";
      };
      # (2) The seam itself still merges: a parent tree nests a child through the child's `.type`.
      test-tree-still-nests-in-gen-merge-control = {
        expr =
          let
            child = gm.evalModuleTree { } [
              {
                options.a = gm.mkOption {
                  type = t.str;
                  default = "x";
                };
              }
            ];
          in
          cfg {
            modules = [
              { options.inner = gm.mkOption { type = child.type; }; }
              {
                config.inner = {
                  a = "set";
                };
              }
            ];
          };
        expected = {
          inner = {
            a = "set";
          };
        };
      };

      # The family is the class, and the class is enumerated by EVALUATION: every name in `types`
      # applied to a type at arity 0, 1 and 2 and to a list of types, kept when the result carries a
      # member other than a module set. A new member-taking combinator reds this cell until the
      # family covers it. `submodule` carries `moduleSet` and is the membership boundary itself.
      #
      # The five names skipped abort UNCATCHABLY on an arity misfit (`builtins.tryEval` cannot hold
      # a type error), and none takes a member: measured one process per name and arity, none
      # carries at any arity. A new name that aborts the same way reds this cell by its abort.
      test-the-family-covers-the-member-taking-census = {
        expr =
          let
            ap = f: x: if builtins.isFunction f then f x else null;
            carrying = v: builtins.isAttrs v && v ? carries && !(v.carries ? moduleSet);
            # The list arity first, so a list-taking combinator is never applied to a single type.
            arities = f: [
              (ap f [
                t.str
                t.str
              ])
              f
              (ap f t.str)
              (ap (ap f t.str) t.str)
            ];
            hit =
              v:
              let
                r = builtins.tryEval (carrying v);
              in
              r.success && r.value;
            unappliable = [
              "defaultOnError"
              "defineType"
              "formatErrors"
              "mkOption"
              "mkType"
            ];
          in
          builtins.filter (
            n:
            !(builtins.elem n unappliable)
            && builtins.any hit (arities (if n == "unique" then t.unique { message = ""; } else t.${n}))
          ) (builtins.attrNames t);
        expected = lib.unique (lib.sort lib.lessThan (map (f: f.of) (builtins.attrValues family.forms)));
      };

      # An undeclared key under a union is refused by name, as at a container element: the union
      # reaches the tree through its called fold, which is the strict one and carries no report.
      test-an-undeclared-key-under-a-union-is-refused-by-name = {
        expr = family.gen (t.either T t.str) {
          a = 1;
          zz = 2;
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `s\\.zz' is not declared by the nested tree that owns it \\(defined in <unknown-file>\\); the tree at `s' is merged where no undeclared report is carried$";
        };
      };

      # THE RIDER: the tree's fold refuses a definition outside its domain before the nested eval
      # runs, naming the option, where the loader used to refuse it as a module it could not load.
      test-a-bare-tree-refuses-a-string-before-its-nested-eval = {
        expr = family.gen T "hello";
        expectedError = {
          type = "ThrownError";
          msg = riderRefusal "s" "<unknown-file>";
        };
      };
      # …and it guards each arm of the fold, never the record: the fold stays a functor carrying
      # `.reported`, which the rich fold selects on, so the bare tree still reports what it drops.
      test-the-rider-keeps-the-fold-a-reporting-functor = {
        expr = {
          reported = T ? mergeDefs.reported;
          functor = T.mergeDefs ? __functor;
          undeclared =
            map (u: u.path)
              (gm.evalModuleTree { } [
                { options.s = gm.mkOption { type = T; }; }
                {
                  config.s = {
                    a = 1;
                    zz = 2;
                  };
                }
              ]).undeclared;
        };
        expected = {
          reported = true;
          functor = true;
          undeclared = [
            [
              "s"
              "zz"
            ]
          ];
        };
      };

      # THE KEEP-SET: foreign mounts that fold only through gen's own evals stay values. A
      # `submodule`'s fold IS gen's `evalModuleTree`, the eval boundary, so a union inside one is
      # membership however the submodule is mounted; a fence that propagated a foreign mode into
      # nested gen evals would red the submodule rows.
      test-a-union-choosing-its-string-member-first-still-mounts = {
        expr = family.foreign (t.either t.str T) "hello";
        expected = "hello";
      };
      test-a-submodule-over-the-tree-still-mounts = {
        expr = family.foreign (subOf T) { s.a = 5; };
        expected = {
          s.a = 5;
        };
      };
      test-a-container-of-submodules-over-the-tree-still-mounts = {
        expr = family.foreign (t.attrsOf (subOf T)) { k.s.a = 5; };
        expected = {
          k.s.a = 5;
        };
      };
      test-a-submodule-over-a-string-first-union-still-mounts = {
        expr = family.foreign (subOf (t.either t.str T)) { s = "hello"; };
        expected = {
          s = "hello";
        };
      };
      test-a-deferred-module-still-mounts = {
        expr =
          (nixpkgsLib.evalModules {
            modules = [
              {
                options.a = nixpkgsLib.mkOption { type = nixpkgsLib.types.int; };
              }
              (family.foreign t.deferredModule { a = 5; })
            ];
          }).config.a;
        expected = 5;
      };
      # A submodule-wrapped union over the tree, mounted, yields what gen's own eval yields for it:
      # the union is folded by the submodule's inner eval, which is gen's own.
      test-a-submodule-wrapped-union-mounts-a-module = {
        expr = family.foreign (subOf (t.either T t.str)) { s.a = 5; };
        expected = {
          s.a = 5;
        };
      };
      test-a-submodule-wrapped-union-mounts-a-string = {
        expr = family.foreign (subOf (t.either T t.str)) { s = "hello"; };
        expected = {
          s = "hello";
        };
      };

      # A caller composite whose `recarry` rebuilds ANOTHER type: no foreign fold rebuilds a type
      # through `recarry` (the export publishes the type's own fold), so abroad it folds its member
      # through the member's called fold, and the tree refuses by name, as in gen's own eval below.
      test-a-recarry-rebuilding-another-type-meets-the-called-fold-refusal-abroad = {
        expr = family.foreign (bad (t.either T t.str)) { a = 5; };
        expectedError = {
          type = "ThrownError";
          msg = calledFoldRefusal;
        };
      };
      # In gen's own eval the same composite folds its element by the called fold, since it carries
      # no `threaded` sibling, and the tree refuses: "A container that
      # does not thread it is REFUSED BY NAME — never a silent standalone evaluation". It yielded
      # `{ a = 5; }` before the switch. What carries it forward is a composite that threads the
      # sibling: `mergeDefs = { __functor = …; threaded = ev: …; }`, folding its element through `ev`.
      test-a-recarry-rebuilding-another-type-still-folds-in-gen = {
        expr = force (family.gen (bad (t.either T t.str)) { a = 5; });
        expectedError = {
          type = "ThrownError";
          msg = calledFoldRefusal;
        };
      };
      test-a-lawful-caller-composite-meets-the-called-fold-refusal-abroad = {
        expr = family.foreign (good (t.either T t.str)) { a = 5; };
        expectedError = {
          type = "ThrownError";
          msg = calledFoldRefusal;
        };
      };
      # A law-breaking composite over a leaf mounts with its own fold.
      test-a-law-breaking-composite-over-a-leaf-still-mounts = {
        expr = family.foreign (bad t.str) "hello";
        expected = "hello";
      };
      # …and so does one over a composite with no tree in it: its `recarry` is never read abroad.
      test-a-law-breaking-composite-over-a-composite-mounts-with-its-own-fold = {
        expr = family.foreign (bad (t.listOf t.str)) [ "x" ];
        expected = [ "x" ];
      };
      # The law, over the class: each combinator's `recarry` rebuilds a type of its own name.
      test-every-member-taking-combinator-recarries-to-itself = {
        expr = builtins.filter (
          n:
          let
            k = family.forms.${n}.mk t t.str;
          in
          (k.recarry (
            builtins.mapAttrs (_: c: if builtins.isList c then map (_: t.int) c else t.int) k.carries
          )).name != k.name
        ) (builtins.attrNames family.forms);
        expected = [ ];
      };

      # WHAT THE FENCE DOES NOT REACH, pinned so a change to either is a decision on the record.
      #
      # A foreign container over a gen union holding the tree: the STOCK one (nixpkgs `attrsOf`) is
      # re-homed in gen's eval as gen's own and folds (`ci/tests/nesting-threaded.nix`,
      # `nesting-threaded-fence`). An UNRECOGNISED one — a
      # non-default `placeholder` puts nixpkgs' `attrsWith` outside the six — threads through its
      # own `substSubModules` rebuild and gives nixpkgs' value.
      test-an-unrecognised-foreign-container-over-a-gen-union-threads-in-gen = {
        expr = family.gen (nixpkgsLib.types.attrsWith {
          elemType = t.either T t.str;
          placeholder = "host";
        }) { k.a = 5; };
        expected = {
          k.a = 5;
        };
      };
      # A caller fold closing over a union LEXICALLY carries no member, so no face of it is
      # rebuilt, and it calls the union's called fold, whose tree member refuses by name: the
      # called fold of a nesting type does not evaluate its tree.
      # It yielded `{ a = 5; }` before the switch. What carries the capability forward is the
      # threaded route: a caller fold states `mergeDefs.threaded = ev: …` and folds its union
      # through `ev` (the engine's threaded twin), so its tree is a child of the evaluation.
      test-a-lexical-closure-over-a-union-folds-abroad = {
        expr = force (
          family.foreign (t.defineType {
            name = "w";
            admits = _: true;
            mergeDefs = loc: defs: gm.mergeDefs loc (t.either T t.str) defs;
          }) { a = 5; }
        );
        expectedError = {
          type = "ThrownError";
          msg = calledFoldRefusal;
        };
      };
      # Control, same run: the same closure calling the union's PUBLISHED fold serves, at nixpkgs'
      # value.
      test-a-closure-over-a-unions-published-fold-is-served-abroad = {
        expr = family.foreign (t.defineType {
          name = "w";
          admits = _: true;
          mergeDefs = loc: defs: (t.either T t.str).merge loc defs;
        }) { a = 5; };
        expected = {
          a = 5;
        };
      };
    };
  # ── `withArgs`'s reserved keys ────────────────────────────────────────────────────────────
  # The inlet refuses a key a submodule's own evaluation would write over, AT THE MOMENT THE
  # CALLER STATES IT, and names the key. Refusing at the eval sites instead would be too late in
  # two ways: the loss would already have happened, and the caller's name for it would be gone.
  #
  # ★ THERE ARE THREE. `config`, `options` and `prefix` are injected by the ENGINE, at both strata
  # (`lib/modules.nix` `declArgs` and `baseArgs`), and the supplied set, on the RIGHT of `//` as in
  # nixpkgs' `doCollect`, may not state them. The engine refuses those three itself (`engine-reserved-args` below), but
  # only when a module is applied; the inlet answers when the caller states the key. `name` is not
  # one: `submodule` states it as a `_module.args` definition, which the caller's outranks
  # (`nixpkgs-protocol` `test-submodule-name-caller-specialArgs-wins`).
  #
  # Each cell reads the TEXT, not merely that it threw: `tryEval` discards the message, and "it
  # threw" passes on any refusal anywhere in the construction.
  # ── THE `name` REFUSAL NAMES ITS FILES IN THE RECORD'S ORDER ──────────────────────
  # A positioned child's `name` defined twice at one priority refuses as a module argument defined twice. gen's
  # `_module.args` record already lists the definitions in nixpkgs' order (`moduleOwn.definitions`), and the
  # refusal enumerates the same definitions, so it names their files in that order: one option, one definition
  # order. The refusal's TEXT is no parity claim (2026-10-20: ADR-0039 bounds a refusal to its
  # class), so each cell pins gen's own text, and its nixpkgs twin beside it pins nixpkgs' definition order.
  # The construction is `tests/_fixtures/published-module-set.nix`, read on gen's engine (`gm`), on the export
  # bridge (`bx`) and on nixpkgs (`np`), at the sites where the position meets a stated `name`: the type reused
  # (`again`), the child, `extendModules { prefix; }` and the type's `getSubOptions` (`docs`, where the
  # placeholder meets a type module's). `edge`: a type module stating a plain `name` beside a definition and the
  # position, with the type declared once (`located`) and twice (`redecl`, so gen holds no root).
  # RED before the landing: every gen cell, which listed the fold order and labelled the position
  # `<position>` (`againNm` of `shNamePlain` read `cfg.nix, <unknown-file>, <position>`).
  flake.testsError.published-module-set =
    let
      fx = import ../tests/_fixtures/published-module-set.nix {
        gm = genMerge;
        np = nixpkgsLib;
      };
      genText =
        files:
        "^gen-merge: module argument `name' \\(`_module\\.args\\.name'\\) is defined multiple times, and a module argument must be unique; defined in ${builtins.concatStringsSep ", " files}$";
      npText =
        loc: defs:
        "^The option `${loc}\\._module\\.args\\.name' is defined multiple times while it's expected to be unique\\.\n\nDefinition values:\n${
          builtins.concatStringsSep "" (
            map (d: "- In `${builtins.elemAt d 0}': \"${builtins.elemAt d 1}\"\n") defs
          )
        }Use `lib\\.mkForce value` or `lib\\.mkDefault value` to change the priority on any of these definitions\\.\n?$";
      # one row: the cell read on each arm, gen's two against gen's text and nixpkgs' against its own
      row = cell: read: loc: defs: {
        "test-gm-${cell}-names-the-record-order" = {
          expr = read "gm";
          expectedError = {
            type = "ThrownError";
            msg = genText (map builtins.head defs);
          };
        };
        "test-bx-${cell}-names-the-record-order" = {
          expr = read "bx";
          expectedError = {
            type = "ThrownError";
            msg = genText (map builtins.head defs);
          };
        };
        "test-np-${cell}-names-the-record-order" = {
          expr = read "np";
          expectedError = {
            type = "ThrownError";
            msg = npText loc defs;
          };
        };
      };
      raw =
        v: k: a:
        force (fx.raw a v k);
      edge = shape: a: force (fx.edge a shape);
      defName = name: [
        name
        "def-name"
      ];
      sub = [
        "type\\.nix"
        "sub"
      ];
      again = [
        "<unknown-file>"
        "again"
      ];
    in
    row "namePlain-again" (raw "namePlain" "againNm") "sub\\.again" [
      (defName "def\\.nix")
      sub
      again
    ]
    // row "shNamePlain-again" (raw "shNamePlain" "againNm") "sub\\.again" [
      (defName "cfg\\.nix")
      sub
      again
    ]
    // row "sh-again" (raw "sh" "againNm") "sub\\.again" [
      sub
      again
    ]
    // row "tmOD-again" (raw "tmOD" "againNm") "sub\\.again" [
      sub
      again
    ]
    // row "namePlain-child" (raw "namePlain" "childNm") "sub" [
      (defName "def\\.nix")
      [
        "<unknown-file>"
        "sub"
      ]
    ]
    // row "namePlain-extP" (raw "namePlain" "extPNm") "elsewhere" [
      (defName "def\\.nix")
      [
        "<unknown-file>"
        "sub"
      ]
    ]
    // row "tmOD-docs" (raw "tmOD" "docsNm") "p" [
      [
        "tn\\.nix"
        "tn"
      ]
      [
        "<unknown-file>"
        "‹name›"
      ]
    ]
    // row "edge-located" (edge "located") "s" [
      (defName "cfg\\.nix")
      [
        "tm\\.nix"
        "tm"
      ]
      [
        "<unknown-file>"
        "s"
      ]
    ]
    // row "edge-redecl" (edge "redecl") "s" [
      (defName "cfg\\.nix")
      [
        "tm\\.nix"
        "tm"
      ]
      [
        "<unknown-file>"
        "s"
      ]
    ];
  # ── AN EVALUATION ITS IMPORTER LOCATES IS NAMED ─────────────────────────────────────
  # The published module set locates the type's own modules by the evaluation's `root` and places the name
  # modules around them (`typeOver`), which needs the evaluation to be positioned or closed by the name
  # placeholder. Every `root` the engine passes is such a child; an evaluation located by a root and neither
  # refuses by name when its set is read, where it would publish its modules unlocated. The engine's rule record
  # is reached through the published `scope` formal (`_fixtures/scope-probe.nix`), with every child's `result`
  # reporting its knot as neither positioned nor closed. A `submodule` option's closed child is the located
  # evaluation production builds (a non-null group `root`); its module arguments read the guard at both of its
  # sites: `moduleType` through `typeOver`, `extendModules` through the extension's own set.
  # RED before the landing: the set was served, one module long.
  flake.testsError.located-evaluation-is-named =
    let
      probe = import ../tests/_fixtures/scope-probe.nix { inherit genScope genMergeWithScope; };
      unheld =
        attributes:
        attributes
        // {
          result =
            self: id:
            let
              v = attributes.result self id;
            in
            if id != "module-tree" && builtins.isAttrs v && v ? _own then
              v
              // {
                _own = v._own // {
                  holds = false;
                };
              }
            else
              v;
        };
      located =
        wrap:
        let
          pm = probe.probeWith wrap;
        in
        (pm.evalModuleTree { } [
          {
            options.s = pm.mkOption {
              type = pm.types.submodule (
                { moduleType, extendModules, ... }:
                {
                  options.typeSet = pm.mkOption { default = builtins.length moduleType.getSubModules; };
                  options.extended = pm.mkOption { default = builtins.attrNames (extendModules { }).config; };
                }
              );
            };
          }
        ]).config.s;
      unnamed = {
        type = "ThrownError";
        msg = "^gen-merge: an evaluation located by its importer \\(`root'\\) is neither positioned nor closed by the name placeholder, so its module set has no place for the name modules and is not published$";
      };
    in
    {
      # Control: the held child publishes its set (two modules) and extends.
      test-a-located-child-not-held-refuses-its-module-type = {
        expr = withControl (located (a: a)).typeSet 2 (located unheld).typeSet;
        expectedError = unnamed;
      };
      test-a-located-child-not-held-refuses-its-extension = {
        expr = withControl (located (a: a)).extended [ "extended" "typeSet" ] (located unheld).extended;
        expectedError = unnamed;
      };
    };
  # ── A TREE CLOSED BY THE NAME PLACEHOLDER SAYS SO WHEN IT IS BUILT ─────────────────────
  # Which of a tree's modules is the engine's name placeholder is stated by the binding that appends it
  # (`closedTree`), as nixpkgs' `submoduleWith` knows its placeholder because it placed it; no module is compared
  # to find out. A published extension module is read by no one, so its `name`, defined nowhere at the top level
  # (home-manager's `specialisation`), is never forced, and a user's module equal to the placeholder stays the
  # user's. RED before the landing: the first refused "module argument `name' is not defined" (a deep `==`
  # reaching `content` under every symbol order), and the second read the name module first and dropped the
  # user's.
  flake.testsError.closed-by-the-name-placeholder =
    let
      published =
        ext:
        (gm.evalModuleTree { } [
          (
            { name, extendModules, ... }:
            {
              options.s = gm.mkOption {
                type = (extendModules { modules = [ (ext name) ]; }).type;
                default = { };
              };
            }
          )
        ]).options.s.type.getSubModules;
      argsOf =
        m:
        if !builtins.isAttrs m then
          builtins.typeOf m
        else if m ? imports then
          map argsOf m.imports
        else
          builtins.attrNames m;
    in
    {
      # every pair the old test compared but `content` is the placeholder's, so it forced `name` in every order
      test-an-extension-reading-an-undefined-name-is-published-unread = {
        expr = builtins.length (
          published (name: {
            _file = "<unknown-file>";
            _module.args.name = gm.mkOptionDefault name;
          })
        );
        expected = 2;
      };
      # nixpkgs' order: the evaluation's own module, then the user's
      test-a-module-equal-to-the-placeholder-stays-the-users = {
        expr = map argsOf (
          published (_: {
            _file = "<unknown-file>";
            _module.args.name = gm.mkOptionDefault "‹name›";
          })
        );
        expected = [
          [ "lambda" ]
          [
            [
              "_file"
              "_module"
            ]
          ]
        ];
      };
    };
  # ── `submodule`'s `name`: WHICH refusal fires ──────────────────────────────
  # The value plane (`nixpkgs-protocol` `test-submodule-name-*`) holds THAT nixpkgs and gen both
  # refuse; these hold WHY, so a refusal for an unrelated reason cannot pass. Two definitions of
  # `name` at one priority refuse as a module argument defined twice, naming both files in the record's
  # order: with definitions the position (`<unknown-file>`, as the record and nixpkgs label it) is the
  # second, over none the `‹name›` placeholder is (an anonymous module, so the two read as one file's two
  # definitions).
  # A module reading `name` on the DECLARATION plane (`imports`, an option key) refuses by name as
  # any value-stratum argument does there (ADR-0033); nixpkgs overflows (infinite recursion) and
  # gen served the position's step before the name became a definition.
  flake.testsError.submodule-name =
    let
      reader =
        { name, ... }:
        {
          options.a = gm.mkOption {
            type = t.str;
            default = name;
          };
        };
      under =
        type: defs:
        (gm.evalModuleTree { } [
          { options.s = gm.mkOption { inherit type; }; }
          { s = defs; }
        ]).config.s;
      twice = files: {
        type = "ThrownError";
        msg = "^gen-merge: module argument `name' \\(`_module\\.args\\.name'\\) is defined multiple times, and a module argument must be unique; defined in ${files}$";
      };
      declRead = {
        type = "ThrownError";
        msg = "^gen-merge: a module read the module argument `name' while its own declarations were being folded.*";
      };
    in
    {
      test-a-plain-definition-and-the-position-are-defined-twice = {
        expr =
          (under (t.attrsOf (
            t.submodule [
              reader
              { _module.args.name = "plain"; }
            ]
          )) { x = { }; }).x.a;
        expectedError = twice "<unknown-file> \\(2 definitions\\)";
      };
      test-an-option-default-ties-the-placeholder = {
        expr =
          (under (t.submodule [
            reader
            { _module.args.name = gm.mkOptionDefault "od"; }
          ]) (gm.mkIf false { })).a;
        expectedError = twice "<unknown-file> \\(2 definitions\\)";
      };
      test-a-declaration-reading-name-in-imports-refuses-by-name = {
        expr =
          (under (t.attrsOf (
            t.submodule (
              { name, ... }:
              {
                imports = if name == "x" then [ { options.a = gm.mkOption { default = "ix"; }; } ] else [ ];
              }
            )
          )) { x = { }; }).x;
        expectedError = declRead;
      };
      test-a-declaration-reading-name-as-an-option-key-refuses-by-name = {
        expr =
          (under (t.attrsOf (
            t.submodule (
              { name, ... }:
              {
                options.${name} = gm.mkOption { default = "k"; };
              }
            )
          )) { x = { }; }).x;
        expectedError = declRead;
      };
      # LIVE CONTROL, same run: a caller's `name` is served on the declaration plane, as nixpkgs'
      # `specialArgs` are, so the two cells above refuse the position's name and not the read.
      test-control-a-callers-name-is-served-on-the-declaration-plane = {
        expr =
          (under (t.attrsOf (
            (t.submodule (
              { name, ... }:
              {
                options.${name} = gm.mkOption { default = "k"; };
              }
            )).withArgs
              { name = "caller"; }
          )) { x = { }; }).x;
        expected.caller = "k";
      };
    };
}
