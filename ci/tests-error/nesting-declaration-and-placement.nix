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
  # ── a nested evaluation's conflict NAMES THE DECLARING FILE (nixpkgs' `mergeOptionDecls`
  # → `fixupOptionType`) ──────────────────────────────────────────────────────────────────────────────
  # The evaluation a nixpkgs module-set type's merge runs is nixpkgs' own, so a conflict inside it is
  # nixpkgs' text, pinned whole. Its modules are located at the file of the declaration that carries the
  # type, an untyped declaration before it included (ci/tests/declared-file.nix). RED (the mount's
  # constant label): `In `<unknown-file>''; RED (the first declaring site's file): `In `decl.nix'' on the
  # untyped-first cell.
  flake.testsError.nested-declaring-file =
    let
      L = nixpkgsLib;
      inner = {
        options.inner = L.mkOption {
          type = L.types.int;
          default = 3;
        };
      };
      decl = f: {
        _file = f;
        options.s = L.mkOption {
          type = L.types.submodule inner;
          default = { };
        };
        options.at = L.mkOption {
          type = L.types.attrsOf (L.types.submodule inner);
          default = { };
        };
        options.ls = L.mkOption {
          type = L.types.listOf (L.types.submodule inner);
          default = [ ];
        };
      };
      conflict =
        read: ms:
        force (
          read (cfg {
            modules = ms;
          })
        );
      text =
        loc: file: def: v:
        "^The option `${loc}' has conflicting definition values:\n- In `${file}': 3\n- In `${def}': ${v}\nUse `lib\\.mkForce value` or `lib\\.mkDefault value` to change the priority on any of these definitions\\.\n?$";
    in
    {
      test-submodule-conflict-names-the-declaring-file = {
        expr = conflict (c: c.s.inner) [
          (decl "decl.nix")
          {
            _file = "nc.nix";
            config.s.inner = L.mkOptionDefault 5;
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = text "s\\.inner" "decl\\.nix" "nc\\.nix" "5";
        };
      };
      test-attrsOf-conflict-names-the-declaring-file = {
        expr = conflict (c: c.at.k.inner) [
          (decl "decl.nix")
          {
            _file = "na.nix";
            config.at.k.inner = L.mkOptionDefault 6;
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = text "at\\.k\\.inner" "decl\\.nix" "na\\.nix" "6";
        };
      };
      test-listOf-conflict-names-the-declaring-file = {
        expr = conflict (c: (builtins.head c.ls).inner) [
          (decl "decl.nix")
          {
            _file = "nl.nix";
            config.ls = [ { inner = L.mkOptionDefault 7; } ];
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = text "ls\\.\"\\[definition 1-entry 1\\]\"\\.inner" "decl\\.nix" "nl\\.nix" "7";
        };
      };
      # a gen container over the nixpkgs element: rebuilt over the located set, as nixpkgs' `attrsOf`
      # forwards it. RED (the element folded by its own merge): `In `<unknown-file>''
      test-gen-attrsOf-conflict-names-the-declaring-file = {
        expr = conflict (c: c.ga.k.inner) [
          {
            _file = "decl.nix";
            options.ga = L.mkOption {
              type = gm.types.attrsOf (L.types.submodule inner);
              default = { };
            };
          }
          {
            _file = "nc.nix";
            config.ga.k.inner = L.mkOptionDefault 5;
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = text "ga\\.k\\.inner" "decl\\.nix" "nc\\.nix" "5";
        };
      };
      test-untyped-first-conflict-names-the-typed-declaring-file = {
        expr = conflict (c: c.s.inner) [
          {
            _file = "decl.nix";
            options.s = L.mkOption { description = "untyped"; };
          }
          (decl "decl2.nix")
          {
            _file = "nc.nix";
            config.s.inner = L.mkOptionDefault 5;
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = text "s\\.inner" "decl2\\.nix" "nc\\.nix" "5";
        };
      };
    };
  # ── GEN'S OWN NESTING TYPES' REFUSALS NAME THE DECLARING FILE ──────────────────
  # The refusals inside a gen nesting type's tree, each read on both engines: `gen-…` is gen-merge's engine
  # over gen's types and `nixpkgs-…` is nixpkgs' engine over the twin, and both name `decl.nix` where the
  # nested module set states no `_file` (ci/tests/gen-nesting-declaring-file.nix reads the values). Each
  # reaches one collection of the nested tree: a conflict in an open set (the fold's collection), in a
  # closed set (the guard's own) and in a classed tree, and the removal walk's refusal over a closed and an
  # open set. The empty child's name placeholder stays `<unknown-file>` beside the located module, as
  # nixpkgs leaves its name module unlocated. RED (no root entry): `In `<unknown-file>'',
  # `Module `<unknown-file>``; RED (the placeholder located): `defined in decl.nix (2 definitions)`.
  # gen names the argument's files in the order its `_module.args` record lists them, last module first,
  # so gen's list reads `decl.nix, <unknown-file>`, as its nixpkgs twin's does.
  flake.testsError.gen-nesting-declaring-file =
    let
      on =
        gen:
        let
          L = if gen then gm else nixpkgsLib;
          T = L.types;
          ev = mods: if gen then gm.evalModuleTree { } mods else nixpkgsLib.evalModules { modules = mods; };
          treeOf =
            class: mods:
            (
              if gen then
                gm.evalModuleTree { inherit class; } mods
              else
                nixpkgsLib.evalModules {
                  inherit class;
                  modules = mods;
                }
            ).type;
          open =
            { options, ... }:
            {
              options.inner = L.mkOption {
                type = T.int;
                default = 3;
              };
            };
          closed.options.inner = L.mkOption {
            type = T.int;
            default = 3;
          };
          mid = {
            options.d = L.mkOption {
              type = T.submodule open;
              default = { };
            };
          };
          # the option `n' declared at `decl.nix' with type `t', and `nc.nix' defining `v' at `at'
          conflict =
            n: t: at: v:
            force (
              (ev [
                {
                  _file = "decl.nix";
                  options.${n} = L.mkOption {
                    type = t;
                    default = { };
                  };
                }
                {
                  _file = "nc.nix";
                  config = at (L.mkOptionDefault v);
                }
              ]).config
            );
          badRemoval =
            m:
            force
              (ev [
                {
                  _file = "decl.nix";
                  options.s = L.mkOption {
                    type = T.submodule {
                      imports = [
                        m
                        { disabledModules = [ { } ]; }
                      ];
                    };
                    default = { };
                  };
                }
              ]).config.s.inner;
          named =
            { name, ... }:
            {
              config._module.args.name = L.mkOptionDefault "x";
              options.nm = L.mkOption { default = name; };
            };
        in
        {
          open = conflict "s" (T.submodule open) (x: { s.inner = x; }) 5;
          openAttrsOf = conflict "at" (T.attrsOf (T.submodule open)) (x: { at.k.inner = x; }) 6;
          tree = conflict "tr" (treeOf null [ open ]) (x: { tr.inner = x; }) 7;
          depthTwo = conflict "d2" (T.submodule mid) (x: { d2.d.inner = x; }) 8;
          closed = conflict "s" (T.submodule closed) (x: { s.inner = x; }) 5;
          closedAttrsOf = conflict "at" (T.attrsOf (T.submodule closed)) (x: { at.k.inner = x; }) 6;
          classed = conflict "s" (treeOf "x" [ open ]) (x: { s.inner = x; }) 7;
          classedClosed = conflict "s" (treeOf "x" [ closed ]) (x: { s.inner = x; }) 8;
          removalClosed = badRemoval closed;
          removalOpen = badRemoval open;
          emptyName =
            force
              (ev [
                {
                  _file = "decl.nix";
                  options.lz = L.mkOption {
                    type = T.lazyAttrsOf (T.submodule named);
                    default = { };
                  };
                }
                {
                  _file = "def.nix";
                  config.lz.k = L.mkIf false { };
                }
              ]).config.lz.k.nm;
        };
      gen = on true;
      nixpkgs = on false;
      genText =
        loc: v:
        "^gen-merge: the option `${loc}' has conflicting definitions:\n- In `decl\\.nix': 3\n- In `nc\\.nix': ${v}$";
      nixpkgsText =
        loc: v:
        "^The option `${loc}' has conflicting definition values:\n- In `decl\\.nix': 3\n- In `nc\\.nix': ${v}\nUse `lib\\.mkForce value` or `lib\\.mkDefault value` to change the priority on any of these definitions\\.\n?$";
      removalText = "Module `decl\\.nix` contains a disabledModules item that is an attribute set, presumably a module, that does not have a `key` attribute\\. This means that the module system doesn't have any means to identify the module that should be disabled\\. Make sure that you've put the correct value in disabledModules: a string path relative to modulesPath, a path value, or an attribute set with a `key` attribute\\.$";
      pair = name: loc: v: {
        "test-gen-${name}-names-the-declaring-file" = {
          expr = gen.${name};
          expectedError = {
            type = "ThrownError";
            msg = genText loc v;
          };
        };
        "test-nixpkgs-${name}-names-the-declaring-file" = {
          expr = nixpkgs.${name};
          expectedError = {
            type = "ThrownError";
            msg = nixpkgsText loc v;
          };
        };
      };
    in
    pair "open" "s\\.inner" "5"
    // pair "openAttrsOf" "at\\.k\\.inner" "6"
    // pair "tree" "tr\\.inner" "7"
    // pair "depthTwo" "d2\\.d\\.inner" "8"
    // pair "closed" "s\\.inner" "5"
    // pair "closedAttrsOf" "at\\.k\\.inner" "6"
    // pair "classed" "s\\.inner" "7"
    // pair "classedClosed" "s\\.inner" "8"
    // {
      test-gen-removalClosed-names-the-declaring-file = {
        expr = gen.removalClosed;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: " + removalText;
        };
      };
      test-nixpkgs-removalClosed-names-the-declaring-file = {
        expr = nixpkgs.removalClosed;
        expectedError = {
          type = "ThrownError";
          msg = "^" + removalText;
        };
      };
      test-gen-removalOpen-names-the-declaring-file = {
        expr = gen.removalOpen;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: " + removalText;
        };
      };
      test-nixpkgs-removalOpen-names-the-declaring-file = {
        expr = nixpkgs.removalOpen;
        expectedError = {
          type = "ThrownError";
          msg = "^" + removalText;
        };
      };
      test-gen-emptyName-leaves-the-placeholder-unlocated = {
        expr = gen.emptyName;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: module argument `name' \\(`_module\\.args\\.name'\\) is defined multiple times, and a module argument must be unique; defined in decl\\.nix, <unknown-file>$";
        };
      };
      test-nixpkgs-emptyName-leaves-the-placeholder-unlocated = {
        expr = nixpkgs.emptyName;
        expectedError = {
          type = "ThrownError";
          msg = "^The option `_module\\.args\\.name' is defined multiple times while it's expected to be unique\\.\n\nDefinition values:\n- In `decl\\.nix': \"x\"\n- In `<unknown-file>': \"‹name›\"\nUse `lib\\.mkForce value` or `lib\\.mkDefault value` to change the priority on any of these definitions\\.\n?$";
        };
      };
    };
  # The nesting declaration's two refusals. `declaresNesting` at fuel
  # exhaustion (S2, RULED (i)) names the fuel and the remedy, on nixpkgs' `types.json` shape; a
  # `declaresNesting` marker other than `false` is refused at `mkOptionType`, naming the field.
  # `ci/tests/nesting-declaration.nix` pins that each is catchable and holds the opt-out's arm.
  flake.testsError.nesting-declaration =
    let
      np = nixpkgsLib.types;
      # `ci/tests/nesting-declaration.nix`'s stand-in, stating no `getSubModules`, and its record offering an element
      # by payload alone. Below a nixpkgs container the walks ask a frontier member `getSubModules` first, as
      # nixpkgs' `fixupOptionType` does, so each read aborts as nixpkgs' own mount of the same container aborts
      # (the `-nixpkgs-mount` twin): divergence inherited, not added
      standIn = {
        name = "standIn";
        nests = { };
        mergeDefs = {
          __functor =
            _: _loc: defs:
            (builtins.head defs).value;
          threaded =
            _ev: _loc: defs:
            (builtins.head defs).value;
        };
      };
      handrolled = elemType: {
        name = "handrolled";
        functor = {
          name = "handrolled";
          payload = { inherit elemType; };
        };
      };
      noModuleSet = {
        type = "EvalError";
        msg = "attribute 'getSubModules' missing";
      };
      mounted =
        type: def:
        force
          (nixpkgsLib.evalModules {
            modules = [
              { options.h = nixpkgsLib.mkOption { inherit type; }; }
              { config.h = def; }
            ];
          }).config.h;
      standInReads = {
        foreign = {
          gen = interface.canNest (np.attrsOf standIn);
          twin = mounted (np.attrsOf standIn) { a = 1; };
        };
        # the gen arms of these four are read at the doors (`nesting-declaration-at-the-door`)
        direct.twin = mounted (np.uniq standIn) 1;
        transitive.twin = mounted (np.uniq (np.attrsOf standIn)) { a = 1; };
        coerced.twin = mounted (np.coercedTo np.str (x: x) standIn) "s";
        below.twin = mounted (np.uniq (handrolled standIn)) 1;
      };
    in
    builtins.listToAttrs (
      builtins.concatMap (
        m:
        (
          if standInReads.${m} ? gen then
            [
              {
                name = "test-a-stand-in-stating-no-module-set-aborts-below-a-nixpkgs-container-${m}";
                value = {
                  expr = force standInReads.${m}.gen;
                  expectedError = noModuleSet;
                };
              }
            ]
          else
            [ ]
        )
        ++ [
          {
            name = "test-a-stand-in-stating-no-module-set-aborts-below-a-nixpkgs-container-${m}-nixpkgs-mount";
            value = {
              expr = standInReads.${m}.twin;
              expectedError = noModuleSet;
            };
          }
        ]
      ) (builtins.attrNames standInReads)
    )
    // {
      test-a-true-marker-is-refused-at-mk-option-type = {
        expr = force (
          gm.mkOptionType {
            name = "marked";
            declaresNesting = true;
          }
        );
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option type `marked' states `declaresNesting' as `true'; the field is a declared opt-out and takes only `false'[.] A type that wraps a gen nesting type states it by carrying that type as its element, not by this field$";
        };
      };
      test-a-non-boolean-marker-is-refused-at-mk-option-type = {
        expr = force (
          gm.mkOptionType {
            name = "marked";
            declaresNesting = "no";
          }
        );
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option type `marked' states `declaresNesting' as a string; the field is a declared opt-out and takes only `false'[.] A type that wraps a gen nesting type states it by carrying that type as its element, not by this field$";
        };
      };
    };
  # What a foreign type declares, read at the doors that read it. `mkOptionType` refuses a type
  # declaring a gen nesting element it cannot thread, a payload offering one, a walk past its fuel and
  # a marker other than `false`, each by name. Below a nixpkgs container a stand-in stating no module
  # set aborts at `mkOptionType` and at an option alike, as nixpkgs' own mount of the same container
  # does (`nesting-declaration`'s `-nixpkgs-mount` twins); each abort cell's control serves the same
  # container over a stock element and over an opted-out gen `submodule`, at the same door.
  flake.testsError.nesting-declaration-at-the-door =
    let
      np = nixpkgsLib.types;
      standIn = {
        name = "standIn";
        nests = { };
        mergeDefs = {
          __functor =
            _: _loc: defs:
            (builtins.head defs).value;
          threaded =
            _ev: _loc: defs:
            (builtins.head defs).value;
        };
      };
      standInF = standIn // {
        getSubModules = [ ];
      };
      handrolled = elemType: {
        name = "handrolled";
        functor = {
          name = "handrolled";
          payload = { inherit elemType; };
        };
      };
      valueType = np.nullOr (
        np.oneOf [
          np.str
          (np.attrsOf valueType)
          (np.listOf valueType)
        ]
      );
      imported = x: builtins.seq (gm.mkOptionType x) true;
      atOption =
        type: def:
        force
          (gm.evalModuleTree { } [
            { options.o = gm.mkOption { inherit type; }; }
            { config.o = def; }
          ]).config.o;
      door = "^gen-merge: `mkOptionType': ";
      declares =
        name: role:
        door
        + "the option type `${name}' declares a gen nesting type as an element [(]its `nestedTypes[.]${role}'[)], and it cannot thread the evaluation to that nested tree here.*";
      offers =
        door + "the option type `handrolled' offers a type declaring a gen nesting type to merge on .*";
      refusal = msg: {
        type = "ThrownError";
        inherit msg;
      };
      noModuleSet = {
        type = "EvalError";
        msg = "attribute 'getSubModules' missing";
      };
      optedOut = t.submodule { } // {
        declaresNesting = false;
      };
      # each variant: its container over an element, and a definition for each element (`str`, the opted-out
      # `submodule`, the stand-in)
      variants = {
        direct = {
          over = np.uniq;
          str = "s";
          sub = { };
          standIn = 1;
        };
        transitive = {
          over = e: np.uniq (np.attrsOf e);
          str.a = "s";
          sub.a = { };
          standIn.a = 1;
        };
        coerced = {
          over = np.coercedTo np.str (x: x);
          str = "s";
          sub = { };
          standIn = "s";
        };
        below = {
          over = e: np.uniq (handrolled e);
          str = "s";
          sub = { };
          standIn = 1;
        };
      };
    in
    {
      test-a-type-declaring-a-nesting-element-is-refused-by-name = {
        expr = imported (np.uniq standInF);
        expectedError = refusal (declares "unique" "elemType");
      };
      test-a-type-declaring-a-nesting-element-transitively-is-refused-by-name = {
        expr = imported (np.uniq (np.attrsOf standInF));
        expectedError = refusal (declares "unique" "elemType");
      };
      test-a-coerced-type-declaring-a-nesting-element-is-refused-by-name = {
        expr = imported (np.coercedTo np.str (x: x) standInF);
        expectedError = refusal (declares "coercedTo" "finalType");
      };
      test-a-payload-offering-a-nesting-element-is-refused-by-name = {
        expr = imported (handrolled standIn);
        expectedError = refusal offers;
      };
      test-a-payload-offering-a-nesting-element-below-is-refused-by-name = {
        expr = imported (np.uniq (handrolled standIn // { getSubModules = [ ]; }));
        expectedError = refusal offers;
      };
      test-a-payload-offering-a-nesting-member-is-refused-by-name = {
        expr = imported (handrolled [
          np.str
          standIn
        ]);
        expectedError = refusal offers;
      };
      test-a-self-referential-element-is-refused-naming-the-fuel-and-the-remedy = {
        expr = imported (np.uniq valueType);
        expectedError = refusal "^gen-merge: cannot decide whether the option type `unique' declares a gen nesting type as an element: its type structure nests deeper than the walk's fuel [(]32[)], as a self-referential element does[.] Wrap the element in a recognised container [(]attrsOf, lazyAttrsOf, listOf, nullOr, either, oneOf[)], declare no gen nesting element, or state the answer with `declaresNesting = false' on the type$";
      };
      test-a-true-marker-on-a-type-is-refused = {
        expr = imported (np.uniq np.str // { declaresNesting = true; });
        expectedError = refusal "^gen-merge: the option type `unique' states `declaresNesting' as `true'.*";
      };
      test-a-string-marker-on-a-type-is-refused = {
        expr = imported (np.uniq np.str // { declaresNesting = "no"; });
        expectedError = refusal "^gen-merge: the option type `unique' states `declaresNesting' as a string.*";
      };
      test-a-true-marker-on-an-element-is-refused-where-the-walk-meets-it = {
        expr = imported (np.uniq (np.str // { declaresNesting = true; }));
        expectedError = refusal "^gen-merge: the option type `str' states `declaresNesting' as `true'.*";
      };
      test-a-string-marker-on-an-element-is-refused-where-the-walk-meets-it = {
        expr = imported (np.uniq (np.str // { declaresNesting = "no"; }));
        expectedError = refusal "^gen-merge: the option type `str' states `declaresNesting' as a string.*";
      };
    }
    // builtins.listToAttrs (
      builtins.concatMap (
        m:
        let
          v = variants.${m};
        in
        [
          {
            name = "test-a-stand-in-stating-no-module-set-aborts-below-a-nixpkgs-container-${m}-at-mk-option-type";
            value = {
              expr =
                withControl
                  [
                    (imported (v.over np.str))
                    (imported (v.over optedOut))
                  ]
                  [ true true ]
                  (imported (v.over standIn));
              expectedError = noModuleSet;
            };
          }
          {
            name = "test-a-stand-in-stating-no-module-set-aborts-below-a-nixpkgs-container-${m}-at-an-option";
            value = {
              expr =
                withControl
                  [
                    (atOption (v.over np.str) v.str)
                    (atOption (v.over optedOut) v.sub)
                  ]
                  [ null null ]
                  (atOption (v.over standIn) v.standIn);
              expectedError = noModuleSet;
            };
          }
        ]
      ) (builtins.attrNames variants)
    );
  # Placement: the refusals a nested tree's placement adds, each anchored
  # `^…$`. `ci/tests/nesting-placement.nix` pins that each is catchable where it fires.
  flake.testsError.nesting-placement =
    let
      sub = t.submodule { options.x = gm.mkOption { type = t.int; }; };
      host =
        type: defs:
        [
          { options.o = gm.mkOption { inherit type; }; }
        ]
        ++ map (d: { config.o = d; }) defs;
      tree = (gm.evalModuleTree { } [ { options.x = gm.mkOption { type = t.int; }; } ]).type;
      laxTree =
        (gm.evalModuleTree { check = false; } [ { options.x = gm.mkOption { type = t.int; }; } ]).type;
      recsub = t.submodule {
        options.x = gm.mkOption { type = recsub; };
        options.v = gm.mkOption {
          type = t.int;
          default = 7;
        };
      };
      down = d: v: if d == 0 then v else down (d - 1) v.x;
      # A consumer's stepped container holding itself at the key `a` (`stepRoot`'s shape,
      # `ci/tests/nesting-keys.nix`). `minting`: the split states `a` with no definition there, so
      # a container node mints a container node over an empty seed with no tree between; else it
      # keys `a` from the definitions only. `recCOf true` hands an undefined `a` to its own threaded
      # fold rather than to `gm.mergeDefs`.
      recC = recCOf false;
      recCOf =
        servesEmpty: minting:
        let
          self = t.defineType {
            name = "recC";
            elemType = self;
            carries.element = self;
            recarry = _: self;
            substructure = {
              declares = _: { };
              modules = null;
              rebuild = _: self;
            };
            inherit split;
            mergeDefs = {
              __functor = _: foldWith (e: gm.mergeDefs e.loc e.type e.defs);
              threaded =
                ev:
                foldWith (
                  e:
                  let
                    at = ev // {
                      position = ev.position ++ e.step;
                    };
                  in
                  if servesEmpty && e.defs == [ ] then
                    e.type.mergeDefs.threaded at e.loc [ ]
                  else
                    gm.mergeDefs e.loc (e.type // { mergeDefs = e.type.mergeDefs.threaded at; }) e.defs
                );
            };
          };
          split =
            loc: defs:
            let
              ds = builtins.concatMap (
                d:
                if builtins.isAttrs d.value && d.value ? a then
                  [
                    {
                      inherit (d) file;
                      value = d.value.a;
                    }
                  ]
                else
                  [ ]
              ) defs;
            in
            if minting || ds != [ ] then
              [
                {
                  step = [ "a" ];
                  loc = loc ++ [ "a" ];
                  defs = ds;
                  type = self;
                }
              ]
            else
              [ ];
          foldWith =
            foldElement: loc: defs:
            builtins.listToAttrs (
              map (e: {
                name = builtins.head e.step;
                value = foldElement e;
              }) (split loc defs)
            );
        in
        self;
      # `n` levels of `a` over an empty leaf
      nestA = n: if n == 0 then { } else { a = nestA (n - 1); };
      enumerate =
        type: defs:
        builtins.length
          (genMergeCore.evalModuleTreeExposed { modules = host type defs; })._evaluation.allNodeIds;
      called =
        type: field: loc:
        "^gen-merge: `${type}'${
          if loc == null then "" else " at option `${loc}'"
        }: its called `${field}' does not evaluate the nested tree: a nested tree is a child of the one evaluation that holds it [(]`evalModuleTree'[)], read through its fold's threaded sibling, and no second evaluation is made for it$";
    in
    {
      # U2-l: a candidate's `result`, read by its identifier.
      test-a-candidates-result-names-the-door-and-its-loc = {
        expr =
          let
            r = genMergeCore.evalModuleTreeExposed {
              modules = host (t.lazyAttrsOf (t.either sub t.str)) [ { foo = "s"; } ];
            };
          in
          force
            (r._evaluation.get (genScope.mintNtaId {
              host = "module-tree";
              name = "nested";
              group = "[\"o\"]";
              key = "[\"foo\"]";
            }) "result").config;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree': option `o[.]foo': the fold of the tree holding it did not select a nested tree at this position [(]it folds as `string'[)], so this nested tree is a candidate and is never evaluated$";
        };
      };
      # U2-s: growth over empty seeds past the fuel.
      test-growth-over-empty-seeds-names-the-fuel-and-the-remedy = {
        expr = force (down 32 (gm.evalModuleTree { } (host recsub [ ])).config.o);
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree': option `x' holds a nested tree with no definition inside 32 enclosing nested trees that have none either: a nesting type that holds itself grows undefined trees without end, and the walk refuses past its fuel of 32 rather than hang[.] Define the position, or reach the recursion through a container whose keys are data [(]`attrsOf', `listOf'[)]$";
        };
      };
      # The same growth through container nodes alone: a container node minting a
      # container node over an empty seed, with no tree between, is refused by the same name. `recC`
      # is a container node only while `canNest` answers `true` at its fuel's exhaustion;
      # a move of that answer reds these cells.
      test-container-growth-over-empty-seeds-names-the-fuel = {
        expr = enumerate (recC true) [ ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree': option `o([.]a){33}' holds a container node with no definition inside 32 enclosing container nodes that have none either: a container type that holds itself grows undefined container nodes without end, and the walk refuses past its fuel of 32 rather than hang[.] Define the position, or reach the recursion through a container whose keys are data [(]`attrsOf', `listOf'[)]$";
        };
      };
      test-container-growth-over-empty-seeds-refuses-catchably = {
        expr = (builtins.tryEval (enumerate (recC true) [ ])).success;
        expected = false;
      };
      # THE READ PLANE: a read through the fold does not descend undefined container nodes, so the
      # fuel prices enumeration alone here. A container node's value over no definitions is its
      # type's empty value or this refusal, never a fold, so even a fold that hands its undefined
      # element to the element's own fold (`recCOf true`) stops at the first undefined level.
      test-a-container-read-stops-at-the-first-undefined-node = {
        expr = builtins.attrNames (gm.evalModuleTree { } (host (recCOf true true) [ { } ])).config.o.a;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `o[.]a' has no definitions after priority resolution$";
        };
      };
      # A definition resets the run: over a chain defined 34 deep, the type-driven growth is refused
      # 33 levels past the last definition, never at the fuel's depth.
      test-container-growth-counts-from-the-last-definition = {
        expr = enumerate (recC true) [ (nestA 34) ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree': option `o([.]a){67}' holds a container node with no definition inside 32 enclosing container nodes that have none either: .* rather than hang[.] .*$";
        };
      };
      # The control: the same container keyed from its definitions enumerates, defined and not, and
      # a defined chain deeper than the fuel is never refused.
      test-a-self-holding-container-keyed-by-data-enumerates = {
        expr = {
          undefined = (builtins.tryEval (enumerate (recC false) [ ])).success;
          defined = (builtins.tryEval (enumerate (recC false) [ { a.a = { }; } ])).success;
          deep = (builtins.tryEval (enumerate (recC false) [ (nestA 34) ])).success;
        };
        expected = {
          undefined = true;
          defined = true;
          deep = true;
        };
      };
      # Item 1: a nesting type's called fold refuses.
      test-a-submodules-called-fold-refuses = {
        expr = force (
          gm.mergeDefs [ "o" ] sub [
            {
              file = "/f";
              value.x = 1;
            }
          ]
        );
        expectedError = {
          type = "ThrownError";
          msg = called "submodule" "mergeDefs" "o";
        };
      };
      # A free-standing type's empty value is not refused: no gen evaluation holds it, so it is the
      # bridge's one root evaluation, nixpkgs' `base.config`.
      test-a-submodules-called-empty-value-is-nixpkgs-base-config =
        let
          m = {
            options.x = gm.mkOption {
              type = t.int;
              default = 1;
            };
          };
          nm = {
            options.x = nixpkgsLib.mkOption {
              type = nixpkgsLib.types.int;
              default = 1;
            };
          };
          served = v: builtins.deepSeq v (removeAttrs v [ "_module" ]);
        in
        {
          expr = served (t.submodule m).whenEmpty.value;
          expected = served (nixpkgsLib.types.submoduleWith { modules = [ nm ]; }).emptyValue.value;
        };
      test-the-tree-records-called-fold-refuses = {
        expr = force (
          gm.mergeDefs [ "o" ] tree [
            {
              file = "/f";
              value.x = 1;
            }
          ]
        );
        expectedError = {
          type = "ThrownError";
          msg = called "submodule" "mergeDefs" "o";
        };
      };
      # An evaluation's own type's empty value is not refused either: it is that evaluation's on-demand
      # `type` child, its module set over no definitions, nixpkgs' `base.config`.
      test-the-tree-records-called-empty-value-is-nixpkgs-base-config =
        let
          m = {
            options.x = gm.mkOption {
              type = t.int;
              default = 1;
            };
          };
          nm = {
            options.x = nixpkgsLib.mkOption {
              type = nixpkgsLib.types.int;
              default = 1;
            };
          };
          served = v: builtins.deepSeq v (removeAttrs v [ "_module" ]);
        in
        {
          expr = served (gm.evalModuleTree { } [ m ]).type.whenEmpty.value;
          expected = served (nixpkgsLib.evalModules { modules = [ nm ]; }).type.emptyValue.value;
        };
      # U2-o's `submodule` row (v7, gate v1 K2): a lax tree inside a `submodule` evaluates in the
      # submodule's called mode, `{ true; false; }`, so the finding is today's, byte for byte. The
      # `$` is load-bearing: v6's mode gives a message carrying this one as its prefix.
      test-a-lax-tree-inside-a-submodule-refuses-with-todays-message = {
        expr =
          force
            (gm.evalModuleTree { } [
              {
                options.s = gm.mkOption {
                  type = t.submodule { options.t = gm.mkOption { type = laxTree; }; };
                };
              }
              {
                _file = "/r1";
                config.s.t = {
                  x = 1;
                  bogus = 2;
                };
              }
            ]).config.s.t;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `s[.]t[.]bogus' is not declared by the nested tree that owns it$";
        };
      };
    };
}
