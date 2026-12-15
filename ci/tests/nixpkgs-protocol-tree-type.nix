{
  evalRequest,
  genMerge,
  genTypes,
  nixpkgsLib,
  interface,
  genMergeCore,
  genMergeWithLib,
  ...
}:
let
  H = import ./_fixtures/nixpkgs-protocol-helpers.nix { inherit evalRequest genMerge nixpkgsLib; };
  inherit (H)
    gmT
    nameCellOf
    nameClassOf
    nameEdgeOf
    protocolFields
    resolves
    ;
  nameCell = nameCellOf "tree";
  nameClass = nameClassOf "tree";
  nameEdge = nameEdgeOf "tree";
in
{
  flake.tests.nixpkgs-protocol = {
    # ── THE TREE-AS-A-TYPE IS AN OPTION TYPE ──────────────
    # `(evalModuleTree …).type` is built at the crossing site (`defineType`), under nixpkgs' name for
    # a type whose definitions are modules, `submodule`, so it answers the whole protocol a foreign
    # engine reads. The mounts themselves are asserted in `ci/tests-error.nix` (`tree-type`), where a
    # refusal can be read beside a value.
    #
    # Read through `or`, the way every consumer of an optional protocol field reads it, so an ANSWER
    # of `null` stays distinguishable from a missing attribute.
    test-tree-type-is-an-option-type = {
      expr =
        let
          tree = genMerge.evalModuleTree { } [ { options.a = genMerge.mkOption { type = gmT.str; }; } ];
          ty = tree.type;
        in
        {
          isType = (ty._type or null) == "option-type";
          name = ty.name or "<absent>";
          answered = {
            deprecationMessage = ty.deprecationMessage or "<absent>";
            emptyValue = (ty.emptyValue or { }) ? value;
            nestedTypes = ty.nestedTypes or "<absent>";
            description = ty.description or "<absent>";
            subOptions = builtins.attrNames (ty.getSubOptions [ "s" ]);
          };
          # Every field of the fourteen is present.
          unanswered = builtins.filter (f: !(ty ? ${f})) protocolFields;
        };
      expected = {
        isType = true;
        name = "submodule";
        answered = {
          deprecationMessage = null;
          emptyValue = true;
          nestedTypes = { };
          description = "submodule";
          subOptions = [
            "_module"
            "a"
          ];
        };
        unanswered = [ ];
      };
    };
    # DEEP-FORCING A PUBLISHED DECLARATION TREE OF GEN TYPES REFUSES, for every such tree and not for the
    # tree-type: a published option record of a gen type refuses `valueMeta` by name (`lib/modules.nix`
    # `serveOptions`), and a deep force reads it. With the evaluated keys set aside, a declaration tree of leaf types
    # deep-forces, and so does one holding a free-standing `submodule`: a deep force reaches its empty
    # value, which the bridge's one root evaluation serves. So does one holding an
    # evaluation's own type: its empty value is that evaluation's on-demand `type` child (C). A
    # shallow read of the tree-type answers its name.
    test-a-deep-force-of-a-declaration-tree-meets-the-unanswered-keys = {
      expr =
        let
          child = genMerge.evalModuleTree { } [
            {
              options.a = genMerge.mkOption {
                type = gmT.str;
                default = "x";
              };
            }
          ];
          parentTree = genMerge.evalModuleTree { } [
            { options.inner = genMerge.mkOption { type = child.type; }; }
            {
              config.inner = {
                a = "set";
              };
            }
          ];
          parentSub = genMerge.evalModuleTree { } [
            {
              options.inner = genMerge.mkOption {
                type = gmT.submodule {
                  options.a = genMerge.mkOption {
                    type = gmT.str;
                    default = "x";
                  };
                };
              };
            }
          ];
          parentPlain = genMerge.evalModuleTree { } [
            {
              options.inner = genMerge.mkOption {
                type = gmT.str;
                default = "p";
              };
            }
          ];
          # the engine's own `_module` group is a group of records, not a record
          declarationOnly =
            opts:
            builtins.mapAttrs (
              _: o:
              builtins.removeAttrs o [
                "value"
                "isDefined"
                "definitions"
                "definitionsWithLocations"
                "files"
                "highestPrio"
                "declarationPositions"
                "options"
                "valueMeta"
              ]
            ) (builtins.removeAttrs opts [ "_module" ]);
        in
        {
          deepForceOfDeclTree = resolves parentTree.options;
          plainTypeDeclTree = resolves parentPlain.options;
          declarationsOfTreeTyped = resolves (declarationOnly parentTree.options);
          declarationsOfSubmoduleTyped = resolves (declarationOnly parentSub.options);
          declarationsOfPlainTyped = resolves (declarationOnly parentPlain.options);
          valueSideControl = resolves parentTree.config;
          shallowReadControl = parentTree.options.inner.type.name;
        };
      expected = {
        deepForceOfDeclTree = false;
        plainTypeDeclTree = false;
        declarationsOfTreeTyped = true;
        declarationsOfSubmoduleTyped = true;
        declarationsOfPlainTyped = true;
        valueSideControl = true;
        shallowReadControl = "submodule";
      };
    };
    # The nesting seam in gen's own evaluation: a parent tree declares an option typed with a child
    # tree's `.type` and the child merges the parent's definition.
    test-tree-type-still-nests-in-gen-merge-control = {
      expr =
        let
          child = genMerge.evalModuleTree { } [
            {
              options.a = genMerge.mkOption {
                type = gmT.str;
                default = "x";
              };
            }
          ];
        in
        (genMerge.evalModuleTree { } [
          { options.inner = genMerge.mkOption { type = child.type; }; }
          {
            config.inner = {
              a = "set";
            };
          }
        ]).config;
      expected = {
        inner = {
          a = "set";
        };
      };
    };
    # ── INSIDE gen's OWN EVAL, UNION MEMBERSHIP IS NOT MOUNTING ─────────────────────────────────
    # The boundary is the eval (ADR-0014), so a gen union folded by this engine holds the tree as
    # nesting and owes nixpkgs' answer over the same construction. The family is every
    # member-taking combinator at depth 1 and 2 over the tree, both member orders, with a module and
    # a string definition (`_fixtures/tree-union-family.nix`); a refusal on either side reads
    # `"REFUSED"`, so a construction both engines refuse agrees. Before the tree answered `admits`,
    # 68 of the 180 differed, every one of them this engine's `check` refusal of a union member.
    #
    # The hand cells are the definition shapes the family does not carry — a module written as
    # config, a function, a path, an absolute path string, a relative string and `null` — over the
    # binary union and a three-member one.
    test-tree-union-member-parity-over-the-class =
      let
        family = import ./_fixtures/tree-union-family.nix { inherit evalRequest genMerge nixpkgsLib; };
        try =
          v:
          let
            r = builtins.tryEval (builtins.deepSeq v v);
          in
          if r.success then r.value else "REFUSED";
        referenceTree =
          (nixpkgsLib.evalModules {
            modules = [
              {
                options.a = nixpkgsLib.mkOption {
                  type = nixpkgsLib.types.int;
                  default = 0;
                };
              }
            ];
          }).type;
        hand = {
          either = ts: x: ts.either x ts.str;
          oneOf3 =
            ts: x:
            ts.oneOf [
              ts.str
              ts.int
              x
            ];
        };
        shapes = {
          configAttrset = {
            config.a = 5;
          };
          function = _: { a = 5; };
          pathLiteral = ./_fixtures/def-reading-a5.nix;
          absString = toString ./_fixtures/def-reading-a5.nix;
          relString = "def-reading-a5.nix";
          null = null;
        };
        differs = gen: reference: try gen != try reference;
      in
      {
        expr = {
          family = map (c: "${c.construction}/${c.definition}") (
            builtins.filter (
              c: differs (family.gen c.gen c.value) (family.foreign c.reference c.value)
            ) family.cells
          );
          hand = builtins.concatMap (
            h:
            builtins.concatMap (
              s:
              if
                differs (family.gen (hand.${h} gmT family.T) shapes.${s}) (
                  family.foreign (hand.${h} nixpkgsLib.types referenceTree) shapes.${s}
                )
              then
                [ "${h}/${s}" ]
              else
                [ ]
            ) (builtins.attrNames shapes)
          ) (builtins.attrNames hand);
          cells = builtins.length family.cells;
        };
        # No construction differs. A container of trees under `lazyAttrsOf` (S1 class (a)) answers
        # as nixpkgs does: its position is a container node.
        expected = {
          family = [ ];
          hand = [ ];
          cells = 180;
        };
      };
    # The tree states its gen domain: the module-value domain, the `check` of its reference
    # `(lib.evalModules …).type` — attrset, function, path, absolute path string — and publishes it as
    # its `check`, read off `admits` at the crossing site.
    test-tree-type-states-its-module-domain = {
      expr =
        let
          ty = (genMerge.evalModuleTree { } [ { options.a = genMerge.mkOption { type = gmT.str; }; } ]).type;
        in
        {
          admits = map ty.admits [
            { }
            (_: { })
            ./_fixtures/plain-config.nix
            "/abs"
            "hello"
            3
          ];
          check = map ty.check [
            { }
            "hello"
          ];
        };
      expected = {
        admits = [
          true
          true
          true
          true
          false
          false
        ];
        check = [
          true
          false
        ];
      };
    };
    # ── THE TREE STATES `name` AS NIXPKGS' `submoduleWith` DOES
    # Every cell reads nixpkgs' answer for the same construction in the same cell, beside the
    # literal. The position's last step under every container, `‹name›` over no definitions and in
    # the docs, and the definition's priority: a module's `mkForce`/`mkDefault`/`mkOptionDefault` on
    # `_module.args.name`, or a plain definition, resolves against the position's normal priority.
    test-tree-type-name-bare = nameClass (e: {
      types = [ e.T ];
      defs = [ { } ];
    }) { v.a = "s"; };
    test-tree-type-name-empty = nameClass (e: {
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "‹name›"; };
    test-tree-type-name-attrsOf = nameClass (_: { }) { v.x.a = "x"; };
    test-tree-type-name-lazyAttrsOf = nameClass (e: {
      types = [ (e.ty.lazyAttrsOf e.T) ];
    }) { v.x.a = "x"; };
    test-tree-type-name-listOf =
      nameClass
        (e: {
          types = [ (e.ty.listOf e.T) ];
          defs = [
            [
              { }
              { }
            ]
          ];
        })
        {
          v = [
            { a = "[definition 1-entry 1]"; }
            { a = "[definition 1-entry 2]"; }
          ];
        };
    test-tree-type-name-nullOr = nameClass (e: {
      types = [ (e.ty.nullOr e.T) ];
      defs = [ { } ];
    }) { v.a = "s"; };
    test-tree-type-name-either = nameClass (e: {
      types = [ (e.ty.either e.T e.ty.int) ];
      defs = [ { } ];
    }) { v.a = "s"; };
    test-tree-type-name-oneOf = nameClass (e: {
      types = [
        (e.ty.oneOf [
          e.ty.int
          e.T
        ])
      ];
      defs = [ { } ];
    }) { v.a = "s"; };
    test-tree-type-name-attrsOf-attrsOf = nameClass (e: {
      types = [ (e.ty.attrsOf (e.ty.attrsOf e.T)) ];
      defs = [ { x.y = { }; } ];
    }) { v.x.y.a = "y"; };
    test-tree-type-name-docs = {
      expr = {
        ref = nameCell "ref" "np" (_: {
          docs = true;
        });
        gen = nameCell "own" "gen" (_: {
          docs = true;
        });
      };
      expected = {
        ref.v = "‹name›";
        gen.v = "‹name›";
      };
    };
    test-tree-type-name-control-reads-no-name = nameEdge (e: {
      mods = [
        {
          options.a = e.L.mkOption {
            type = e.leaf.str;
            default = "k";
          };
        }
      ];
    }) { v.x.a = "k"; };
    test-tree-type-name-nested-tree-takes-its-own-position =
      nameEdge
        (e: {
          mods = [
            (
              { name, ... }:
              {
                options.a = e.L.mkOption {
                  type = e.leaf.str;
                  default = name;
                };
                options.t = e.L.mkOption {
                  type = e.leaf.attrsOf (e.treeOf [ e.plain ] { }).type;
                };
                config.t.y = { };
              }
            )
          ];
        })
        {
          v.x = {
            a = "x";
            t.y.a = "y";
          };
        };
    test-tree-type-name-mkIf-false-element = nameEdge (e: {
      defs = [
        {
          x = e.R.mkIf false { };
          y = { };
        }
      ];
    }) { v.y.a = "y"; };
    test-tree-type-name-mkIf-false-bare = nameEdge (e: {
      types = [ e.T ];
      defs = [ (e.R.mkIf false { }) ];
    }) { v.a = "‹name›"; };
    test-tree-type-name-mkIf-false-list = nameEdge (e: {
      types = [ (e.ty.listOf e.T) ];
      defs = [
        [ { } ]
        (e.R.mkIf false [ { } ])
      ];
    }) { v = [ { a = "[definition 1-entry 1]"; } ]; };
    test-tree-type-name-nullOr-null = nameEdge (e: {
      types = [ (e.ty.nullOr e.T) ];
      defs = [ null ];
    }) { v = null; };
    test-tree-type-name-args-mkDefault-yields-to-the-position = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkDefault "dflt"; }
      ];
    }) { v.x.a = "x"; };
    test-tree-type-name-args-plain-is-defined-twice = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = "plain"; }
      ];
    }) { refused = true; };
    test-tree-type-name-args-mkOptionDefault-yields-to-the-position = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkOptionDefault "od"; }
      ];
    }) { v.x.a = "x"; };
    test-tree-type-name-args-mkForce-wins = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkForce "forced"; }
      ];
    }) { v.x.a = "forced"; };
    test-tree-type-name-args-mkDefault-over-the-placeholder = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkDefault "dflt"; }
      ];
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "dflt"; };
    test-tree-type-name-args-plain-over-the-placeholder = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = "plain"; }
      ];
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "plain"; };
    test-tree-type-name-args-mkOptionDefault-ties-the-placeholder = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkOptionDefault "od"; }
      ];
      types = [ e.T ];
      defs = [ ];
    }) { refused = true; };
    test-tree-type-name-args-mkDefault-in-the-docs = nameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkDefault "dflt"; }
      ];
      docs = true;
    }) { v = "dflt"; };
    test-tree-type-name-caller-specialArgs-wins = nameEdge (_: {
      specialArgs.name = "caller";
    }) { v.x.a = "caller"; };
    test-tree-type-name-caller-specialArgs-wins-over-no-definitions = nameEdge (e: {
      specialArgs.name = "caller";
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "caller"; };
    test-tree-type-name-root-args-do-not-reach-the-child = nameEdge (_: {
      root = [ { _module.args.name = "root"; } ];
    }) { v.x.a = "x"; };
    test-tree-type-name-root-specialArgs-do-not-reach-the-child = nameEdge (_: {
      rootSpecialArgs.name = "rootSA";
    }) { v.x.a = "x"; };
    test-tree-type-name-is-a-config-value = nameEdge (e: {
      mods = [
        (
          { config, ... }:
          {
            options.a = e.L.mkOption {
              type = e.leaf.str;
              default = config._module.args.name;
            };
          }
        )
      ];
    }) { v.x.a = "x"; };
    test-tree-type-name-functor-module = nameEdge (e: {
      mods = [ { __functor = _: e.plain; } ];
    }) { v.x.a = "x"; };
    test-tree-type-name-two-declarations-union-and-name =
      nameEdge
        (e: {
          types = [
            (e.ty.attrsOf e.T)
            (e.ty.attrsOf
              (e.treeOf [
                {
                  options.b = e.L.mkOption {
                    type = e.leaf.str;
                    default = "b";
                  };
                }
              ] { }).type
            )
          ];
        })
        {
          v.x = {
            a = "x";
            b = "b";
          };
        };
    test-tree-type-name-freeform =
      nameEdge
        (e: {
          mods = [
            (
              { name, ... }:
              {
                freeformType = e.leaf.attrsOf e.leaf.str;
                options.a = e.L.mkOption {
                  type = e.leaf.str;
                  default = name;
                };
              }
            )
          ];
          defs = [ { x.extra = "e"; } ];
        })
        {
          v.x = {
            a = "x";
            extra = "e";
          };
        };
  };
}
