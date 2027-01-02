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
    ;
  subNameClass = nameClassOf "submodule";
  subNameEdge = nameEdgeOf "submodule";
in
{
  flake.tests.nixpkgs-protocol = {
    # ── `submodule` STATES `name` AS NIXPKGS' `submoduleWith` DOES ───────────────
    # The tree's construction, on `submodule`: the position's `_module.args.name` definition over the
    # `‹name›` placeholder, so a module's override resolves by priority and a caller's `name`
    # (`withArgs`, nixpkgs' `specialArgs`) outranks both. Each cell reads nixpkgs' answer beside it.
    test-submodule-name-bare = subNameClass (e: {
      types = [ e.T ];
      defs = [ { } ];
    }) { v.a = "s"; };
    test-submodule-name-empty = subNameClass (e: {
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "‹name›"; };
    test-submodule-name-attrsOf = subNameClass (_: { }) { v.x.a = "x"; };
    test-submodule-name-listOf = subNameClass (e: {
      types = [ (e.ty.listOf e.T) ];
      defs = [ [ { } ] ];
    }) { v = [ { a = "[definition 1-entry 1]"; } ]; };
    test-submodule-name-docs = {
      expr = {
        ref = nameCellOf "submodule" "ref" "np" (_: {
          docs = true;
        });
        gen = nameCellOf "submodule" "own" "gen" (_: {
          docs = true;
        });
      };
      expected = {
        ref.v = "‹name›";
        gen.v = "‹name›";
      };
    };
    test-submodule-name-control-reads-no-name = subNameEdge (e: {
      mods = [
        {
          options.a = e.L.mkOption {
            type = e.leaf.str;
            default = "k";
          };
        }
      ];
    }) { v.x.a = "k"; };
    test-submodule-name-args-mkForce-wins = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkForce "forced"; }
      ];
    }) { v.x.a = "forced"; };
    test-submodule-name-args-mkDefault-yields-to-the-position = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkDefault "dflt"; }
      ];
    }) { v.x.a = "x"; };
    test-submodule-name-args-plain-is-defined-twice = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = "plain"; }
      ];
    }) { refused = true; };
    test-submodule-name-args-mkOptionDefault-yields-to-the-position = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkOptionDefault "od"; }
      ];
    }) { v.x.a = "x"; };
    test-submodule-name-args-mkDefault-over-the-placeholder = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkDefault "dflt"; }
      ];
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "dflt"; };
    test-submodule-name-args-mkOptionDefault-ties-the-placeholder = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkOptionDefault "od"; }
      ];
      types = [ e.T ];
      defs = [ ];
    }) { refused = true; };
    test-submodule-name-args-mkDefault-in-the-docs = subNameEdge (e: {
      mods = [
        e.plain
        { _module.args.name = e.L.mkDefault "dflt"; }
      ];
      docs = true;
    }) { v = "dflt"; };
    # A structured module's top-level `meta` is one more definition beside its `config`, as nixpkgs'
    # `unifyModuleSyntax` adds it (`addMeta`: `mkMerge [ config { meta = m.meta; } ]`), so a `config` that is a
    # property or defines `meta` itself keeps both. nixos' acme/default.nix is the `merge` shape; the plain one is
    # the control. Each shape is read against nixpkgs' own evaluation.
    test-a-modules-meta-is-a-definition-beside-its-config =
      let
        L = nixpkgsLib;
        decl = {
          options.meta.doc = L.mkOption {
            type = L.types.path // {
              merge = loc: defs: defs;
            };
            default = [ ];
          };
          options.meta.k = L.mkOption {
            type = L.types.listOf L.types.str;
            default = [ ];
          };
          options.x = L.mkOption { default = 0; };
        };
        meta = {
          doc = "/x/a.md";
          k = [ "m" ];
        };
        shapes = {
          plain = {
            options = { };
            config.x = 1;
            inherit meta;
          };
          merge = {
            options = { };
            config = L.mkMerge [ { x = 1; } ];
            inherit meta;
          };
          ifTrue = {
            options = { };
            config = L.mkIf true { x = 1; };
            inherit meta;
          };
          configHasMeta = {
            options = { };
            config.meta.k = [ "c" ];
            inherit meta;
          };
        };
        read =
          ev: m:
          let
            c =
              (ev [
                decl
                m
              ]).config;
          in
          {
            doc = map (d: d.value) c.meta.doc;
            inherit (c.meta) k;
            inherit (c) x;
          };
      in
      {
        expr = builtins.mapAttrs (_: read (genMerge.evalModuleTree { })) shapes;
        expected = builtins.mapAttrs (_: read (modules: L.evalModules { inherit modules; })) shapes;
      };
    # A nixpkgs constructor that states its own phrase over its container's (`nonEmptyListOf`)
    # keeps it where gen's evaluation rebuilds the declared type over its module set, as nixpkgs' `fixupOptionType`
    # serves that record's own rebuild. Nested in a container, around itself, and over a leaf (no rebuild: the
    # control that the phrase was never lost there), each read against nixpkgs' own evaluation of the same option.
    test-a-rebuilt-container-keeps-its-constructors-phrase =
      let
        t = nixpkgsLib.types;
        sub = t.submodule { options.x = nixpkgsLib.mkOption { type = t.int; }; };
        shapes = {
          overSubmodule = t.nonEmptyListOf sub;
          nested = t.attrsOf (t.nonEmptyListOf sub);
          twice = t.nonEmptyListOf (t.nonEmptyListOf sub);
          overLeaf = t.nonEmptyListOf t.int;
        };
        phrase =
          ev: ty:
          (ev { modules = [ { options.o = nixpkgsLib.mkOption { type = ty; }; } ]; })
          .options.o.type.description;
      in
      {
        expr = builtins.mapAttrs (_: phrase (r: genMerge.evalModuleTree { } r.modules)) shapes;
        expected = builtins.mapAttrs (_: phrase nixpkgsLib.evalModules) shapes;
      };
    # A caller's `config`, `options` and `prefix` are served as nixpkgs serves them
    # (ADR-0039's serve half), at every door a caller's set enters and on every module-set shape: a
    # module reading the key reads the CALLER's value, and a set with no reader evaluates as without
    # it. The fresh key `argand` is the live control: the channel works and the expected table is not
    # vacuous. Each gen door is read against nixpkgs' own door of that shape, in one cell.
    # `baseArgNames` (lib/modules.nix), the one list `refusingSubmodule` reads, is every base
    # module argument a module receives: root and positioned, declaration and value strata, an engine built
    # with nixpkgs' `lib` and one built with none, no caller key. A key added to or dropped from `declArgs` or
    # `baseArgs` without the list reds here. `name` is given to a module whose header names it, as in
    # nixpkgs, so a positioned submodule's `named` module is the one that shows it.
    test-baseArgNames-is-every-key-the-engine-supplies =
      let
        keysOf =
          gm:
          let
            T = gm.types;
            decl = a: {
              options = builtins.listToAttrs (
                map (k: {
                  name = "d_${k}";
                  value = gm.mkOption {
                    type = T.raw;
                    default = null;
                  };
                }) (builtins.attrNames a)
              );
            };
            val = a: {
              options.v = gm.mkOption {
                type = T.raw;
                default = builtins.attrNames a;
              };
            };
            mods = [
              (a@{ ... }: decl a)
              (a@{ ... }: val a)
            ];
            # a positioned evaluation serves `name` to the module whose header names it
            named =
              a@{ name, ... }:
              {
                options.n = gm.mkOption {
                  type = T.raw;
                  default = builtins.attrNames a;
                };
              };
            root = (gm.evalModuleTree { } mods).config;
            sub =
              (gm.evalModuleTree { } [
                {
                  options.s = gm.mkOption {
                    type = T.attrsOf (T.submodule (mods ++ [ named ]));
                    default = { };
                  };
                  config.s.x = { };
                }
              ]).config.s.x;
            dk =
              c:
              map (n: builtins.substring 2 (-1) n) (
                builtins.filter (n: builtins.substring 0 2 n == "d_") (builtins.attrNames c)
              );
          in
          dk root ++ root.v ++ dk sub ++ sub.v ++ sub.n;
      in
      {
        expr = builtins.attrNames (
          builtins.listToAttrs (
            map (k: {
              name = k;
              value = null;
            }) (keysOf genMerge ++ keysOf (genMergeWithLib nixpkgsLib))
          )
        );
        expected = genMergeCore.baseArgNames;
      };
    test-reserved-specialArgs-are-served-as-nixpkgs-serves =
      let
        keys = [
          "config"
          "options"
          "prefix"
          "argand"
        ];
        shapes =
          mk: k:
          let
            decl = {
              options.sel = mk {
                type = gmT.raw;
                default = 0;
              };
            };
            reader = args: {
              options.sel = mk {
                type = gmT.raw;
                default = args.${k}.tag or "LOST";
              };
            };
          in
          {
            closed = [ decl ];
            importsAttrs = [ { imports = [ decl ]; } ];
            fnNoRead = [ (_: decl) ];
            fnReader = [ reader ];
            importsReader = [ { imports = [ reader ]; } ];
            mixedReader = [
              { options.other = mk { default = 0; }; }
              reader
            ];
          };
        try =
          e:
          let
            r = builtins.tryEval (builtins.deepSeq e e);
          in
          if r.success then r.value else "REFUSED";
        table =
          mk: door:
          builtins.listToAttrs (
            map (k: {
              name = k;
              value = builtins.mapAttrs (_: ms: try (door ms { ${k}.tag = "CALLER"; })) (shapes mk k);
            }) keys
          );
        nested =
          ev: mkOpt: type: ms: sa:
          (ev {
            modules = [
              { options.t = mkOpt { type = type ms sa; }; }
              { t = { }; }
            ];
          }).config.t.sel;
        npSub =
          ms: sa:
          nixpkgsLib.types.submoduleWith {
            modules = ms;
            specialArgs = sa;
          };
        genSub = ms: sa: (gmT.submodule ms).withArgs sa;
        root =
          mk: ev: ms: sa:
          (ev {
            modules = ms;
            specialArgs = sa;
          }).config.sel;
        npDoors = {
          evalModules = table nixpkgsLib.mkOption (root nixpkgsLib.mkOption nixpkgsLib.evalModules);
          submoduleWith = table nixpkgsLib.mkOption (nested nixpkgsLib.evalModules nixpkgsLib.mkOption npSub);
        };
      in
      {
        expr = {
          evalModuleTree = table genMerge.mkOption (root genMerge.mkOption evalRequest);
          declaredOptions = table genMerge.mkOption (
            ms: sa: (genMerge.declaredOptions { specialArgs = sa; } ms).sel.default
          );
          withArgs = table genMerge.mkOption (nested evalRequest genMerge.mkOption genSub);
          withArgsInNixpkgs = table genMerge.mkOption (
            nested nixpkgsLib.evalModules nixpkgsLib.mkOption genSub
          );
        };
        expected = {
          evalModuleTree = npDoors.evalModules;
          declaredOptions = npDoors.evalModules;
          withArgs = npDoors.submoduleWith;
          withArgsInNixpkgs = npDoors.submoduleWith;
        };
      };
    test-submodule-name-caller-specialArgs-wins = subNameEdge (_: {
      specialArgs.name = "caller";
    }) { v.x.a = "caller"; };
    test-submodule-name-caller-specialArgs-wins-over-no-definitions = subNameEdge (e: {
      specialArgs.name = "caller";
      types = [ e.T ];
      defs = [ ];
    }) { v.a = "caller"; };
    test-submodule-name-is-a-config-value = subNameEdge (e: {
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
  };
}
