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
  inherit (H) gmT;
in
{
  flake.tests.nixpkgs-protocol = {
    # ── THE MODULE-SET TYPES MOUNT AT nixpkgs' PARITY ────────
    # The tree-as-a-type and `submodule` against nixpkgs' own `(evalModules …).type` and
    # `submoduleWith`, over nixpkgs' leaf types (so what is read is the module-set type's crossing,
    # not the vocabulary's descriptions), each in a real `lib.evalModules`. Every cell is relational:
    # the expected side is nixpkgs' own answer over the same construction.

    # nixpkgs merges raw sub-option declarations into an option whose type is named `submodule`
    # (`mergeModules'`), reading the type's `submoduleWith` payload. Typed declaration first.
    test-a-raw-sub-option-joins-a-module-set-type =
      let
        np = nixpkgsLib.types;
        run =
          T:
          (nixpkgsLib.evalModules {
            modules = [
              { options.s = nixpkgsLib.mkOption { type = T; }; }
              {
                options.s.b = nixpkgsLib.mkOption {
                  type = np.str;
                  default = "b";
                };
              }
              { s.a = 5; }
            ];
          }).config.s;
        mods = mk: [
          {
            options.a = mk {
              type = np.int;
              default = 0;
            };
          }
        ];
      in
      {
        expr = {
          tree = run (genMerge.evalModuleTree { } (mods genMerge.mkOption)).type;
          submodule = run (gmT.submodule (mods genMerge.mkOption));
        };
        expected = {
          tree = run (nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption; }).type;
          submodule = run (np.submodule (mods nixpkgsLib.mkOption));
        };
      };
    # The tree reads every definition as a module, `submodule` reads an attribute set as config, so
    # one option declared with both is refused, in either order, in gen's evaluation and abroad, as
    # nixpkgs refuses its own pair ("conflicting shorthandOnlyDefinesConfig values"). The control:
    # two trees declared for one option union their module sets (over an option stating no `default`:
    # two copies of one option both stating it are refused, as nixpkgs' `bothHave` refuses them).
    test-a-tree-and-a-submodule-declared-for-one-option-refuse =
      let
        np = nixpkgsLib.types;
        mods = mk: T: [
          {
            options.known = mk {
              type = T.str;
              default = "k";
            };
          }
        ];
        tree = (genMerge.evalModuleTree { } (mods genMerge.mkOption gmT)).type;
        bareTree =
          (genMerge.evalModuleTree { } [ { options.known = genMerge.mkOption { type = gmT.str; }; } ]).type;
        sub = gmT.submodule (mods genMerge.mkOption gmT);
        treeN = (nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption np; }).type;
        subN = np.submodule (mods nixpkgsLib.mkOption np);
        twice =
          ev: mk: a: b:
          let
            r = builtins.tryEval (
              let
                v =
                  (ev {
                    modules = [
                      { options.x = mk { type = a; }; }
                      { options.x = mk { type = b; }; }
                      { x.known = "v"; }
                    ];
                  }).config.x;
              in
              builtins.deepSeq v v
            );
          in
          if r.success then r.value else "REFUSED";
        gen = twice evalRequest genMerge.mkOption;
        foreign = twice nixpkgsLib.evalModules nixpkgsLib.mkOption;
      in
      {
        expr = {
          gen = [
            (gen tree sub)
            (gen sub tree)
          ];
          foreign = [
            (foreign tree sub)
            (foreign sub tree)
          ];
          nixpkgs = [
            (foreign treeN subN)
            (foreign subN treeN)
          ];
          treeTwiceControl = [
            (gen bareTree bareTree)
            (foreign bareTree bareTree)
          ];
        };
        expected = {
          gen = [
            "REFUSED"
            "REFUSED"
          ];
          foreign = [
            "REFUSED"
            "REFUSED"
          ];
          nixpkgs = [
            "REFUSED"
            "REFUSED"
          ];
          treeTwiceControl = [
            { known = "v"; }
            { known = "v"; }
          ];
        };
      };
    # nixpkgs' docs (`optionAttrSetToDocList`) over an option of each type, bare and under nixpkgs'
    # containers, plain, freeform and declared in a file, read in `make-options-doc`'s own view
    # (`visible && !internal`): byte-equal to nixpkgs' docs over its own type. The full list, the four
    # `_module.*` entries nixpkgs marks internal below the root included, is equal on each entry's
    # name, visibility and type (`docsAll`); their descriptions are gen's own. `cells` keeps the
    # universe from shrinking silently.
    test-the-rendered-docs-of-a-mounted-module-set-type-equal-nixpkgs =
      let
        np = nixpkgsLib.types;
        modsOf =
          mk: shape:
          [
            {
              options.a = mk {
                type = np.int;
                default = 0;
                description = "a";
              };
            }
          ]
          ++ (if shape == "free" then [ { freeformType = np.attrsOf np.int; } ] else [ ])
          ++ (if shape == "path" then [ ./_fixtures/declares-p.nix ] else [ ]);
        args.lib = nixpkgsLib;
        sides = {
          tree = {
            gen =
              shape: (genMerge.evalModuleTree { specialArgs = args; } (modsOf genMerge.mkOption shape)).type;
            ref =
              shape:
              (nixpkgsLib.evalModules {
                modules = modsOf nixpkgsLib.mkOption shape;
                specialArgs = args;
              }).type;
          };
          submodule = {
            gen = shape: (gmT.submodule (modsOf genMerge.mkOption shape)).withArgs args;
            ref =
              shape:
              np.submoduleWith {
                modules = modsOf nixpkgsLib.mkOption shape;
                specialArgs = args;
                shorthandOnlyDefinesConfig = true;
              };
          };
        };
        containers = {
          bare = T: T;
          attrsOf = np.attrsOf;
          listOf = np.listOf;
          nullOr = np.nullOr;
        };
        docsOf =
          T:
          nixpkgsLib.optionAttrSetToDocList
            (nixpkgsLib.evalModules {
              modules = [
                {
                  options.s = nixpkgsLib.mkOption {
                    type = T;
                    description = "s";
                  };
                }
              ];
            }).options;
        docsAll =
          T:
          map (o: {
            inherit (o)
              name
              internal
              visible
              type
              ;
          }) (docsOf T);
        docs =
          T:
          map (o: {
            inherit (o)
              loc
              name
              description
              declarations
              readOnly
              type
              ;
            default = o.default or null;
          }) (builtins.filter (o: o.visible && !o.internal) (docsOf T));
        cells = builtins.concatMap (
          side:
          builtins.concatMap (
            c:
            map
              (shape: {
                name = "${side}/${c}/${shape}";
                differs =
                  docs (containers.${c} (sides.${side}.gen shape))
                  != docs (containers.${c} (sides.${side}.ref shape));
                differsAll =
                  docsAll (containers.${c} (sides.${side}.gen shape))
                  != docsAll (containers.${c} (sides.${side}.ref shape));
              })
              [
                "plain"
                "free"
                "path"
              ]
          ) (builtins.attrNames containers)
        ) (builtins.attrNames sides);
      in
      {
        expr = {
          differ = map (c: c.name) (builtins.filter (c: c.differs) cells);
          differAll = map (c: c.name) (builtins.filter (c: c.differsAll) cells);
          cells = builtins.length cells;
        };
        expected = {
          differ = [ ];
          differAll = [ ];
          cells = 24;
        };
      };
    # A freeform module-set type crosses its freeform datum: nixpkgs' "open submodule of …"
    # description and `_freeformOptions` beside the declared sub-options. The `_module` sub-options
    # are set aside here: the docs cell above compares them.
    test-a-freeform-module-set-type-crosses-its-freeform-type =
      let
        np = nixpkgsLib.types;
        mods = mk: [
          {
            options.a = mk {
              type = np.int;
              default = 0;
            };
          }
          { freeformType = np.attrsOf np.int; }
        ];
        read = T: {
          inherit (T) description;
          subOptions = builtins.filter (k: k != "_module") (builtins.attrNames (T.getSubOptions [ "s" ]));
          nestedTypes = builtins.attrNames T.nestedTypes;
        };
      in
      {
        expr = {
          tree = read (genMerge.evalModuleTree { } (mods genMerge.mkOption)).type;
          submodule = read (gmT.submodule (mods genMerge.mkOption));
        };
        expected = {
          tree = read (nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption; }).type;
          submodule = read (np.submodule (mods nixpkgsLib.mkOption));
        };
      };
    # A gen type inside a nixpkgs reader of `merge.v2`, under nixpkgs'
    # `lib.evalModules`, gives the all-nixpkgs composition's value. Each reader (`either`, `oneOf`,
    # `addCheck` and `coercedTo` in an `either`, `nullOr` in an `either`, the option itself, a
    # `listOf`) holds the gen member and, on the expected side, its nixpkgs twin, over the definition
    # sets that member is read with. `int` over `"s"` is the planted pointwise violation: under v2
    # nixpkgs reads only the `headError`, so a headError without the pointwise check serves `"s"`.
    test-a-gen-type-in-a-nixpkgs-v2-reader-gives-nixpkgs-value =
      let
        np = nixpkgsLib.types;
        tag =
          T: n: p:
          T.mkOptionType {
            name = n;
            check = p;
            merge = _: _: n;
          };
        family = T: {
          eitherIS = T.either (tag T "mI" builtins.isInt) (tag T "mS" builtins.isString);
          nullInt = T.nullOr T.int;
          oneOfIS = T.oneOf [
            (tag T "mI" builtins.isInt)
            (tag T "mS" builtins.isString)
          ];
          attrsInt = T.attrsOf T.int;
          int = T.int;
        };
        all = tag np "mAll" (_: true);
        readers = {
          eitherFirst = m: np.either m all;
          oneOfFirst =
            m:
            np.oneOf [
              m
              np.bool
              all
            ];
          nullOrInEither = m: np.either (np.nullOr m) all;
          addCheckInEither = m: np.either (np.addCheck m (_: true)) all;
          coercedFinalInEither = m: np.either (np.coercedTo np.float toString m) all;
          topLevel = m: m;
          listElem = m: np.listOf m;
        };
        sets = {
          mixedIS = [
            1
            "s"
          ];
          mixedNull = [
            null
            5
          ];
          homInt = [
            1
            1
          ];
          bad = [ "s" ];
          attrsMixed = [
            { a = 1; }
            { a = "s"; }
          ];
        };
        pairs = {
          eitherIS = [
            "mixedIS"
            "homInt"
          ];
          oneOfIS = [ "mixedIS" ];
          nullInt = [
            "mixedNull"
            "homInt"
          ];
          attrsInt = [ "attrsMixed" ];
          int = [ "bad" ];
        };
        run =
          ty: d:
          let
            v =
              (nixpkgsLib.evalModules {
                modules = [ { options.x = nixpkgsLib.mkOption { type = ty; }; } ] ++ map (v: { x = v; }) d;
              }).config.x;
            r = builtins.tryEval (builtins.deepSeq v v);
          in
          if r.success then r.value else "REFUSED";
        census =
          F:
          builtins.mapAttrs (
            r: reader:
            builtins.mapAttrs (
              m: ss:
              nixpkgsLib.genAttrs ss (
                s: run (reader (F.${m})) (if r == "listElem" then [ sets.${s} ] else sets.${s})
              )
            ) pairs
          ) readers;
      in
      {
        expr = census (family gmT);
        expected = census (family np);
      };
    # Its live control: the census reads nixpkgs' later member, its refusal and the gen member's own
    # value, so the cell above is not all one answer.
    test-control-the-v2-reader-census-reads-distinct-answers = {
      expr =
        let
          np = nixpkgsLib.types;
          all = np.mkOptionType {
            name = "mAll";
            check = _: true;
            merge = _: _: "mAll";
          };
          read =
            ty: d:
            let
              r = builtins.tryEval (
                (nixpkgsLib.evalModules {
                  modules = [ { options.x = nixpkgsLib.mkOption { type = ty; }; } ] ++ map (v: { x = v; }) d;
                }).config.x
              );
            in
            if r.success then r.value else "REFUSED";
        in
        {
          later = read (np.either (gmT.either gmT.int gmT.str) all) [
            1
            "s"
          ];
          own = read (np.either (gmT.either gmT.int gmT.str) all) [
            1
            1
          ];
          refused = read gmT.int [ "s" ];
          nullBeside = read (np.either (gmT.nullOr gmT.int) all) [
            null
            5
          ];
        };
      expected = {
        later = "mAll";
        own = 1;
        refused = "REFUSED";
        nullBeside = "mAll";
      };
    };
    # A type publishing a head judgement answers nixpkgs' v2 protocol: a `merge.v2` beside the
    # callable fold, and a `check` stating it is the coherent one, without which nixpkgs'
    # `checkV2MergeCoherence` refuses every mount. A type stating none publishes the bare fold, as
    # nixpkgs' leaves and plain containers do.
    test-an-exported-type-answers-merge-v2-with-a-coherent-check = {
      expr =
        builtins.mapAttrs
          (_: t: {
            v2 = t.merge ? v2;
            coherent = t.check.isV2MergeCoherent or false;
          })
          {
            inherit (gmT) int str;
            either = gmT.either gmT.int gmT.str;
            nullOr = gmT.nullOr gmT.int;
            attrsOf = gmT.attrsOf gmT.int;
          };
      expected = {
        int = {
          v2 = false;
          coherent = true;
        };
        str = {
          v2 = false;
          coherent = true;
        };
        either = {
          v2 = true;
          coherent = true;
        };
        nullOr = {
          v2 = true;
          coherent = true;
        };
        attrsOf = {
          v2 = false;
          coherent = true;
        };
      };
    };
    # An ad-hoc `type // { check = …; }` on a gen type that states
    # no head judgement mounts under nixpkgs' `lib.evalModules` as nixpkgs' own leaf does, which a
    # v2 `merge` would turn into nixpkgs' coherence refusal. Each row reads gen's type beside the
    # nixpkgs twin, over a definition the refinement admits and one it rejects.
    test-an-ad-hoc-check-on-a-gen-leaf-mounts-in-nixpkgs-as-nixpkgs-leaf-does =
      let
        np = nixpkgsLib.types;
        pos = v: builtins.isInt v && v > 0;
        read =
          ty: d:
          let
            v =
              (nixpkgsLib.evalModules {
                modules = [
                  { options.x = nixpkgsLib.mkOption { type = ty; }; }
                  { x = d; }
                ];
              }).config.x;
            r = builtins.tryEval (builtins.deepSeq v v);
          in
          if r.success then r.value else "REFUSED";
        rows = T: {
          intOk = read (T.int // { check = pos; }) 5;
          intBad = read (T.int // { check = pos; }) (-1);
          strOk = read (T.str // { check = v: builtins.isString v && v != ""; }) "a";
          listOk = read (T.listOf (T.int // { check = pos; })) [ 5 ];
        };
      in
      {
        expr = rows gmT;
        expected = rows np;
      };
    # A published option record reads as its path in a string, as nixpkgs' does
    # (`"${options.path.to.it}"`, nixpkgs' `__toString = _: showOption loc`).
    test-a-published-option-record-coerces-to-its-path =
      let
        np = nixpkgsLib.types;
        mods = mk: [
          {
            options.a = mk {
              type = np.int;
              default = 0;
            };
          }
        ];
        read = T: "${(T.getSubOptions [ "s" ]).a}";
      in
      {
        expr = {
          tree = read (genMerge.evalModuleTree { } (mods genMerge.mkOption)).type;
          submodule = read (gmT.submodule (mods genMerge.mkOption));
          evaluation = "${(genMerge.evalModuleTree { } (mods genMerge.mkOption)).options.a}";
        };
        expected = {
          tree = read (nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption; }).type;
          submodule = read (np.submodule (mods nixpkgsLib.mkOption));
          evaluation = "${(nixpkgsLib.evalModules { modules = mods nixpkgsLib.mkOption; }).options.a}";
        };
      };
  };
}
