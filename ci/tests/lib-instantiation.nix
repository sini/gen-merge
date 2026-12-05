# THE ENGINE'S `lib` IS AN INSTANTIATION PARAMETER (den-hoag-61r97, owner-ruled S4), as nixpkgs'
# `lib/modules.nix` is `{ lib }:`. gen-merge built with a `lib` hands it to every module of every
# evaluation it makes, nested ones included; built with none (`genMerge`), it hands none.
#
# Each cell reads ONE expression on both engines: `expr` is gen-merge instantiated with nixpkgs' `lib`,
# `expected` is nixpkgs' own `lib.evalModules`, whose instance is that same `lib`. The reads name which
# `lib` arrived (`tag`), so a cell tells the instance's from a caller's from gen's own.
{
  genMerge,
  genMergeWithLib,
  nixpkgsLib,
  ...
}:
let
  N = nixpkgsLib;
  G = genMergeWithLib N;
  tag =
    l:
    if l ? marker then
      l.marker
    else if l ? evalModuleTree then
      "gen"
    else if l ? evalModules then
      "instance"
    else
      "other";
  mark = m: N // { marker = m; };
  eval =
    E: r:
    if E ? evalModuleTree then
      E.evalModuleTree (removeAttrs r [ "modules" ]) r.modules
    else
      E.evalModules r;

  # den's schema-import form: options declared through the `lib` the module receives.
  schemaImport =
    { lib, ... }:
    {
      options.weft = lib.mkOption {
        type = lib.types.str;
        default = tag lib;
      };
    };
  # the same read in the value stratum, beside a closed declaration
  valueRead = E: [
    { options.weft = E.mkOption { type = E.types.str; }; }
    ({ lib, ... }: { config.weft = tag lib; })
  ];
  sub = E: mods: {
    options.s = E.mkOption {
      type = E.types.submodule mods;
      default = { };
    };
  };
  at =
    E: specialArgs: mods:
    (eval E {
      inherit specialArgs;
      class = "nixos";
      modules = mods;
    }).config;
  doors = E: {
    root = (at E { } [ schemaImport ]).weft;
    rootValue = (at E { } (valueRead E)).weft;
    submodule = (at E { } [ (sub E [ schemaImport ]) ]).s.weft;
    attrsOfSubmodule =
      (at E { } [
        {
          options.s = E.mkOption {
            type = E.types.attrsOf (E.types.submodule [ schemaImport ]);
            default = { };
          };
        }
        { s.a = { }; }
      ]).s.a.weft;
    extendModules =
      (
        (eval E {
          class = "nixos";
          modules = [ ];
        }).extendModules
          { modules = [ schemaImport ]; }
      ).config.weft;
    # nixpkgs' `evalModules` mounting the engine's `submodule`
    bridge =
      (N.evalModules {
        modules = [ (sub E [ schemaImport ]) ];
      }).config.s.weft;
  };
  # what a module reading `lib` receives, where the instance's `lib` or a caller's may be `null`
  nullRead =
    E: specialArgs:
    (at E specialArgs [
      { options.weft = E.mkOption { type = E.types.str; }; }
      ({ lib, ... }: { config.weft = if lib == null then "null" else "set"; })
    ]).weft;
  # a caller's `lib` through each inlet: it wins where nixpkgs lets it, and only there
  inlets = E: {
    specialArgsAtRoot = (at E { lib = mark "caller"; } [ schemaImport ]).weft;
    specialArgsNotInSubmodule = (at E { lib = mark "caller"; } [ (sub E [ schemaImport ]) ]).s.weft;
    moduleArgsShadowed =
      (at E { } ([ { config._module.args.lib = mark "module-args"; } ] ++ valueRead E)).weft;
    submoduleOwnArgs =
      (at E { } [
        {
          options.s = E.mkOption {
            type =
              if E ? evalModuleTree then
                (E.types.submodule [ schemaImport ]).withArgs { lib = mark "inlet"; }
              else
                E.types.submoduleWith {
                  modules = [ schemaImport ];
                  specialArgs.lib = mark "inlet";
                };
            default = { };
          };
        }
      ]).s.weft;
  };
  # `_class` and `_prefix`, as a formal and through an unlisted `@`-binder
  keys =
    E:
    let
      read =
        f:
        (at E { } [
          { options.k = E.mkOption { type = E.types.str; }; }
          f
        ]).k;
    in
    {
      classFormal = read ({ _class, ... }: { config.k = _class; });
      classUnlisted = read (
        { ... }@a:
        {
          config.k = a._class or "ABSENT";
        }
      );
      prefixFormal =
        (at E { } [ (sub E [ ({ _prefix, ... }: { options.p = E.mkOption { default = _prefix; }; }) ]) ])
        .s.p;
      prefixUnlisted =
        (at E { } [
          (sub E [
            (
              { ... }@a:
              {
                options.p = E.mkOption { default = a._prefix or "ABSENT"; };
              }
            )
          ])
        ]).s.p;
    };
  # a name only nixpkgs' `lib` carries, read through the received `lib`
  nixpkgsName =
    E:
    (at E { } [
      (sub E [
        { options.x = E.mkOption { default = "d"; }; }
        ({ lib, ... }: { config.x = lib.optionalString true "served"; })
      ])
    ]).s.x;

  # ── THE NO-LIB RESIDUAL (den-hoag-61r97, ADR-0039 rule (1)) ────────────────────────────────────
  # The 39 matrix shapes where nixpkgs serves a `lib` read and the engine built with none refuses it.
  # The readers and doors are the respec-v1 matrix probe's, ported verbatim with its key fixed to
  # `lib`, its `show.lib` as `tag` and its engine as `eval`: functor readers, root arguments `SA`,
  # submodule argument `kw`. The ids are the matrix's cell names. The list is explicit, never a
  # product over the axes: a product reaches cells that serve on both engines and are not law cells.
  residualIds = {
    "" = [
      "root_Cname"
      "root_Dname"
      "sub_C"
      "sub_Dname"
      "subW_C"
      "subW_Cname"
      "subW_D"
      "subW_Dname"
      "aos_C"
      "aos_Cname"
      "aos_Dname"
      "ext_C"
      "ext_Cname"
      "ext_Dname"
      "bridge_C"
      "bridge_Cname"
      "bridge_Dname"
      "decl_D"
    ];
    "ma:" = [
      "root_D"
      "sub_D"
      "subW_D"
      "aos_D"
      "ext_D"
      "bridge_D"
    ];
    "sa:" = [
      "sub_C"
      "sub_Cname"
      "sub_Dname"
      "subW_C"
      "subW_Cname"
      "subW_D"
      "subW_Dname"
      "aos_C"
      "aos_Cname"
      "aos_D"
      "aos_Dname"
      "bridge_C"
      "bridge_Cname"
      "bridge_D"
      "bridge_Dname"
    ];
  };
  residual = builtins.concatLists (
    builtins.attrValues (
      builtins.mapAttrs (
        inlet:
        map (
          id:
          let
            m = builtins.match "(.*)_(.*)" id;
          in
          {
            inherit inlet;
            door = builtins.elemAt m 0;
            reader = builtins.elemAt m 1;
            # `sa:` reads `sa-`, `ma:` reads `ma-`
            name = (if inlet == "" then "" else "${builtins.substring 0 2 inlet}-") + id;
          }
        )
      ) residualIds
    )
  );
  # One residual shape on engine `E`: a string naming what the read received.
  residualCell =
    E: c:
    let
      str =
        default:
        E.mkOption {
          type = E.types.str;
          inherit default;
        };
      closedDecl = {
        options.x = str "v";
      };
      fnOf = body: {
        __functor = _: body;
        __functionArgs = {
          lib = false;
        };
      };
      readers = {
        D = fnOf (a: {
          options = builtins.seq (tag a.lib) { x = str (tag a.lib); };
        });
        C = [
          closedDecl
          (fnOf (a: {
            config.x = tag a.lib;
          }))
        ];
        # a nixpkgs-only name, value stratum and declaration stratum
        Cname = [
          closedDecl
          ({ lib, ... }: { config.x = lib.optionalString true "served"; })
        ];
        Dname = (
          { lib, ... }:
          {
            options.x = str (builtins.typeOf (lib.mkEnableOption "e"));
          }
        );
      };
      asList = m: if builtins.isList m then m else [ m ];
      SA = {
        k0 = "r";
      };
      root =
        sa: mods:
        (eval E {
          specialArgs = sa;
          class = "nixos";
          modules = mods;
        }).config;
      sub = mods: {
        options.s = E.mkOption {
          type = E.types.submodule mods;
          default = { };
        };
      };
      subW = wa: mods: {
        options.s = E.mkOption {
          type =
            if E.types ? submoduleWith then
              E.types.submoduleWith {
                modules = mods;
                specialArgs = {
                  kw = "w";
                }
                // wa;
              }
            else
              (E.types.submodule mods).withArgs ({ kw = "w"; } // wa);
          default = { };
        };
      };
      aos = mods: [
        {
          options.s = E.mkOption {
            type = E.types.attrsOf (E.types.submodule mods);
            default = { };
          };
        }
        { config.s.a = { }; }
      ];
      doors = sa: wa: {
        root = mods: (root sa mods).x;
        sub = mods: (root sa [ (sub mods) ]).s.x;
        subW = mods: (root sa [ (subW wa mods) ]).s.x;
        aos = mods: (root sa (aos mods)).s.a.x;
        ext =
          mods:
          (
            (eval E {
              specialArgs = sa;
              class = "nixos";
              modules = [ ];
            }).extendModules
              { modules = mods; }
          ).config.x;
        bridge =
          mods:
          (N.evalModules {
            specialArgs = sa;
            class = "nixos";
            modules = [
              {
                options.s = N.mkOption {
                  type = E.types.submodule mods;
                  default = { };
                };
              }
            ];
          }).config.s.x;
      };
      # the declaration-only door: gen's `declaredOptions`, nixpkgs' `options.x.default`
      declOnly =
        sa: mods:
        if E ? evalModuleTree then
          (E.declaredOptions { specialArgs = sa; } mods).x.default
        else
          (E.evalModules {
            specialArgs = sa;
            modules = mods;
          }).options.x.default;
      maMod = {
        config._module.args.lib = mark "ma";
      };
      sa = if c.inlet == "sa:" then SA // { lib = mark "sa"; } else SA;
      extra = if c.inlet == "ma:" then [ maMod ] else [ ];
    in
    if c.door == "decl" then
      declOnly sa [ readers.D ]
    else
      (doors sa { }).${c.door} (extra ++ asList readers.${c.reader});
in
{
  flake.tests.lib-instantiation = {
    test-every-door-hands-the-instantiating-lib = {
      expr = doors G;
      expected = doors N;
    };
    test-a-caller-lib-wins-only-where-nixpkgs-lets-it = {
      expr = inlets G;
      expected = inlets N;
    };
    test-class-and-prefix-are-base-arguments = {
      expr = keys G;
      expected = keys N;
    };
    test-a-nixpkgs-only-name-reads-through-the-instantiating-lib = {
      expr = nixpkgsName G;
      expected = nixpkgsName N;
    };

    # ── BUILT WITH NO `lib`, NOTHING MOVES ──────────────────────────────────────────────────────
    # A caller's `_module.args.lib` still reaches a `{ lib, ... }:` module (no injected `lib`
    # shadows it), and a `lib` read with no inlet is still refused by name, catchably.
    test-with-no-lib-module-args-lib-still-serves = {
      expr =
        (at genMerge { } [
          { config._module.args.lib = N; }
          { options.x = genMerge.mkOption { type = genMerge.types.str; }; }
          ({ lib, ... }: { config.x = lib.optionalString true "served"; })
        ]).x;
      expected = "served";
    };
    # A given `null` instance `lib` is refused by name where a module reads it, as nixpkgs' module system
    # refuses a null instance (`{ lib }:`, a type error there); a caller's `specialArgs.lib = null` is
    # delivered on both engines (den-hoag-xrh86). A refusal reads "refused".
    test-a-given-null-lib-is-refused-where-read = {
      expr =
        let
          r = builtins.tryEval (nullRead (genMergeWithLib null) { });
        in
        if r.success then r.value else "refused";
      expected = "refused";
    };
    test-a-caller-null-lib-is-delivered-as-nixpkgs-delivers-it = {
      expr = nullRead G { lib = null; };
      expected = nullRead N { lib = null; };
    };
    test-with-no-lib-a-lib-read-is-still-refused = {
      expr = (builtins.tryEval (at genMerge { } [ (sub genMerge [ schemaImport ]) ]).s.weft).success;
      expected = false;
    };
    # Live control: a name nothing supplies is refused on the instantiated engine too.
    test-an-argument-nothing-supplies-is-still-refused-control = {
      expr =
        (builtins.tryEval
          (at G { } [
            { options.x = G.mkOption { type = G.types.str; }; }
            ({ noSuchArgument, ... }: { config.x = noSuchArgument; })
          ]).x
        ).success;
      expected = false;
    };
  };

  # Two cells per residual shape, over the one `residualCell`, so each is the other's live control: a
  # construction that throws for an unrelated reason reds the instance cell rather than passing the pin.
  # `test-inst-<id>` is VERIFIED PARITY: the engine built with nixpkgs' `lib` reads what nixpkgs reads.
  # `test-nolib-refuses-<id>` is an EXPECTED REFUSAL / OPEN DEFECT, not compatibility: the engine built
  # with none injects none (ADR-0039), so a read nixpkgs serves stays refused there, an open defect
  # under rule (1) until gen serves it.
  flake.tests.lib-instantiation-residual = builtins.listToAttrs (
    builtins.concatMap (c: [
      {
        name = "test-inst-${c.name}";
        value = {
          expr = residualCell G c;
          expected = residualCell N c;
        };
      }
      {
        name = "test-nolib-refuses-${c.name}";
        value = {
          expr = (builtins.tryEval (residualCell genMerge c)).success;
          expected = false;
        };
      }
    ]) residual
  );
}
