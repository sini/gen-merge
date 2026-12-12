# THE ENGINE'S `lib` IS AN INSTANTIATION PARAMETER (owner-ruled), as nixpkgs'
# `lib/modules.nix` is `{ lib }:`. gen-merge built with a `lib` hands it to every module of every
# evaluation it makes, nested ones included; built with none (`genMerge`), it hands none.
#
# Each cell reads ONE expression on both engines: `expr` is gen-merge instantiated with nixpkgs' `lib`,
# `expected` is nixpkgs' own `lib.evalModules`, whose instance is that same `lib`. The reads name which
# `lib` arrived (`tag`), so a cell tells the instance's from a caller's from gen's own.
{
  genMerge,
  genMergeWithLib,
  genTypes,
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

  # ── THE NO-LIB RESIDUAL (ADR-0039 rule (1)) ────────────────────────────────────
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

  # ── A NESTED EVALUATION IS SERVED ITS TYPE'S INSTANCE (ADR-0039, the instantiation parameter) ──────────
  # A gen `submodule` built over one instance and evaluated inside another instance's evaluation serves its
  # modules its OWN instance's `lib`, as nixpkgs' `submoduleWith` evaluates through its own `evalModules`;
  # redeclared, the last declaration's in module order serves every declaration's modules. Each cell reads one
  # shape on both engines: `gen` is gen-merge built over each marked instance, `twin` is that instance's own
  # nixpkgs module system. A discriminating cell also pins its literal (`*-anchor`), so a collapsed instance
  # (every marker one value) cannot pass as agreement. `R` is a refusal (`tryEval`).
  nested =
    let
      inst = m: N.extend (_: _: { marker = m; });
      I = {
        A = inst "A";
        B = inst "B";
        C = inst "C";
        N = N;
      };
      engines = {
        gen = builtins.mapAttrs (_: l: genMergeWithLib l) I;
        twin = I;
      };
      read =
        v:
        let
          r = builtins.tryEval (builtins.deepSeq v v);
        in
        if r.success then r.value else "R";
      hostEval =
        E: mods:
        if E ? evalModuleTree then E.evalModuleTree { } mods else E.evalModules { modules = mods; };
      leaf = x: { lib, ... }: {
        options."from${x}" = lib.mkOption {
          type = lib.types.str;
          default = tag lib;
        };
      };
      decl = Es: x: { lib, ... }: {
        options.h = lib.mkOption { type = Es.${x}.types.submodule (leaf x); };
      };
      # one option `h` declared once per instance in `order`, under host `host`: config and docs
      witness =
        Es: host: order:
        let
          ev = hostEval Es.${host} (map (decl Es) order ++ [ { config.h = { }; } ]);
          sub = ev.options.h.type.getSubOptions [ "h" ];
          names = map (x: "from${x}") order;
        in
        {
          config = read (
            builtins.listToAttrs (
              map (n: {
                name = n;
                value = ev.config.h.${n};
              }) names
            )
          );
          docs = read (
            builtins.listToAttrs (
              map (n: {
                name = n;
                value = sub.${n}.default;
              }) names
            )
          );
        };
      # depth 2: an outer X submodule whose module declares an inner Y submodule
      depth2 =
        Es: x: y:
        let
          ev = hostEval Es.A [
            (
              { lib, ... }:
              {
                options.h = lib.mkOption {
                  type = Es.${x}.types.submodule (
                    { lib, ... }:
                    {
                      options.outer = lib.mkOption {
                        type = lib.types.str;
                        default = tag lib;
                      };
                      options.inner = lib.mkOption {
                        type = Es.${y}.types.submodule (leaf y);
                        default = { };
                      };
                    }
                  );
                };
              }
            )
            { config.h = { }; }
          ];
        in
        read {
          outer = ev.config.h.outer;
          inner = ev.config.h.inner."from${y}";
        };
      # one option `h` of type `t` under host A
      one =
        Es: t:
        read
          (hostEval Es.A [
            ({ lib, ... }: { options.h = lib.mkOption { type = t; }; })
            { config.h = { }; }
          ]).config.h;
      # routes inside a B submodule's own modules: `extendModules` (iii), `moduleType` (b), its docs off the
      # served record (`dsv`), and the record's rebuild over its own module set (`recarry`, nixpkgs'
      # `substSubModules`)
      fromKeys =
        s:
        builtins.concatStringsSep "," (
          builtins.filter (n: builtins.substring 0 4 n == "from") (builtins.attrNames s)
        );
      routes =
        Es:
        let
          stock = !(Es.A ? evalModuleTree);
          ev = hostEval Es.A [
            (
              { lib, ... }:
              {
                options.h = lib.mkOption {
                  type = Es.B.types.submodule (
                    {
                      lib,
                      extendModules,
                      moduleType,
                      ...
                    }:
                    {
                      options.fromB = lib.mkOption {
                        type = lib.types.str;
                        default = tag lib;
                      };
                      options.ext = lib.mkOption {
                        type = lib.types.str;
                        default = (extendModules { modules = [ (leaf "E") ]; }).config.fromE;
                      };
                      options.mt = lib.mkOption {
                        type = moduleType;
                        default = { };
                      };
                      options.rc = lib.mkOption {
                        type =
                          if stock then
                            moduleType.substSubModules moduleType.getSubModules
                          else
                            moduleType.recarry { moduleSet = moduleType.carries.moduleSet; };
                        default = { };
                      };
                    }
                  );
                };
              }
            )
            { config.h = { }; }
          ];
        in
        read {
          inherit (ev.config.h) fromB ext;
          mt = ev.config.h.mt.fromB;
          rc = ev.config.h.rc.fromB;
        };
      # `moduleType` declared once or twice (the union of the record with itself doubles its module set, so no
      # declaration states a default and each read names the `lib` a declaring module saw by the key it declares)
      moduleTypeUnion =
        Es: twice:
        let
          ev = hostEval Es.A [
            (
              { lib, ... }:
              {
                options.h = lib.mkOption {
                  type = Es.B.types.submodule (
                    [
                      (
                        {
                          lib,
                          moduleType,
                          options,
                          ...
                        }:
                        {
                          options."from${tag lib}" = lib.mkOption { type = lib.types.str; };
                          config."from${tag lib}" = "v";
                          options.mt = lib.mkOption { type = moduleType; };
                          config.mt = { };
                          options.dsv = lib.mkOption { type = lib.types.str; };
                          config.dsv = fromKeys (options.mt.type.getSubOptions [ "x" ]);
                        }
                      )
                    ]
                    ++ (
                      if twice then
                        [ ({ lib, moduleType, ... }: { options.mt = lib.mkOption { type = moduleType; }; }) ]
                      else
                        [ ]
                    )
                  );
                };
              }
            )
            { config.h = { }; }
          ];
          sub = ev.options.h.type.getSubOptions [ "h" ];
        in
        read {
          config = fromKeys ev.config.h.mt;
          docsServed = ev.config.h.dsv;
          docsHost = fromKeys (
            sub.mt.type.getSubOptions [
              "h"
              "mt"
            ]
          );
        };
      # a declaration resolving only in a staged pass (it reads `options`), its key named by the `lib` it saw
      staged =
        Es:
        one Es (
          Es.B.types.submodule [
            ({ lib, ... }: {
              options.a = lib.mkOption {
                type = lib.types.str;
                default = "a";
              };
            })
            (
              { lib, options, ... }:
              {
                options."k${tag lib}" = lib.mkOption {
                  type = options.a.type;
                  default = tag lib;
                };
              }
            )
          ]
        );
      # an evaluation's own `_module` leaf typed with a B submodule: nixpkgs serves the HOST's `lib` there,
      # its own `_module` declaration (built on the host instance) being the option's last
      moduleLeaf =
        Es:
        read
          (hostEval Es.A [
            {
              options._module = Es.A.mkOption {
                type = Es.B.types.submodule (
                  { lib, ... }:
                  {
                    options.who = lib.mkOption {
                      type = lib.types.str;
                      default = tag lib;
                    };
                  }
                );
              };
            }
            (
              { config, ... }:
              {
                options.out = Es.A.mkOption {
                  type = Es.A.types.raw;
                  default = config._module.who;
                };
              }
            )
          ]).config.out;
      # a redeclaration stating the SAME specialArgs key on both declarations, which nixpkgs refuses and gen
      # serves: outside the ruled population, so it keeps the host's `lib` (its value before this read)
      sameArgs =
        Es: order:
        let
          saLeaf = x: { lib, kw, ... }: {
            options."from${x}" = lib.mkOption {
              type = lib.types.str;
              default = tag lib + "/" + kw;
            };
          };
          ev = hostEval Es.C (
            map (x: { lib, ... }: {
              options.h = lib.mkOption { type = (Es.${x}.types.submodule (saLeaf x)).withArgs { kw = "same"; }; };
            }) order
            ++ [ { config.h = { }; } ]
          );
        in
        read (
          builtins.listToAttrs (
            map (x: {
              name = "from${x}";
              value = ev.config.h."from${x}";
            }) order
          )
        );
      gen = engines.gen;
      twin = engines.twin;
      Gnull = genMergeWithLib null;
      GB = gen.B;
      orders2 = [
        [
          "A"
          "B"
        ]
        [
          "B"
          "A"
        ]
      ];
      orders3 = [
        [
          "A"
          "B"
          "C"
        ]
        [
          "A"
          "C"
          "B"
        ]
        [
          "B"
          "A"
          "C"
        ]
        [
          "B"
          "C"
          "A"
        ]
        [
          "C"
          "A"
          "B"
        ]
        [
          "C"
          "B"
          "A"
        ]
      ];
      oname = o: builtins.concatStringsSep "" o;
    in
    {
      inherit
        gen
        twin
        witness
        depth2
        one
        routes
        moduleTypeUnion
        staged
        moduleLeaf
        sameArgs
        Gnull
        GB
        orders2
        orders3
        oname
        leaf
        read
        hostEval
        ;
    };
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
    # delivered on both engines. A refusal reads "refused".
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
  flake.tests.lib-instantiation-nested =
    let
      inherit (nested)
        gen
        twin
        witness
        depth2
        one
        routes
        moduleTypeUnion
        staged
        moduleLeaf
        sameArgs
        Gnull
        GB
        orders2
        orders3
        oname
        leaf
        read
        hostEval
        ;
      both = f: {
        expr = f gen;
        expected = f twin;
      };
      byOrder =
        host: orders:
        builtins.listToAttrs (
          map (o: {
            name = "test-redeclared-host-${host}-order-${oname o}-is-the-twins";
            value = both (Es: witness Es host o);
          }) orders
        );
    in
    {
      # one foreign declaration, under host A and under an independent host C (C1, C1c)
      test-a-foreign-submodule-reads-its-type-instance = both (Es: witness Es "A" [ "B" ]);
      test-a-foreign-submodule-under-an-independent-host-reads-its-type-instance = both (
        Es: witness Es "C" [ "B" ]
      );
      # the same instance on both sides moves nothing (C12)
      test-an-unmixed-submodule-reads-its-one-instance = both (Es: witness Es "A" [ "A" ]);
      test-an-unmarked-unmixed-submodule-reads-its-one-instance = both (Es: witness Es "N" [ "N" ]);
      # under containers (C4) and in the value stratum (C5)
      test-a-foreign-submodule-under-containers-reads-its-type-instance = both (Es: {
        attrsOf =
          read
            (hostEval Es.A [
              ({ lib, ... }: {
                options.h = lib.mkOption { type = Es.B.types.attrsOf (Es.B.types.submodule (leaf "B")); };
              })
              { config.h.k = { }; }
            ]).config.h;
        listOf =
          read
            (hostEval Es.A [
              ({ lib, ... }: {
                options.h = lib.mkOption { type = Es.B.types.listOf (Es.B.types.submodule (leaf "B")); };
              })
              { config.h = [ { } ]; }
            ]).config.h;
        nullOr = one Es (Es.B.types.nullOr (Es.B.types.submodule (leaf "B")));
      });
      test-a-foreign-submodule-reads-its-type-instance-in-the-value-stratum = both (
        Es:
        one Es (
          Es.B.types.submodule [
            { options.weft = Es.B.mkOption { type = Es.B.types.str; }; }
            ({ lib, ... }: { config.weft = tag lib; })
          ]
        )
      );
      # depth 2 (C6, C6b)
      test-a-nested-submodule-at-depth-two-reads-each-type-instance = both (Es: depth2 Es "B" "C");
      test-a-nested-submodule-at-depth-two-over-one-instance = both (Es: depth2 Es "B" "B");
      # an evaluation's own `.type`, built on B and served under A (C7)
      test-an-evaluation-type-reads-its-building-instance = both (
        Es:
        one Es (
          if Es.B ? evalModuleTree then
            (Es.B.evalModuleTree { } [ (leaf "B") ]).type
          else
            (Es.B.evalModules { modules = [ (leaf "B") ]; }).type
        )
      );
      # a submodule's own `lib` argument outranks its type's instance (C9)
      test-a-submodule-own-lib-argument-outranks-its-type-instance = both (
        Es:
        one Es (
          if Es.B ? evalModuleTree then
            (Es.B.types.submodule (leaf "B")).withArgs { lib = twin.C; }
          else
            Es.B.types.submoduleWith {
              modules = [ (leaf "B") ];
              specialArgs.lib = Es.C;
            }
        )
      );
      # routes inside the child: `extendModules`, `moduleType`, `recarry` (C13, C14, C14b's rebuild)
      test-a-foreign-submodule-routes-keep-its-type-instance = both routes;
      # `moduleType` once and redeclared (its union), config and docs, the docs read off the served record too
      test-a-module-type-reads-its-type-instance-in-config-and-docs = both (Es: moduleTypeUnion Es false);
      test-a-redeclared-module-type-reads-its-type-instance-in-config-and-docs = both (
        Es: moduleTypeUnion Es true
      );
      # a declaration resolving only in a staged pass (C16)
      test-a-staged-declaration-reads-its-type-instance = both staged;
      # an evaluation's own `_module` leaf serves the host's `lib` (C15): its own `_module` declaration is last
      test-a-module-leaf-reads-the-host-instance = both moduleLeaf;
      # anchors: the literal each discriminating reading takes, so one collapsed instance cannot agree
      test-the-nested-instance-anchors = {
        expr = {
          single = witness gen "A" [ "B" ];
          independent =
            (witness gen "C" [
              "A"
              "B"
            ]).config;
          depth2 = depth2 gen "B" "C";
          routes = routes gen;
          union = moduleTypeUnion gen true;
          staged = staged gen;
          moduleLeaf = moduleLeaf gen;
        };
        expected = {
          single = {
            config.fromB = "B";
            docs.fromB = "B";
          };
          independent = {
            fromA = "B";
            fromB = "B";
          };
          depth2 = {
            outer = "B";
            inner = "C";
          };
          routes = {
            fromB = "B";
            ext = "B";
            mt = "B";
            rc = "B";
          };
          union = {
            config = "fromB";
            docsServed = "fromB";
            docsHost = "fromB";
          };
          staged = {
            a = "a";
            kB = "B";
          };
          moduleLeaf = "A";
        };
      };

      # ── gen-only cells: no nixpkgs twin, so each pins its value ──
      # an engine built with no `lib` serves a lib-given type's instance (C2); a no-lib type keeps the host's (C3)
      test-a-no-lib-host-serves-a-lib-given-type-instance = {
        expr =
          read
            (hostEval genMerge [
              { options.h = genMerge.mkOption { type = GB.types.submodule (leaf "B"); }; }
              { config.h = { }; }
            ]).config.h;
        expected.fromB = "B";
      };
      test-a-no-lib-type-keeps-the-host-instance = {
        expr = one gen (
          genMerge.types.submodule (
            { lib, ... }: {
              options.fromB = lib.mkOption {
                type = lib.types.str;
                default = tag lib;
              };
            }
          )
        );
        expected.fromB = "A";
      };
      # type equality does not move: two instances' `submodule` over one module set are one type (C17)
      test-two-instances-submodule-over-one-module-set-are-one-type = {
        expr =
          let
            # one module value: two lambdas written apart are two module sets
            m = leaf "B";
          in
          [
            (genTypes.typeEq (gen.A.types.submodule m) (GB.types.submodule m))
            (genTypes.typeEq (GB.types.submodule m) (gen.A.types.submodule m))
          ];
        expected = [
          true
          true
        ];
      };
      # gen's own constructors with no nixpkgs twin keep the host's `lib` (F1, Artemis 01M9KMWYWE): the read
      # reaches the ordinary `submodule` producer only
      test-gen-only-constructors-keep-the-host-instance = {
        expr = {
          submodule = one gen (GB.types.submodule (leaf "B"));
          refusing = one gen (GB.refusingSubmodule null [ "config" ] (leaf "B"));
          partial = (one gen (GB.partialSubmodule (leaf "B"))).fromB.content;
        };
        expected = {
          submodule.fromB = "B";
          refusing.fromB = "A";
          partial = "A";
        };
      };
      # a redeclaration stating the same specialArgs key, which nixpkgs refuses, keeps the host's `lib` (P1)
      test-a-redeclaration-stating-one-specialargs-key-twice-keeps-the-host-instance = {
        expr = [
          (sameArgs gen [
            "A"
            "B"
          ])
          (sameArgs gen [
            "B"
            "A"
          ])
        ];
        expected = [
          {
            fromA = "C/same";
            fromB = "C/same";
          }
          {
            fromA = "C/same";
            fromB = "C/same";
          }
        ];
      };
      # a null instance's type: a module reading no `lib` is served, a caller's `lib` is served, and a `lib`
      # read with neither is refused (by name: `tests-error-nested-instance.nix`), as nixpkgs refuses a null
      # instance (C19, ADR-0039's null-instance refusal)
      test-a-null-instance-type-is-lazy-in-its-lib = {
        expr = {
          # a function module, so the evaluation builds its argument set: a reader forcing the instance would refuse here
          quiet = one gen (
            Gnull.types.submodule (
              { ... }: {
                options.q = Gnull.mkOption {
                  type = Gnull.types.str;
                  default = "served";
                };
              }
            )
          );
          override = one gen ((Gnull.types.submodule (leaf "B")).withArgs { lib = twin.C; });
          reads = one gen (Gnull.types.submodule (leaf "B"));
          # a child module's `_module.args.lib` is a FALLBACK below the instance, not an override: a stated null
          # instance still refuses the value-stratum read (Artemis 01M9KT4FQM)
          moduleArgsOnly = one gen (
            Gnull.types.submodule [
              { options.weft = Gnull.mkOption { type = Gnull.types.str; }; }
              ({ lib, ... }: { config.weft = tag lib; })
              { config._module.args.lib = twin.C; }
            ]
          );
          # an ABSENT instance (a type from the engine built with none, under that engine) falls back to it
          absentFallback =
            read
              (hostEval genMerge [
                {
                  options.h = genMerge.mkOption {
                    type = genMerge.types.submodule [
                      { options.weft = genMerge.mkOption { type = genMerge.types.str; }; }
                      ({ lib, ... }: { config.weft = tag lib; })
                      { config._module.args.lib = twin.C; }
                    ];
                  };
                }
                { config.h = { }; }
              ]).config.h;
        };
        expected = {
          quiet.q = "served";
          override.fromB = "C";
          reads = "R";
          moduleArgsOnly = "R";
          absentFallback.weft = "C";
        };
      };
      # a stock host `submodule` whose module reads `lib` keeps nixpkgs' own `lib` on both gen engines (C18,
      # rule (2) guards: nixpkgs' module system evaluates it, and only a lifted host could move them)
      test-a-stock-host-submodule-keeps-its-own-lib = {
        expr =
          let
            libHost = N.types.submodule (
              { lib, ... }:
              {
                options.who = N.mkOption {
                  type = N.types.str;
                  default = lib.__marker or "NIXPKGS-LIB";
                };
              }
            );
            plainHost = N.types.submodule {
              options.who = N.mkOption {
                type = N.types.str;
                default = "PLAIN";
              };
            };
            on =
              E: t:
              (E.evalModuleTree { } [
                { options.h = E.mkOption { type = t; }; }
                { config.h = { }; }
              ]).config.h.who;
          in
          [
            (on genMerge libHost)
            (on (genMergeWithLib (N.extend (_: _: { __marker = "GEN-ENGINE-LIB"; }))) libHost)
            (on genMerge plainHost)
          ];
        expected = [
          "NIXPKGS-LIB"
          "NIXPKGS-LIB"
          "PLAIN"
        ];
      };
      # the instance is no door key (C11)
      test-the-instance-is-no-evaluation-option = {
        expr = (builtins.tryEval (gen.A.evalModuleTree { instance = twin.B; } [ ])).success;
        expected = false;
      };
    }
    // byOrder "A" (orders2 ++ orders3)
    // byOrder "C" orders2;
}
