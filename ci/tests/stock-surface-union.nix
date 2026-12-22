# THE NATIVE SURFACE AND THE STOCK SURFACE MEETING, on sets both serve.
#  - One option declared by a native nesting type (a gen evaluation's `.type`, a gen `types.submodule`) and by a
#    stock-surface partner: the join is the partner's, in both declaration orders, under both roots, whatever the
#    partner's spelling (`lib.types.submoduleWith`, `lib.types.submodule`, `(lib.evalModules { … }).type`, all on
#    the seam). A nixpkgs partner's relation builds nixpkgs' `submoduleWith`; a stock evaluation's `.type` joins on
#    the stock surface. A pure native pair stays native, and a stock pair stays stock. The module sets nixpkgs
#    aborts on are process cells (`../tests-process-stock-cells.nix`); the native refusals are
#    `../tests-error/stock-surface-union.nix`.
#  - The join keeps the partner's `specialArgs`, the authored module order in each declaration order, and refuses a
#    conflicting `shorthandOnlyDefinesConfig` where nixpkgs reads it.
#  - A gen `listOf` of a native submodule beside a nixpkgs `listOf` of a nixpkgs submodule serves in both orders.
#  - A warm start across the two surfaces falls back cold with its stated reason, and equals the cold value.
{
  genMergeWithLib,
  modulesShLib,
  ...
}:
let
  L = modulesShLib;
  gm = genMergeWithLib modulesShLib;
  tA =
    { lib, ... }:
    {
      options.to = lib.mkOption {
        type = lib.types.int;
        default = 1;
      };
      options.flag = lib.mkOption { default = true; };
    };
  tB =
    { lib, ... }:
    {
      options.b = lib.mkOption { default = 2; };
    };
  tagM =
    { tag, lib, ... }:
    {
      options.t = lib.mkOption { default = tag; };
    };
  lDecl =
    { lib, ... }:
    {
      options.l = lib.mkOption {
        type = lib.types.listOf lib.types.str;
        default = [ ];
      };
    };
  natEval = (gm.evalModuleTree { } [ tA ]).type;
  natSub = gm.types.submodule { imports = [ tA ]; };
  # whose surface the joined type is on: a nixpkgs record (no gen relation) or a gen record built on the stock surface
  stockJoin = t: !(t ? typeMergeRel) || (t.nests.__stockSurface or false);
  pairs = {
    evaluation-submoduleWith = {
      native = natEval;
      stock = L.types.submoduleWith { modules = [ ]; };
    };
    evaluation-evalModules-type = {
      native = natEval;
      stock = (L.evalModules { modules = [ ]; }).type;
    };
    submodule-submodule = {
      native = natSub;
      stock = L.types.submodule { };
    };
    submodule-submoduleWith-shorthand = {
      native = natSub;
      stock = L.types.submoduleWith {
        modules = [ ];
        shorthandOnlyDefinesConfig = true;
      };
    };
  };
  # pure native pairs: the join stays native
  nativePairs = {
    evaluation-evaluation = {
      native = natEval;
      stock = (gm.evalModuleTree { } [ tB ]).type;
    };
    submodule-submodule = {
      native = natSub;
      stock = gm.types.submodule { imports = [ tB ]; };
    };
  };
  # nonempty partners, each contributing one element of `l`: the join's module order shows in the list
  orderPairs = {
    evaluation-submoduleWith = {
      native =
        (gm.evalModuleTree { } [
          lDecl
          { config.l = [ "native" ]; }
        ]).type;
      stock = L.types.submoduleWith { modules = [ { config.l = [ "foreign" ]; } ]; };
    };
    evaluation-evalModules-type = {
      native =
        (gm.evalModuleTree { } [
          lDecl
          { config.l = [ "native" ]; }
        ]).type;
      stock = (L.evalModules { modules = [ { config.l = [ "foreign" ]; } ]; }).type;
    };
    submodule-submoduleWith-shorthand = {
      native = gm.types.submodule {
        imports = [
          lDecl
          { config.l = [ "native" ]; }
        ];
      };
      stock = L.types.submoduleWith {
        modules = [ { config.l = [ "foreign" ]; } ];
        shorthandOnlyDefinesConfig = true;
      };
    };
  };
  # the order each join builds, as nixpkgs' twin builds it (measured against nixpkgs' own engine)
  orderExpected = {
    evaluation-submoduleWith = {
      native-first = [
        "def"
        "foreign"
        "native"
      ];
      stock-first = [
        "def"
        "native"
        "foreign"
      ];
    };
    evaluation-evalModules-type = orderExpected.evaluation-submoduleWith;
    submodule-submoduleWith-shorthand = {
      native-first = [
        "native"
        "foreign"
        "def"
      ];
      stock-first = [
        "native"
        "foreign"
        "def"
      ];
    };
  };
  saPairs = {
    evaluation-submoduleWith = {
      native = natEval;
      stock = L.types.submoduleWith {
        modules = [ tagM ];
        specialArgs.tag = "T";
      };
    };
    submodule-submoduleWith-shorthand = {
      native = natSub;
      stock = L.types.submoduleWith {
        modules = [ tagM ];
        specialArgs.tag = "T";
        shorthandOnlyDefinesConfig = true;
      };
    };
  };
  mismatched = {
    evaluation-submodule = {
      native = natEval;
      stock = L.types.submodule { };
    };
    submodule-submoduleWith = {
      native = natSub;
      stock = L.types.submoduleWith { modules = [ ]; };
    };
  };
  libOf = {
    native = gm;
    stock = L;
  };
  evalAt = r: ms: if r == "native" then gm.evalModuleTree { } ms else L.evalModules { modules = ms; };
  union =
    ps: p: r: nativeFirst: extra:
    let
      nd = {
        options.s = libOf.${r}.mkOption {
          type = ps.${p}.native;
          default = { };
        };
      };
      sd = {
        options.s = libOf.${r}.mkOption { type = ps.${p}.stock; };
      };
    in
    evalAt r (
      (
        if nativeFirst then
          [
            nd
            sd
          ]
        else
          [
            sd
            nd
          ]
      )
      ++ extra
    );
  each =
    ps: f:
    builtins.listToAttrs (
      builtins.concatMap (
        p:
        builtins.concatMap
          (
            r:
            map (nf: f p r nf) [
              true
              false
            ]
          )
          [
            "native"
            "stock"
          ]
      ) (builtins.attrNames ps)
    );
  orderName = nf: if nf then "native-first" else "stock-first";
  tC =
    { config, lib, ... }:
    {
      options.to = lib.mkOption {
        type = lib.types.int;
        default = 1;
      };
      options.c = lib.mkOption {
        type = lib.types.int;
        default = config.to + 10;
      };
    };
  d = {
    config.to = 2;
  };
  pick = r: {
    inherit (r.warmDecision) mode reason;
    inherit (r.config) c;
  };
  natDoor = o: ms: gm.evalModuleTree o ms;
  seamDoor = o: ms: L.evalModules (o // { modules = ms; });
  warmOn =
    door: prior:
    pick (
      door
        {
          warmFrom = prior { } [ tC ];
          editedModules = [ d ];
        }
        [
          tC
          d
        ]
    );
  otherSurface = "warmFrom was evaluated on the other surface (warm refused)";
in
{
  flake.tests.stock-surface-union =
    each pairs (
      p: r: nf: {
        name = "test-${p}-${orderName nf}-under-the-${r}-root-is-the-partner-join-and-serves";
        value = {
          expr =
            let
              e = union pairs p r nf [ { s.to = 7; } ];
            in
            {
              stock = stockJoin e.options.s.type;
              inherit (e.config.s) to flag;
            };
          expected = {
            stock = true;
            to = 7;
            flag = true;
          };
        };
      }
    )
    // each nativePairs (
      p: r: nf: {
        name = "test-native-${p}-${orderName nf}-under-the-${r}-root-stays-native";
        value = {
          expr =
            let
              e = union nativePairs p r nf [ { s.to = 7; } ];
            in
            {
              stock = stockJoin e.options.s.type;
              inherit (e.config.s) to b;
            };
          expected = {
            stock = false;
            to = 7;
            b = 2;
          };
        };
      }
    )
    // each orderPairs (
      p: r: nf: {
        name = "test-${p}-${orderName nf}-under-the-${r}-root-keeps-the-authored-order";
        value = {
          expr = (union orderPairs p r nf [ { s.l = [ "def" ]; } ]).config.s.l;
          expected = orderExpected.${p}.${orderName nf};
        };
      }
    )
    // each saPairs (
      p: r: nf: {
        name = "test-${p}-${orderName nf}-under-the-${r}-root-keeps-the-stock-partner-specialArgs";
        value = {
          expr =
            let
              e = union saPairs p r nf [ ];
            in
            {
              inherit (e.config.s) t;
              args = builtins.attrNames e.options.s.type.functor.payload.specialArgs;
            };
          expected = {
            t = "T";
            args = [ "tag" ];
          };
        };
      }
    )
    // each mismatched (
      p: r: nf: {
        name = "test-${p}-${orderName nf}-under-the-${r}-root-refuses-conflicting-shorthand";
        value = {
          expr =
            (builtins.tryEval (
              builtins.deepSeq (builtins.removeAttrs (union mismatched p r nf [ ]).config.s [ "_module" ]) null
            )).success;
          expected = false;
        };
      }
    )
    // builtins.listToAttrs (
      builtins.concatMap
        (r: [
          {
            name = "test-a-gen-listOf-native-submodule-beside-a-nixpkgs-listOf-under-the-${r}-root-serves-native-first";
            value = {
              expr =
                map (x: builtins.removeAttrs x [ "_module" ])
                  (evalAt r [
                    {
                      options.s = libOf.${r}.mkOption {
                        type = gm.types.listOf natSub;
                        default = [ ];
                      };
                    }
                    { options.s = libOf.${r}.mkOption { type = L.types.listOf (L.types.submodule { }); }; }
                    { s = [ { to = 7; } ]; }
                  ]).config.s;
              expected = [
                {
                  to = 7;
                  flag = true;
                }
              ];
            };
          }
          {
            name = "test-a-gen-listOf-native-submodule-beside-a-nixpkgs-listOf-under-the-${r}-root-serves-stock-first";
            value = {
              expr =
                map (x: builtins.removeAttrs x [ "_module" ])
                  (evalAt r [
                    { options.s = libOf.${r}.mkOption { type = L.types.listOf (L.types.submodule { }); }; }
                    {
                      options.s = libOf.${r}.mkOption {
                        type = gm.types.listOf natSub;
                        default = [ ];
                      };
                    }
                    { s = [ { to = 7; } ]; }
                  ]).config.s;
              expected = [
                {
                  to = 7;
                  flag = true;
                }
              ];
            };
          }
          {
            name = "test-a-stock-evaluation-type-joined-with-a-stock-submoduleWith-under-the-${r}-root-stays-stock";
            value = {
              expr =
                let
                  e = evalAt r [
                    {
                      options.s = libOf.${r}.mkOption {
                        type = (L.evalModules { modules = [ tA ]; }).type;
                        default = { };
                      };
                    }
                    {
                      options.s = libOf.${r}.mkOption { type = L.types.submoduleWith { modules = [ ]; }; };
                    }
                    { s.to = 7; }
                  ];
                in
                {
                  stock = stockJoin e.options.s.type;
                  inherit (e.config.s) to;
                };
              expected = {
                stock = true;
                to = 7;
              };
            };
          }
        ])
        [
          "native"
          "stock"
        ]
    )
    // {
      test-warm-native-door-native-prior-is-warm = {
        expr = warmOn natDoor natDoor;
        expected = {
          mode = "warm";
          reason = null;
          c = 12;
        };
      };
      test-warm-seam-door-seam-prior-is-warm = {
        expr = warmOn seamDoor seamDoor;
        expected = {
          mode = "warm";
          reason = null;
          c = 12;
        };
      };
      test-warm-native-door-seam-prior-falls-back-cold = {
        expr = warmOn natDoor seamDoor;
        expected = {
          mode = "cold";
          reason = otherSurface;
          c = 12;
        };
      };
      test-warm-seam-door-native-prior-falls-back-cold = {
        expr = warmOn seamDoor natDoor;
        expected = {
          mode = "cold";
          reason = otherSurface;
          c = 12;
        };
      };
    };
}
