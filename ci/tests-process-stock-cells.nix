# THE STAGED WITNESSES' STOCK-ABORT TWINS — the module sets the native surface refuses by name
# (`tests-error/staged-nested-witness.nix`, `tests-error/staged-nested-pending.nix`) and nixpkgs aborts on
# (`infinite recursion encountered`), evaluated through nixpkgs' `lib.evalModules` on the seam instance
# (`modules-sh-lib.nix`, the stock surface): at the root and as the interior of a nixpkgs `types.submoduleWith`
# option. An abort is no suite verdict, so each is a process cell read by `tests-process.nix`'s `stock-abort`
# block, beside one control the stock surface serves. The sets it serves are `tests/staged-stock-surface.nix`.
#
# A file of its own, never an arm of `tests-process-cells.nix`: every arm there is one attribute of one record that
# every counted cell's process builds, so an arm added there moves every counted cell's thunks.
#
# The `stock-frame-*` cells are nixpkgs' `applyModuleArgs` frame on the stock surface, read from the trace by
# `tests-process.nix`'s `stock-frame` block: a missing formal of a file module, named by path and by its path's text,
# and of an inline one, which nixpkgs does not frame.
{
  seamSrc,
  stagedSetsSrc,
  frameModsSrc,
}:
{
  arm,
  libSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genTypesSrc,
  genAlgebraSrc,
  genMemoSrc,
  genScopeSrc,
  nixpkgsSrc,
  ...
}:
let
  prelude = import "${genPreludeSrc}/lib";
  identity = import "${genIdentitySrc}/lib";
  algebra = import "${genAlgebraSrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  m = import libSrc {
    inherit prelude;
    types = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
    memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
    scope = import "${genScopeSrc}/lib" {
      inherit
        algebra
        graph
        identity
        prelude
        ;
    };
  };
  N = import "${nixpkgsSrc}/lib";
  L = import seamSrc {
    orig = N;
    inherit
      libSrc
      genPreludeSrc
      genIdentitySrc
      genGraphSrc
      genTypesSrc
      genAlgebraSrc
      genMemoSrc
      genScopeSrc
      ;
  };
  sets = import stagedSetsSrc {
    inherit L;
    gm = m;
  };
  read = c: builtins.deepSeq { inherit (c) p z; } null;
  root = mods: read (L.evalModules { modules = mods; }).config;
  nested =
    mods:
    read
      (L.evalModules {
        modules = [
          {
            options.sub = L.mkOption {
              type = L.types.submoduleWith { modules = mods; };
              default = { };
            };
          }
        ];
      }).config.sub;
  # `staged-nested-pending`'s two aborting twins: a gen-typed `g.p` beside a resolved `g.r`
  gm = m;
  z = {
    options.z = N.mkOption {
      type = N.types.int;
      default = 0;
    };
  };
  r = N.mkOption {
    type = N.types.int;
    default = 1;
  };
  pendingRead =
    mods:
    let
      c = (L.evalModules { modules = mods; }).config;
    in
    builtins.deepSeq {
      inherit (c.g) p r;
      inherit (c) z;
    } null;
  pending = {
    # `pkgs.flag` reads `g.p`'s value
    cycle = [
      z
      (
        { pkgs, ... }:
        {
          options.g = {
            p =
              gm.mkOption {
                type = gm.types.str;
                default = "x";
              }
              // N.optionalAttrs pkgs.flag { description = "d"; };
            inherit r;
          };
        }
      )
      (
        { config, ... }:
        {
          _module.args.pkgs = {
            flag = config.g.p == "x";
            t = N.types.str;
          };
        }
      )
    ];
    # `g.p`'s record reads `L`, and `L`'s definition reads `g.p`'s value
    own-value = [
      z
      {
        options.L = N.mkOption {
          type = N.types.bool;
          default = false;
        };
      }
      ({ config, ... }: { config.L = config.g.p == "x"; })
      (
        { config, ... }:
        {
          options.g = {
            p =
              N.mkOption {
                type = N.types.str;
                default = "x";
              }
              // N.optionalAttrs config.L { description = "p"; };
            inherit r;
          };
        }
      )
    ];
  };
  # A NATIVE NESTING TYPE JOINED WITH A STOCK-SURFACE PARTNER is the partner's join, so the set nixpkgs aborts on
  # aborts here too, in both declaration orders, under the native root and the stock root, whatever the partner's
  # spelling; a gen `listOf` of the native type beside a nixpkgs `listOf` likewise. A native instance carrying the seam's
  # `lib`, as a consumer's does.
  gmL = import libSrc {
    inherit prelude;
    lib = L;
    types = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
    memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
    scope = import "${genScopeSrc}/lib" {
      inherit
        algebra
        graph
        identity
        prelude
        ;
    };
  };
  uA =
    { lib, ... }:
    {
      options.to = lib.mkOption {
        type = lib.types.int;
        default = 1;
      };
      options.flag = lib.mkOption { default = true; };
    };
  uN1 =
    { config, lib, ... }:
    {
      options =
        if config.flag then
          {
            extra = lib.mkOption {
              type = lib.types.int;
              default = 3;
            };
          }
        else
          { };
    };
  unionPairs = {
    evaluation-submoduleWith = {
      native =
        (gmL.evalModuleTree { } [
          uA
          uN1
        ]).type;
      stock = L.types.submoduleWith { modules = [ ]; };
    };
    evaluation-evalModules-type = {
      native =
        (gmL.evalModuleTree { } [
          uA
          uN1
        ]).type;
      stock = (L.evalModules { modules = [ ]; }).type;
    };
    submodule-submodule = {
      native = gmL.types.submodule {
        imports = [
          uA
          uN1
        ];
      };
      stock = L.types.submodule { };
    };
    submodule-submoduleWith-shorthand = {
      native = gmL.types.submodule {
        imports = [
          uA
          uN1
        ];
      };
      stock = L.types.submoduleWith {
        modules = [ ];
        shorthandOnlyDefinesConfig = true;
      };
    };
    listOf-listOf = {
      native = gmL.types.listOf (
        gmL.types.submodule {
          imports = [
            uA
            uN1
          ];
        }
      );
      stock = L.types.listOf (L.types.submodule { });
      def = [ { s = [ { } ]; } ];
    };
  };
  libOf = {
    native = gmL;
    stock = L;
  };
  unionCell =
    p: r: nf:
    let
      u = unionPairs.${p};
      nd = {
        options.s = libOf.${r}.mkOption {
          type = u.native;
          default = if u ? def then [ ] else { };
        };
      };
      sd = {
        options.s = libOf.${r}.mkOption { type = u.stock; };
      };
      ms =
        (
          if nf then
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
        ++ (u.def or [ ]);
      c =
        if r == "native" then
          (gmL.evalModuleTree { } ms).config
        else
          (L.evalModules { modules = ms; }).config;
    in
    builtins.deepSeq c.s null;
  frame = m: builtins.deepSeq (L.evalModules { modules = [ m ]; }).config.r null;
  aborting = [
    "valcyc"
    "gcyc"
    "gcycn"
    "alcyc2"
    "alcyc2g"
    "npcyc2"
    "npdef2"
  ];
  cells =
    builtins.listToAttrs (
      builtins.concatMap (n: [
        {
          name = "stock-abort-${n}-root";
          value = root sets.${n};
        }
        {
          name = "stock-abort-${n}-nested";
          value = nested sets.${n};
        }
      ]) aborting
    )
    // builtins.listToAttrs (
      builtins.concatMap (
        p:
        builtins.concatMap
          (
            r:
            map
              (nf: {
                name = "stock-union-${p}-${if nf then "native-first" else "stock-first"}-${r}";
                value = unionCell p r nf;
              })
              [
                true
                false
              ]
          )
          [
            "native"
            "stock"
          ]
      ) (builtins.attrNames unionPairs)
    )
    // {
      stock-abort-pending-cycle = pendingRead pending.cycle;
      stock-abort-pending-own-value = pendingRead pending.own-value;
      # the control: a set the stock surface serves, through the same reader
      stock-abort-control = root sets.gctrl;
      stock-frame-path-nope = frame (frameModsSrc + "/e-nope.nix");
      stock-frame-pathstring-nope = frame (toString frameModsSrc + "/e-nope.nix");
      stock-frame-inline-nope = frame (
        { lib, nope, ... }:
        {
          options.r = lib.mkOption { default = nope; };
        }
      );
    };
in
cells.${arm}
