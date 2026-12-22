# THE STAGED WITNESSES' MODULE SETS, one fixture for both surfaces: the native cells
# (`../../tests-error/staged-nested-witness.nix`, each a named refusal) and their nixpkgs-compatible twins
# (`../staged-stock-surface.nix` and the y-csl kit), where the same set takes nixpkgs' own outcome.
# `L` is the nixpkgs-shaped lib the modules are written against, `gm` the gen-merge instance of the gen-typed ones.
{ L, gm }:
let
  inherit (L) mkOption types optionalAttrs;
  z = {
    options.z = mkOption {
      type = types.int;
      default = 0;
    };
  };
  pGen =
    { pkgs, ... }:
    {
      options.p =
        gm.mkOption {
          type = gm.types.str;
          default = "x";
        }
        // optionalAttrs pkgs.flag { description = "d"; };
    };
  pNpFlag =
    { pkgs, ... }:
    {
      options.p =
        mkOption {
          type = types.str;
          default = "x";
        }
        // optionalAttrs pkgs.flag { description = "d"; };
    };
  pNp2 =
    { pkgs, ... }:
    {
      options.p =
        mkOption {
          type = pkgs.t;
          default = "x";
        }
        // optionalAttrs (pkgs.t != null) { };
    };
  pGenT =
    { pkgs, ... }:
    {
      options.p = gm.mkOption {
        type = builtins.seq pkgs.flag gm.types.str;
        default = "x";
      };
    };
  pTgt =
    { pkgs, ... }:
    {
      options.p = mkOption {
        type = builtins.seq pkgs.flag types.str;
        default = "x";
      };
    };
  qAlias = L.mkRenamedOptionModule [ "q" ] [ "p" ];
  pkgsOfP =
    { config, ... }:
    {
      _module.args.pkgs = {
        flag = config.p == "x";
        t = types.str;
      };
    };
  pkgsOfQ =
    { config, ... }:
    {
      _module.args.pkgs = {
        flag = config.q == "x";
        t = types.str;
      };
    };
  pkgsOfZ =
    { options, ... }:
    {
      _module.args.pkgs = {
        flag = options.z.isDefined;
        t = types.str;
      };
    };
  lDecl = {
    options.L = mkOption {
      type = types.bool;
      default = false;
    };
  };
  lDefCyc =
    { config, ... }:
    {
      config.L = config.p == "x";
    };
  pReadsL =
    { config, ... }:
    {
      options.p =
        mkOption {
          type = types.str;
          default = "x";
        }
        // optionalAttrs config.L { description = "p"; };
    };
  catcher =
    { config, ... }:
    {
      options.c =
        if (builtins.tryEval config.z).success then
          {
            x = mkOption {
              type = types.int;
              default = 1;
            };
          }
        else
          { };
    };
  catcherNoTry =
    { config, ... }:
    {
      options.c =
        if config.z == 0 then
          {
            x = mkOption {
              type = types.int;
              default = 1;
            };
          }
        else
          { };
    };
  readerCg =
    { config, ... }:
    {
      options.p =
        gm.mkOption {
          type = gm.types.str;
          default = "x";
        }
        // optionalAttrs (config.c.x == 1) { description = "p"; };
    };
  sets = {
    valcyc = [
      z
      lDecl
      lDefCyc
      pReadsL
    ];
    gcyc = [
      z
      pGen
      pkgsOfP
    ];
    gcycn = [
      z
      pNpFlag
      pkgsOfP
    ];
    alcyc2 = [
      z
      pTgt
      qAlias
      pkgsOfQ
    ];
    alcyc2g = [
      z
      pGenT
      qAlias
      pkgsOfQ
    ];
    npcyc2 = [
      z
      pNp2
      (
        { config, ... }:
        {
          _module.args.pkgs = if config.p == "x" then { t = types.str; } else { t = types.str; };
        }
      )
    ];
    npdef2 = [
      z
      pNp2
      (
        { options, ... }:
        {
          _module.args.pkgs = if options.p.isDefined then { t = types.str; } else { t = types.str; };
        }
      )
    ];
    catchdeclg = [
      z
      catcher
      readerCg
    ];
    catchdeclgctl = [
      z
      catcherNoTry
      readerCg
    ];
    gcycdis = [
      z
      pGen
      {
        key = "prod";
        imports = [ pkgsOfP ];
      }
      { disabledModules = [ { key = "prod"; } ]; }
      pkgsOfZ
    ];
    alctrlg = [
      z
      pGenT
      qAlias
      pkgsOfZ
    ];
    gctrl = [
      z
      pGen
      pkgsOfZ
    ];
  };
in
sets
