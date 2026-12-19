# THE STAGED WITNESSES AT A NESTED POSITION. Each staged refusal below is pinned twice over one module set:
# once as a root evaluation and once as the interior of a `types.submoduleWith` option, through the
# replacement bar's bridge (`modulesShLib`, nixpkgs' `lib` with `evalModules` replaced by the engine), so the
# nested evaluation is the engine's own, at a non-empty prefix. A change confined to nested evaluations (the
# staged passes skipped below the root, say) is green on every root cell and red here.
{
  genMerge,
  modulesShLib,
  ...
}:
let
  L = modulesShLib;
  inherit (L) mkOption types optionalAttrs;
  gm = genMerge;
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
  configRead = {
    type = "ThrownError";
    msg = "^gen-merge: a module read `config' while its own declarations were being folded, and the declaration stratum does not consume the value stratum's output.*";
  };
  pkgsRead = {
    type = "ThrownError";
    msg = "^gen-merge: a module read the module argument `pkgs' while its own declarations were being folded.*";
  };
  isDefinedRead = {
    type = "ThrownError";
    msg = "^gen-merge: a gen option record does not answer `isDefined'.*";
  };
  expected = {
    valcyc = configRead;
    gcyc = configRead;
    gcycn = configRead;
    alcyc2 = configRead;
    alcyc2g = configRead;
    npcyc2 = configRead;
    npdef2 = pkgsRead;
    catchdeclg = configRead;
    catchdeclgctl = configRead;
    gcycdis = isDefinedRead;
    alctrlg = isDefinedRead;
    gctrl = isDefinedRead;
  };
  read = c: builtins.deepSeq { inherit (c) p z; } null;
  root = mods: read (L.evalModules { modules = mods; }).config;
  nested =
    mods:
    read
      (L.evalModules {
        modules = [
          {
            options.sub = mkOption {
              type = types.submoduleWith { modules = mods; };
              default = { };
            };
          }
        ];
      }).config.sub;
in
{
  flake.testsError.staged-nested-witness = builtins.listToAttrs (
    builtins.concatMap (n: [
      {
        name = "test-${n}-refuses-at-the-root";
        value = {
          expr = root sets.${n};
          expectedError = expected.${n};
        };
      }
      {
        name = "test-${n}-refuses-nested";
        value = {
          expr = nested sets.${n};
          expectedError = expected.${n};
        };
      }
    ]) (builtins.attrNames sets)
  );
}
