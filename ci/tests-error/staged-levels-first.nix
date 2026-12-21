# The refusing twins of `../tests/staged-levels-first.nix`: nodes the guard's spine leaves unresolved that neither a
# resolution level serves nor the staged passes admit, so each keeps its refusal while the passes are consulted only
# after the levels. `admitted = true` (every node admitted) reds the two gen-typed cells below; the rest are decided by
# pass 0 or the levels and hold under both seeds named there.
{
  modulesShLib,
  genMergeWithLib,
  ...
}:
let
  L = modulesShLib;
  gm = genMergeWithLib modulesShLib;
  configRead = "^gen-merge: a module read `config' while its own declarations were being folded.*";
  argRead =
    a:
    "^gen-merge: a module read the module argument `${a}' while its own declarations were being folded.*";
  refuses = msg: expr: {
    expr = builtins.deepSeq expr null;
    expectedError = {
      type = "ThrownError";
      inherit msg;
    };
  };
  ev = ms: removeAttrs (L.evalModules { modules = ms; }).config [ "_module" ];
  pkgsOn = {
    config._module.args.pkgs = {
      on = true;
    };
  };
  target = fT: {
    options.to = L.mkOption {
      type = L.types.int;
      default = 1;
    };
    options.flag = L.mkOption ({ default = true; } // fT);
  };
  n1 =
    xT:
    { config, ... }:
    {
      options =
        if config.flag then
          {
            extra = L.mkOption {
              type = xT;
              default = 3;
            };
          }
        else
          { };
    };
  # fyd76 B5: a node decided under a caught read, as a leaf and as a group
  b5 = twin: [
    {
      options.v = L.mkOption {
        type = L.types.int;
        default = 0;
      };
    }
    {
      options.a = L.mkOption {
        type = L.types.int;
        default = 0;
      };
    }
    (
      { config, ... }:
      {
        options.b =
          L.mkOption {
            type = L.types.int;
            default = 1;
          }
          // L.optionalAttrs (config.a == 0) { };
      }
    )
    (
      { config, ... }:
      {
        options.w =
          L.mkOption {
            type = L.types.int;
            default = 2;
          }
          // L.optionalAttrs (config.b == 1) { };
      }
    )
    (
      { config, ... }:
      {
        options.y =
          if (builtins.tryEval config.w).success then
            throw "late branch"
          else
            (
              if twin == "group" then
                {
                  s = gm.mkOption {
                    type = gm.types.str;
                    default = "x";
                  };
                }
              else
                gm.mkOption {
                  type = gm.types.str;
                  default = "x";
                }
            )
            // L.optionalAttrs (config.a == 0) { };
      }
    )
  ];
  tA =
    { lib, ... }:
    {
      options.to = lib.mkOption {
        type = lib.types.int;
        default = 1;
      };
      options.flag = lib.mkOption { default = true; };
    };
  n1A =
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
in
{
  flake.testsError.staged-levels-first = {
    # a gen-typed group whose presence reads `pkgs`: the passes do not admit a group
    test-a-gen-group-reading-pkgs-refuses = refuses (argRead "pkgs") (ev [
      (
        { pkgs, ... }:
        {
          options.grp = {
            a = L.mkOption { default = 1; };
          }
          // L.optionalAttrs pkgs.on {
            b = gm.mkOption {
              type = gm.types.int;
              default = 2;
            };
          };
        }
      )
      pkgsOn
    ]);
    # a gen-typed leaf whose record reads `pkgs`, defined from `config`: no pass admits it
    test-a-gen-leaf-reading-pkgs-defined-from-config-refuses = refuses configRead (ev [
      { options.flag = L.mkOption { default = true; }; }
      ({ config, ... }: { config._module.args.pkgs.on = config.flag; })
      (
        { pkgs, ... }:
        {
          options.grp = {
            a = L.mkOption { default = 1; };
            b =
              gm.mkOption {
                type = gm.types.int;
                default = 2;
              }
              // L.optionalAttrs pkgs.on { };
          };
        }
      )
    ]);
    # the key set reads an argument nothing defines
    test-a-key-set-reading-a-missing-argument-refuses = refuses (argRead "arg") (ev [
      (
        { arg, ... }:
        {
          options = if arg then { x = L.mkOption { default = 1; }; } else { };
        }
      )
    ]);
    # W4: a root key set gated on `config`, declaring a gen-typed leaf, and the gen-typed flag it reads
    test-a-config-gated-key-set-declaring-a-gen-leaf-refuses = refuses configRead (ev [
      (target { })
      (n1 gm.types.int)
    ]);
    test-a-config-gated-key-set-reading-a-gen-flag-refuses = refuses configRead (ev [
      (target { type = gm.types.bool; })
      (n1 L.types.int)
    ]);
    test-a-late-gen-leaf-decided-under-a-caught-read-refuses = refuses configRead (
      (removeAttrs
        (L.evalModules {
          modules = b5 "leaf";
          specialArgs.lib = L;
        }).config
        [ "_module" ]
      ).v
    );
    test-a-late-gen-group-decided-under-a-caught-read-refuses = refuses configRead (
      (removeAttrs
        (L.evalModules {
          modules = b5 "group";
          specialArgs.lib = L;
        }).config
        [ "_module" ]
      ).v
    );
    # a native root holding a bridge-built submodule whose interior key set reads `config`
    test-a-native-root-over-a-config-gated-interior-refuses = refuses configRead (
      (gm.evalModuleTree { } [
        {
          options.s = gm.mkOption {
            type = L.types.submodule {
              imports = [
                tA
                n1A
              ];
            };
            default = { };
          };
        }
      ]).config.s
    );
    # an extension passing `prefix`: the key set reads `config` only under a non-empty prefix
    test-an-extension-under-a-prefix-reading-config-refuses = refuses configRead (
      removeAttrs
        (
          (L.evalModules {
            modules = [
              (target { })
              (
                { _prefix, config, ... }:
                {
                  options =
                    if _prefix == [ ] then
                      { e = L.mkOption { default = 1; }; }
                    else if config.flag then
                      { e = L.mkOption { default = 1; }; }
                    else
                      { };
                }
              )
            ];
          }).extendModules
            {
              modules = [ { config.to = 4; } ];
              prefix = [ "s" ];
            }
        ).config
        [ "_module" ]
    );
  };
}
