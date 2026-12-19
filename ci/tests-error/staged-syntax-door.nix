# THE SYNTAX DOOR ON EVERY TREE THE DECLARATION STRATUM FOLDS. A module carrying `options` beside a key
# no module may carry is refused before any of its declarations is read, on the open stratum's guard
# fold and on the staged passes alike: the trees both read come through the module's syntax check, so a
# tree source that bypassed it would serve the bogus module's declarations and resolve. Each set is
# pinned at the root and as the interior of a `types.submoduleWith` option, through the replacement
# bar's bridge (`modulesShLib`), as `staged-nested-witness.nix` pins its sets.
{
  modulesShLib,
  ...
}:
let
  L = modulesShLib;
  inherit (L) mkOption types optionalAttrs;
  z = {
    options.z = mkOption {
      type = types.int;
      default = 0;
    };
  };
  bogusDecl = {
    options.a = mkOption {
      type = types.int;
      default = 1;
    };
    bogus = 1;
  };
  pPlain = {
    options.p = mkOption {
      type = types.str;
      default = "x";
    };
  };
  # a declaration whose WHNF reads `utils`, an argument only the staged passes serve
  pU =
    { utils, ... }:
    {
      options.p =
        mkOption {
          type = utils.t;
          default = "x";
        }
        // optionalAttrs (utils.t != null) { };
    };
  utilsDef = {
    _module.args.utils = {
      t = types.str;
    };
  };
  sets = {
    open = [
      z
      bogusDecl
      pPlain
    ];
    staged = [
      z
      pU
      utilsDef
      bogusDecl
    ];
  };
  refused = {
    type = "ThrownError";
    msg = "^gen-merge: module `.*' has an unsupported attribute `bogus'.*";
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
  flake.testsError.staged-syntax-door = builtins.listToAttrs (
    builtins.concatMap (n: [
      {
        name = "test-${n}-refuses-at-the-root";
        value = {
          expr = root sets.${n};
          expectedError = refused;
        };
      }
      {
        name = "test-${n}-refuses-nested";
        value = {
          expr = nested sets.${n};
          expectedError = refused;
        };
      }
    ]) (builtins.attrNames sets)
  );
}
