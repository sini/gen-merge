# A VIEW FOLD PUBLISHES EACH MODULE'S `_module.args` AS THE PUSHED-DOWN CONFIG HOLDS IT. A staged view fold serves
# a declaration the arguments the modules define, read off each module's `_module` slice (`moduleArgs` in the view
# fold's record, `lib/modules.nix`): mkMerge joins two parts, mkForce and mkIf wrap the slice, a shorthand module and
# a structured one beside `meta` are their own configs. The declaration here is GEN-typed (`gm.mkOption`) and its
# record reads the argument, which is the shape that reaches the view fold's arguments; a nixpkgs-typed declaration is
# served through the knot and never reads them. Each cell is one request on the replacement bar's bridge
# (`modules-sh-lib.nix`), its value against nixpkgs' own `evalModules` on the nixpkgs-typed twin.
# RED on a slice that drops the left part of a merge join (`merge-left`: the argument is unserved), drops mkForce's
# wrap (`mkforce`: the argument is defined twice), drops mkIf's (`mkif`: the same), or throws (every cell); the
# non-attrset config refuses by name (`../tests-error/view-fold-publication.nix`).
{
  modulesShLib,
  nixpkgsLib,
  genMergeWithLib,
  ...
}:
let
  N = nixpkgsLib;
  gm = genMergeWithLib modulesShLib;
  z = engine: {
    options.z = engine.mkOption {
      type = engine.types.int;
      default = 0;
    };
  };
  # the declaration whose record and default read `helper`
  p = engine: { helper, ... }: {
    options.p =
      engine.mkOption {
        type = engine.types.str;
        default = builtins.head (builtins.attrNames helper);
      }
      // N.optionalAttrs (helper != { }) { };
  };
  helperBase = {
    _module.args.helper = {
      x = "x";
      y = "y";
    };
  };
  metaDecl = {
    options.meta = N.mkOption {
      type = N.types.attrs;
      default = { };
    };
  };
  scenes = {
    merge-left = [
      {
        config = N.mkMerge [
          {
            _module.args.helper = {
              x = "x";
            };
          }
          { _module.args.other = 1; }
        ];
      }
    ];
    merge-force = [
      {
        config = N.mkMerge [
          {
            _module.args.helper = {
              x = "x";
            };
          }
          (N.mkIf true { _module.args.helper = N.mkForce { y = "y"; }; })
        ];
      }
    ];
    mkforce = [
      helperBase
      {
        config = N.mkForce {
          _module.args.helper = {
            z = "z";
          };
        };
      }
    ];
    mkif = [
      helperBase
      {
        config = N.mkIf false {
          _module.args.helper = {
            w = "w";
          };
        };
      }
    ];
    shorthand = [
      {
        imports = [ ];
        _module.args.helper = {
          x = "x";
        };
      }
    ];
    meta = [
      metaDecl
      {
        config._module.args.helper = {
          x = "x";
        };
        meta = { };
      }
    ];
  };
  read =
    ev: engine: mods:
    let
      c =
        (ev {
          modules = [
            (z engine)
            (p engine)
          ]
          ++ mods;
        }).config;
    in
    builtins.deepSeq { inherit (c) p z; } { inherit (c) p z; };
in
{
  flake.tests.view-fold-publication = builtins.mapAttrs (_: mods: {
    expr = read modulesShLib.evalModules gm mods;
    expected = read N.evalModules N mods;
  }) (N.mapAttrs' (n: N.nameValuePair "test-${n}") scenes);
}
