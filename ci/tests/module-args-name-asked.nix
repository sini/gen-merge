# `name` IS A `_module.args` VALUE, SERVED TO THE MODULE THAT NAMES IT. nixpkgs' `applyModuleArgs` hands a
# module its base arguments (`lib`, `options`, `specialArgs`, `_class`, `_prefix`, `config`, and the
# caller's `specialArgs`) plus the formals its header names. So a submodule's `@`-binder, bare lambda or
# functor holds no `name` unless the header names it.
#
# Each cell is one program read on nixpkgs (`expected`) and on gen (`expr`), in a submodule, under
# `attrsOf` and `listOf`, and as a definition, at the value, a declared option's default, and a declared
# option's key (which the declaration stratum reads). The `named` and `special` rows are the controls:
# a header that names `name`, and a caller's `specialArgs.name`, keep it.
#
# RED: `name` back in the base argument sets reds every `unnamed` row and no control.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  N = nixpkgsLib;
  engines = {
    np = {
      L = N;
      ev = modules: N.evalModules { inherit modules; };
      sub = specialArgs: modules: N.types.submoduleWith { inherit modules specialArgs; };
    };
    gen = {
      L = genMerge;
      ev = genMerge.evalModuleTree { };
      sub = args: modules: (genMerge.types.submodule modules).withArgs args;
    };
  };

  observe = a: {
    hasName = a ? name;
    name = a.name or "ABSENT";
    keys = builtins.filter (k: k != "lib") (builtins.attrNames a);
  };

  unnamed = {
    binder = k: ({ ... }@a: k a);
    bare = k: (a: k a);
    config-binder = k: ({ config, ... }@a: k a);
    module-args-binder = k: ({ marg, ... }@a: k a);
    functor = k: {
      __functionArgs = { };
      __functor = _: a: k a;
    };
  };
  named = {
    name-binder = k: ({ name, ... }@a: k a);
    defaulted-name-binder =
      k:
      (
        {
          name ? "d",
          ...
        }@a:
        k a
      );
    functor-naming-name = k: {
      __functionArgs.name = false;
      __functor = _: a: k a;
    };
  };

  strata = {
    value =
      E: header:
      header (a: {
        config.r = observe a;
      });
    default =
      E: header:
      header (a: {
        options.r = E.L.mkOption {
          type = E.L.types.raw;
          default = observe a;
        };
      });
    key =
      E: header:
      header (a: {
        options."k_${a.name or "ABSENT"}" = E.L.mkOption { default = 1; };
      });
  };

  places =
    E: stratum: specialArgs: header:
    let
      module = strata.${stratum} E header;
      base = [
        { config._module.args.marg = 7; }
      ]
      ++ (
        if stratum == "value" then [ { options.r = E.L.mkOption { type = E.L.types.raw; }; } ] else [ ]
      );
      read = c: if stratum == "key" then builtins.attrNames (removeAttrs c [ "_module" ]) else c.r;
      ofType = E.sub specialArgs (base ++ [ module ]);
      at =
        type: definition:
        (E.ev [
          { options.s = E.L.mkOption { inherit type; }; }
          { config.s = definition; }
        ]).config.s;
    in
    {
      submodule = read (at ofType { });
      attrsOf = read (at (E.L.types.attrsOf ofType) { k = { }; }).k;
      listOf = read (builtins.head (at (E.L.types.listOf ofType) [ { } ]));
    }
    // (
      # a functor record as a DEFINITION of a submodule is not applied by gen; that is not this cell's
      if builtins.isAttrs (header (_: { })) then
        { }
      else
        { definition = read (at (E.sub specialArgs base) module); }
    );

  cellsOf =
    prefix: specialArgs: strataNames: headers:
    builtins.listToAttrs (
      builtins.concatMap (
        stratum:
        map (header: {
          name = "test-${prefix}-${header}-${stratum}";
          value = {
            expr = places engines.gen stratum specialArgs headers.${header};
            expected = places engines.np stratum specialArgs headers.${header};
          };
        }) (builtins.attrNames headers)
      ) strataNames
    );
in
{
  flake.tests.module-args-name-asked =
    cellsOf "unnamed" { } [ "value" "default" "key" ] unnamed
    // cellsOf "named" { } [ "value" "default" ] named
    // cellsOf "special" { name = "caller"; } [ "value" "default" "key" ] { inherit (unnamed) binder; };
}
