# A CALLER'S `config` IS WHERE A MISSING MODULE ARGUMENT IS LOOKED UP (ADR-0039's base-argument
# inlet). nixpkgs' `applyModuleArgs` resolves a formal as `args.${name} or config._module.args.${name}`
# with `config` bound from the argument set, so `specialArgs.config` moves the lookup off the
# evaluation's own arguments at every plane: a config value, an option key and an `imports` target.
#
# Each cell is one request read on three engines: `expected` is nixpkgs' own `lib.evalModules`; `expr`
# is gen-merge's `evalModuleTree` (`gen`) and the replacement bar's bridge (`bridge`).
{
  genMerge,
  modulesShLib,
  nixpkgsLib,
  ...
}:
let
  N = nixpkgsLib;
  engines = {
    np = {
      ev = N.evalModules;
      L = N;
      sub =
        mods: args:
        N.types.submoduleWith {
          modules = mods;
          specialArgs = args;
        };
    };
    gen = {
      ev = r: genMerge.evalModuleTree (removeAttrs r [ "modules" ]) r.modules;
      L = genMerge;
      sub = mods: args: (genMerge.types.submodule mods).withArgs args;
    };
    bridge = {
      ev = modulesShLib.evalModules;
      L = modulesShLib;
      sub =
        mods: args:
        modulesShLib.types.submoduleWith {
          modules = mods;
          specialArgs = args;
        };
    };
  };
  names = builtins.attrNames;
  # `lib` under a caller config, read on one engine (the `lib` cells below)
  libProbe =
    E:
    let
      ev = specialArgs: modules: (E.ev { inherit specialArgs modules; }).config;
      own.config._module.args.lib.marker = "OWNLIB";
      cfgHas.config._module.args.lib.marker = "CFGLIB";
      cfgLacks.config._module.args = { };
      val = { lib, ... }: { options.x = E.L.mkOption { default = lib.marker or "INSTANCE"; }; };
      decl = { lib, ... }: { options.${lib.marker or "INSTANCE"} = E.L.mkOption { default = 1; }; };
      try =
        v:
        let
          r = builtins.tryEval (builtins.deepSeq v v);
        in
        if r.success then r.value else "REFUSED";
    in
    {
      valueLacksOwn =
        try
          (ev cfgLacks [
            own
            val
          ]).x;
      valueHas = try (ev cfgHas [ val ]).x;
      declHas = try (builtins.attrNames (ev cfgHas [ decl ]));
    };

  cells =
    E:
    let
      opt = E.L.mkOption { };
      argsOf = a: { config._module.args = a; };
      reader = { arg, ... }: { options.x = E.L.mkOption { default = arg; }; };
      top =
        specialArgs: mods:
        (E.ev {
          inherit specialArgs;
          modules = mods;
        }).config;
      # a child given `sa` of its parent's argument set, as Den's guarded forwards give it
      nestedIn =
        wrap: def: parent: sa: mods:
        (E.ev {
          modules = [
            parent
            (
              { config, ... }@args:
              {
                options.o = E.L.mkOption { type = wrap (E.sub mods (sa args)); };
                config.o = def;
              }
            )
          ];
        }).config.o;
      nested = nestedIn (t: t) { };
      parentConfig = a: { inherit (a) config; };
      outer = argsOf { arg = "OUTER"; };
      own = argsOf { arg = "OWN"; };
      # the engine's own argument is a function or a type, which no cell can print
      callers = v: if builtins.isString v then v else "ENGINE";
      caller = a: { config._module.args = a; };
      keyed = { arg, ... }: { options.${arg} = opt; };
      importer = { arg, ... }: {
        imports = [ { options.${arg} = opt; } ];
      };
      named = { name, ... }: { options.x = E.L.mkOption { default = name; }; };
    in
    {
      nested = (nested outer parentConfig [ reader ]).x;
      nestedBothDefine =
        (nested outer parentConfig [
          own
          reader
        ]).x;
      nestedExplicit =
        (nested outer (a: parentConfig a // { arg = "EXPLICIT"; }) [
          own
          reader
        ]).x;
      nestedNoConfig =
        (nested outer (_: { other = 1; }) [
          own
          reader
        ]).x;
      top = (top (caller { arg = "CALLER"; }) [ reader ]).x;
      topBothDefine =
        (top (caller { arg = "CALLER"; }) [
          own
          reader
        ]).x;
      topExplicit =
        (top (caller { arg = "CALLER"; } // { arg = "EXPLICIT"; }) [
          own
          reader
        ]).x;
      topNoConfig =
        (top { other = 1; } [
          own
          reader
        ]).x;
      # the refusal's boundary: a caller config lacking the argument refuses only a read nothing else
      # explicit supplies; a `specialArgs` value, and an unread formal, take no refusal
      lackingExplicit =
        (top (caller { } // { arg = "EXPLICIT"; }) [
          own
          reader
        ]).x;
      lackingUnread =
        (top (caller { }) [
          own
          ({ arg, ... }: { options.x = E.L.mkOption { default = 1; }; })
        ]).x;
      lackingNameExplicit = (nested { } (a: parentConfig a // { name = "EXPLICIT"; }) [ named ]).x;
      functor =
        (top (caller { arg = "CALLER"; }) [
          own
          {
            __functor = _: reader;
            __functionArgs.arg = false;
          }
        ]).x;

      # the two arguments nixpkgs' own internal module defines are looked up there too
      extendModules =
        (top (caller { extendModules = "CALLER"; }) [
          ({ extendModules, ... }: { options.x = E.L.mkOption { default = callers extendModules; }; })
        ]).x;
      moduleType =
        (top (caller { moduleType = "CALLER"; }) [
          ({ moduleType, ... }: { options.x = E.L.mkOption { default = callers moduleType; }; })
        ]).x;
      # the parent's own `extendModules`: what it extends is the parent
      extendModulesParent =
        (nested { options.mark = E.L.mkOption { default = "PARENT"; }; } parentConfig [
          ({ extendModules, ... }: {
            options.x = E.L.mkOption { default = (extendModules { }).config.mark or "CHILD"; };
          })
        ]).x;
      # an extension that adds `config` moves the lookup, and one that adds nothing keeps it
      extendAddsConfig =
        (
          (E.ev {
            modules = [
              own
              reader
            ];
          }).extendModules
            { specialArgs = caller { arg = "CALLER"; }; }
        ).config.x;
      extendKeepsConfig =
        (
          (E.ev {
            specialArgs = caller { arg = "CALLER"; };
            modules = [
              own
              reader
            ];
          }).extendModules
            { }
        ).config.x;

      # a submodule's `name` is `_module.args.name` in nixpkgs, so it is looked up there too
      name = (nested (argsOf { name = "PARENT"; }) parentConfig [ named ]).x;
      nameAttrsOf =
        (nestedIn E.L.types.attrsOf { k = { }; } (argsOf { name = "PARENT"; }) parentConfig [ named ]).k.x;
      nameExplicit =
        (nested (argsOf { name = "PARENT"; }) (a: parentConfig a // { name = "EXPLICIT"; }) [ named ]).x;
      nameNoConfig = (nested { } (_: { other = 1; }) [ named ]).x;

      # the declaration plane: an option key and an `imports` target
      declKey = names (top (caller { arg = "k"; }) [ keyed ]);
      declKeyBothDefine = names (
        top (caller { arg = "k"; }) [
          (argsOf { arg = "own"; })
          keyed
        ]
      );
      declKeyExplicit = names (top (caller { arg = "k"; } // { arg = "explicit"; }) [ keyed ]);
      declKeyNested = names (nested (argsOf { arg = "k"; }) parentConfig [ keyed ]);
      declKeyName = names (
        nested (argsOf { name = "k"; }) parentConfig [
          ({ name, ... }: { options.${name} = opt; })
        ]
      );
      declImports = names (top (caller { arg = "k"; }) [ importer ]);
      # an option declared over `options`, which takes the guard's staged passes
      declStaged = names (
        top (caller { arg = "k"; }) [
          (argsOf { arg = "own"; })
          { options.base = opt; }
          (
            { options, arg, ... }:
            {
              options.staged = if options ? base then E.L.mkOption { description = arg; } else opt;
              options.${arg} = opt;
            }
          )
        ]
      );

      # a formal no module reads forces neither the argument nor the caller's `config`
      unreadArg =
        (top (caller { arg = throw "forced"; }) [
          ({ arg, ... }: { options.x = E.L.mkOption { default = 1; }; })
        ]).x;
      unreadConfig =
        (top { config = throw "forced"; } [
          ({ arg, ... }: { options.x = E.L.mkOption { default = 1; }; })
        ]).x;
      unreadParentArg =
        (nested (argsOf { arg = throw "forced"; }) parentConfig [
          ({ arg, ... }: { options.x = E.L.mkOption { default = 1; }; })
        ]).x;
    };

  expected = cells engines.np;
  column =
    engine:
    builtins.listToAttrs (
      map (cell: {
        name = "test-${engine}-${cell}";
        value = {
          expr = (cells engines.${engine}).${cell};
          expected = expected.${cell};
        };
      }) (names expected)
    );
in
{
  # A caller's `config` without `_module`, or lacking the argument: nixpkgs aborts with an evaluation error
  # `tryEval` does not catch (`tests-error/eval-and-submodules.nix`); gen refuses by name, catchably, a
  # step up the parity-defect rule's severity ladder.
  flake.tests.specialargs-config-lookup =
    column "gen"
    // column "bridge"
    // {
      # `lib` is nixpkgs' base argument, never looked up in a caller's config. On the lib-less engine it
      # keeps main's route under one: the evaluation's own `_module.args.lib` serves a config value, and
      # a caller config's `lib` is not read (refused, as with no caller config). The bridge, built with
      # nixpkgs' `lib`, serves its instance's `lib` as nixpkgs serves its own.
      test-lib-a-caller-config-lacking-it-serves-the-evaluation-s-own = {
        expr = {
          gen = (libProbe engines.gen).valueLacksOwn;
          bridge = (libProbe engines.bridge).valueLacksOwn;
        };
        expected = {
          gen = "OWNLIB";
          bridge = (libProbe engines.np).valueLacksOwn;
        };
      };
      test-lib-a-caller-config-defining-it-is-not-read = {
        expr = {
          gen = { inherit (libProbe engines.gen) valueHas declHas; };
          bridge = { inherit (libProbe engines.bridge) valueHas declHas; };
        };
        expected = {
          gen = {
            valueHas = "REFUSED";
            declHas = "REFUSED";
          };
          bridge = { inherit (libProbe engines.np) valueHas declHas; };
        };
      };
      test-gen-a-caller-config-without-module-or-the-argument-is-refused-catchably = {
        expr =
          map
            (
              specialArgs:
              (builtins.tryEval
                (engines.gen.ev {
                  inherit specialArgs;
                  modules = [ ({ arg, ... }: { options.x = genMerge.mkOption { default = arg; }; }) ];
                }).config.x
              ).success
            )
            [
              { config = { }; }
              { config._module.args = { }; }
            ];
        expected = [
          false
          false
        ];
      };
    };
}
