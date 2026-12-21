# HOT-PATH SPELLINGS: the module collection, declaration and merge paths spell several tests in place, where a call
# or a `let` on an expression would cost a thunk per module, definition or key (`lib/modules.nix`,
# `lib/priority.nix`). Each cell reads the value one such spelling produces, through the public door, so a spelling
# that drifts from the call it replaced reds here:
#   meeting-keys        `meetKeyOf`'s `meetOf`: a refined key's meeting, a plain key's dedup
#   imports-shapes      `importsOf`: a list, a single module, `require`, and no `imports`
#   leaf-and-group      `mergeOptionDeclTrees` / `spineFold`: a redeclared leaf, a shared group, a leaf-group clash
#   declaration-order   `reverse`: declarations and definitions in the reference's order
#   override-winner     `filterOverrides`: the lowest priority wins, ties keep every winner
#   one-definition      `filterOverrides` on one definition: its override and order kept, and the winner's value unread
#                       by the provenance record; a NaN priority's drop is pinned as a stated shortfall (ADR-0039)
#   freeform-switch     a level's key grouping in an evaluation with no freeformType (every key grouped) and in a
#                       freeform one (declared keys only): the same values either way. The switch decides cost only,
#                       and its cost is pinned by tests-process' `freeform-switch-cost`
#   config-shapes       `configOf`: a structured module, one beside `meta`, a shorthand one with `_file`/`_module`
#   definition-files    `topDefs`: each definition's file, through a module that states `_module`
#   served-formals      `callD` / `callM`: a lambda whose formals are all served, one reading `_module.args`, a
#                       defaulted formal, and a functor record stating `__functionArgs`
#   served-unforced     the served test reads no argument's value: a served `_module.args` value that throws
#   functor-args        a functor's stated `__functionArgs` values, a string and a throw, are never read
#   unserved-formal     an unserved formal still refuses
#   served-value-lazy   a served argument whose VALUE throws (`specialArgs.foo`), the module's only formal, is never
#                       forced
#   keyed-imports       the keyed level's walk: a keyed module stating `imports`, one stating `require`, one neither
#   path-keys           `nodeKeyOf` / `meetKeyOf`: keyless path modules keyed by their path, a keyed one by its `key`
#   read-only-in-place  `mergeOptionWith`: `readOnly` read in place on the path with no `apply`
#   core-unwrap         `mergeDefsRichWith`: the coreShortCircuit discharge unwraps a core value beside another def
#   verify-in-place     `mergeDefsRichWith`: the checked value, spelled in `value`'s last arm, refuses by `verify`
# A module that binds its argument set to an identifier (`_:`, `args:`) has no formals, and the served test forces
# the set itself; its refusal on a throwing `specialArgs` is on `flake.testsError.hot-path`.
# The view fold's `part` arm on a structured module's config is pinned by `view-fold-publication.nix`'s cells.
{ evalRequest, genMerge, ... }:
let
  inherit (genMerge)
    mkOption
    mkForce
    mkDefault
    mkOverride
    mkIf
    mkMerge
    mkBefore
    ;
  t = genMerge.types;
  ev = modules: evalRequest { inherit modules; };
  xs = {
    options.xs = mkOption {
      type = t.listOf t.str;
      default = [ ];
    };
  };
  oneDef = {
    options.solo = mkOption { type = t.int; };
    options.ordered = mkOption { type = t.listOf t.int; };
  };
  tryForce = v: (builtins.tryEval (builtins.deepSeq v v)).success;
in
{
  flake.tests.hot-path.test-meeting-keys = {
    expr =
      (ev [
        xs
        {
          key = "a#x";
          config.xs = [ "ax" ];
        }
        {
          key = "a#y";
          config.xs = [ "ay" ];
        }
        {
          key = "a#x";
          config.xs = [ "ax" ];
        }
        {
          key = "b";
          config.xs = [ "b" ];
        }
        {
          key = "b";
          config.xs = [ "b" ];
        }
      ]).config.xs;
    expected = [
      "b"
      "ay"
      "ax"
    ];
  };
  flake.tests.hot-path.test-imports-shapes = {
    expr =
      (ev [
        xs
        { imports = [ { config.xs = [ "listed" ]; } ]; }
        {
          imports = {
            config.xs = [ "single" ];
          };
        }
        {
          require = [ { config.xs = [ "required" ]; } ];
          imports = [ { config.xs = [ "beside" ]; } ];
        }
        { require = [ { config.xs = [ "required-only" ]; } ]; }
        { xs = [ "none" ]; }
      ]).config.xs;
    expected = [
      "required-only"
      "beside"
      "required"
      "single"
      "listed"
      "none"
    ];
  };
  flake.tests.hot-path.test-leaf-and-group = {
    expr = {
      value =
        (ev [
          {
            options.g.a = mkOption {
              type = t.listOf t.int;
              default = [ ];
            };
          }
          {
            options.g.a = mkOption { type = t.listOf t.int; };
            options.g.b = mkOption {
              type = t.int;
              default = 1;
            };
          }
          {
            options.g.c.d = mkOption {
              type = t.int;
              default = 2;
            };
          }
          {
            options.g.c.e = mkOption {
              type = t.int;
              default = 3;
            };
          }
          { g.a = [ 1 ]; }
        ]).config;
      clash =
        tryForce
          (ev [
            {
              options.g.a = mkOption {
                type = t.int;
                default = 0;
              };
            }
            {
              options.g.a.deep = mkOption {
                type = t.int;
                default = 0;
              };
            }
          ]).config;
    };
    expected = {
      clash = false;
      value = {
        g = {
          a = [ 1 ];
          b = 1;
          c = {
            d = 2;
            e = 3;
          };
        };
      };
    };
  };
  flake.tests.hot-path.test-declaration-order = {
    expr =
      let
        r = ev [
          (xs // { _file = "d1"; })
          {
            _file = "d2";
            options.xs = mkOption { type = t.listOf t.str; };
          }
          {
            _file = "c1";
            config.xs = [ "1" ];
          }
          {
            _file = "c2";
            config.xs = [ "2" ];
          }
          {
            _file = "c3";
            config.xs = [ "3" ];
          }
        ];
      in
      {
        value = r.config.xs;
        declarations = r.options.xs.declarations;
        files = r.options.xs.files;
      };
    expected = {
      declarations = [
        "d2"
        "d1"
      ];
      files = [
        "c3"
        "c2"
        "c1"
      ];
      value = [
        "3"
        "2"
        "1"
      ];
    };
  };
  flake.tests.hot-path.test-override-winner = {
    expr =
      (ev [
        xs
        {
          options.one = mkOption { type = t.int; };
          options.two = mkOption { type = t.listOf t.int; };
        }
        {
          one = mkDefault 1;
          two = mkOverride 900 [ 1 ];
          xs = [ "plain" ];
        }
        {
          one = mkForce 2;
          two = mkOverride 800 [ 2 ];
          xs = mkForce [ "forced" ];
        }
        {
          one = 3;
          two = mkOverride 800 [ 3 ];
          xs = mkDefault [ "default" ];
        }
      ]).config;
    expected = {
      one = 2;
      two = [
        3
        2
      ];
      xs = [ "forced" ];
    };
  };
  flake.tests.hot-path.test-one-definition-keeps-its-override = {
    expr = builtins.tryEval (
      (ev [
        oneDef
        { solo = mkOverride 10 3; }
      ]).config.solo
    );
    expected = {
      success = true;
      value = 3;
    };
  };
  flake.tests.hot-path.test-one-definition-keeps-its-order = {
    expr =
      let
        v =
          (ev [
            oneDef
            { ordered = mkBefore [ 1 ]; }
          ]).config.ordered;
      in
      builtins.tryEval (builtins.deepSeq v v);
    expected = {
      success = true;
      value = [ 1 ];
    };
  };
  # A STATED SHORTFALL against ADR-0039's serve half, not a guarantee. nixpkgs' override pass keeps a lone definition
  # with no comparison, so its `evalModules` serves 3 here. Gen diverges: its pass compares the priority with itself,
  # a NaN priority is not equal to itself, and the option is left with no definition. The parity repair of the
  # override pass (nixpkgs' singleton arm) flips this cell, and it must change `filterOverrides`' one-definition arm
  # as well as the general fold, or a lone definition keeps gen's semantics while several follow nixpkgs'.
  flake.tests.hot-path.test-one-definition-nan-priority-shortfall-adr0039 = {
    expr = builtins.tryEval (
      (ev [
        oneDef
        {
          solo = mkOverride (
            let
              inf = 1.0e308 * 10.0;
            in
            inf - inf
          ) 3;
        }
      ]).config.solo
    );
    expected = {
      success = false;
      value = false;
    };
  };
  # The override pass reads a definition's priority only: the provenance record's `defaulted` reads the winners, and
  # a winner whose value throws is not forced to answer it.
  flake.tests.hot-path.test-one-definition-value-unread = {
    expr =
      builtins.tryEval
        (ev [
          oneDef
          { solo = mkOverride 10 (throw "the value of a one-definition winner is read"); }
        ]).provenance.solo.defaulted;
    expected = {
      success = true;
      value = false;
    };
  };
  flake.tests.hot-path.test-freeform-switch-closed = {
    expr =
      (ev [
        {
          options.g.x = mkOption { type = t.listOf t.int; };
          options.g.y = mkOption {
            type = t.int;
            default = 0;
          };
        }
        { g.x = [ 1 ]; }
        {
          g.x = [ 2 ];
          g.y = 3;
        }
      ]).config.g;
    expected = {
      x = [
        2
        1
      ];
      y = 3;
    };
  };
  flake.tests.hot-path.test-freeform-switch-open = {
    expr =
      (ev [
        {
          freeformType = t.attrsOf t.int;
          options.g.x = mkOption { type = t.listOf t.int; };
        }
        {
          g.x = [ 1 ];
          u = 4;
        }
        {
          g.x = [ 2 ];
          v = 5;
        }
      ]).config;
    expected = {
      g.x = [
        2
        1
      ];
      u = 4;
      v = 5;
    };
  };
  flake.tests.hot-path.test-config-shapes = {
    expr =
      (ev [
        xs
        {
          options.meta = mkOption {
            type = t.attrsOf t.int;
            default = { };
          };
        }
        { config = mkIf true { xs = [ "structured" ]; }; }
        {
          options.o = mkOption {
            type = t.int;
            default = 0;
          };
          config.xs = [ "with-options" ];
        }
        {
          config.xs = [ "beside-meta" ];
          meta.m = 1;
        }
        {
          _file = "f";
          xs = [ "shorthand-file" ];
        }
        {
          _module.args.unused = 1;
          xs = [ "shorthand-module" ];
          meta.n = 2;
        }
        { xs = [ "plain" ]; }
      ]).config;
    expected = {
      meta = {
        m = 1;
        n = 2;
      };
      o = 0;
      xs = [
        "plain"
        "shorthand-module"
        "shorthand-file"
        "beside-meta"
        "with-options"
        "structured"
      ];
    };
  };
  flake.tests.hot-path.test-definition-files = {
    expr =
      let
        r = ev [
          xs
          {
            _file = "a";
            xs = [ "a" ];
          }
          {
            _file = "b";
            _module.args.unused = 1;
            xs = [ "b" ];
          }
          {
            _file = "c";
            config.xs = mkMerge [ [ "c" ] ];
          }
        ];
      in
      {
        value = r.config.xs;
        files = r.options.xs.files;
        definitions = r.options.xs.definitionsWithLocations;
      };
    expected = {
      definitions = [
        {
          file = "c";
          value = [ "c" ];
        }
        {
          file = "b";
          value = [ "b" ];
        }
        {
          file = "a";
          value = [ "a" ];
        }
      ];
      files = [
        "c"
        "b"
        "a"
      ];
      value = [
        "c"
        "b"
        "a"
      ];
    };
  };

  flake.tests.hot-path.test-served-formals = {
    expr =
      (ev [
        xs
        { _module.args.extra = "extra"; }
        ({ config, ... }: { xs = [ "served" ]; })
        ({ extra, ... }: { xs = [ extra ]; })
        (
          {
            extra ? "default",
            lib ? null,
            ...
          }:
          {
            xs = [ "defaulted-${extra}" ];
          }
        )
        {
          __functor = _: { extra, ... }: { xs = [ "functor-${extra}" ]; };
          __functionArgs = {
            extra = false;
          };
        }
      ]).config.xs;
    expected = [
      "functor-extra"
      "defaulted-extra"
      "extra"
      "served"
    ];
  };
  flake.tests.hot-path.test-served-unforced = {
    expr =
      (ev [
        xs
        { _module.args.boom = throw "boom forced"; }
        (
          { config, ... }:
          {
            options.y = mkOption {
              type = t.int;
              default = 1;
            };
          }
        )
        ({ boom, config, ... }: { xs = [ "unforced" ]; })
      ]).config;
    expected = {
      xs = [ "unforced" ];
      y = 1;
    };
  };
  flake.tests.hot-path.test-functor-args = {
    expr =
      (ev [
        xs
        {
          __functor = _: { extra, ... }: { xs = [ "string-arg" ]; };
          __functionArgs = {
            extra = "not-a-bool";
          };
        }
        {
          __functor = _: { ... }: { xs = [ "throwing-arg" ]; };
          __functionArgs = {
            config = throw "functionArgs value forced";
          };
        }
        { _module.args.extra = 1; }
      ]).config.xs;
    expected = [
      "throwing-arg"
      "string-arg"
    ];
  };
  flake.tests.hot-path.test-served-value-lazy = {
    expr =
      (evalRequest {
        specialArgs.foo = throw "served value forced";
        modules = [
          xs
          ({ foo, ... }: { xs = [ "lazy" ]; })
        ];
      }).config.xs;
    expected = [ "lazy" ];
  };
  flake.tests.hot-path.test-unserved-formal = {
    expr =
      tryForce
        (ev [
          xs
          ({ nothere, ... }: { xs = [ nothere ]; })
        ]).config.xs;
    expected = false;
  };
  flake.tests.hot-path.test-keyed-imports = {
    expr =
      (ev [
        xs
        {
          key = "k1";
          imports = [
            {
              key = "k1i";
              xs = [ "k1i" ];
              imports = [ { xs = [ "deep" ]; } ];
            }
          ];
          xs = [ "k1" ];
        }
        {
          key = "k2";
          require = [
            {
              key = "k2r";
              xs = [ "k2r" ];
            }
          ];
          xs = [ "k2" ];
        }
        {
          key = "k3";
          xs = [ "k3" ];
        }
        {
          key = "k1i";
          xs = [ "k1i" ];
        }
      ]).config.xs;
    expected = [
      "k2r"
      "k1i"
      "k3"
      "k2"
      "k1"
    ];
  };
  flake.tests.hot-path.test-path-keys = {
    expr =
      (ev [
        xs
        ./_fixtures/hot-path-a.nix
        ./_fixtures/hot-path-b.nix
        ./_fixtures/hot-path-c.nix
        ./_fixtures/hot-path-a.nix
        {
          imports = [
            ./_fixtures/hot-path-b.nix
            ./_fixtures/hot-path-c.nix
          ];
        }
      ]).config.xs;
    expected = [
      "c"
      "b"
      "a"
    ];
  };
  flake.tests.hot-path.test-read-only-in-place =
    let
      ro = {
        options.ro = mkOption {
          type = t.str;
          readOnly = true;
          default = "d";
        };
      };
    in
    {
      expr = {
        undefined = (ev [ ro ]).config.ro;
        refused =
          !tryForce
            (ev [
              ro
              { config.ro = "x"; }
            ]).config.ro;
      };
      expected = {
        undefined = "d";
        refused = true;
      };
    };
  flake.tests.hot-path.test-core-unwrap = {
    expr =
      let
        k =
          (evalRequest {
            coreShortCircuit = true;
            modules = [
              { options.k = mkOption { type = t.attrsOf t.int; }; }
              { config.k = genMerge.mkCoreValue "d" { v = 1; }; }
              { config.k.w = 2; }
            ];
          }).config.k;
        r = builtins.tryEval (builtins.deepSeq k k);
      in
      if r.success then r.value else "refused";
    expected = {
      v = 1;
      w = 2;
    };
  };
  flake.tests.hot-path.test-verify-in-place =
    let
      v = value: [
        { options.v = mkOption { type = t.int; }; }
        { config.v = value; }
      ];
    in
    {
      expr = {
        hasVerify = t.int ? verify;
        accepted = (ev (v 3)).config.v;
        refused = !tryForce (ev (v "s")).config.v;
      };
      expected = {
        hasVerify = true;
        accepted = 3;
        refused = true;
      };
    };
}
