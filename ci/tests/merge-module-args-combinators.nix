{
  evalRequest,
  genMerge,
  genTypes,
  ...
}:
let
  H = import ./_fixtures/merge-helpers.nix { inherit evalRequest genMerge; };
  inherit (H)
    cfg
    mkForce
    mkIf
    mkOption
    t
    ;
  inherit (genMerge) deferredModule;
in
{
  # `_module` is a CONFIG path, not a structural marker: a top-level `{ _module.args.x = y; }` in a
  # config-shorthand module must still be collected, and a downstream module reads the injected arg.
  # (Regression guard — gen-schema strict/instance emit top-level `_module.freeformType`.)
  flake.tests.moduleArgs.test-toplevel-module-shorthand = {
    expr = cfg {
      modules = [
        { options.out = mkOption { type = t.str; }; }
        { _module.args.injected = "HELLO"; }
        (
          { injected, ... }:
          {
            out = injected;
          }
        )
      ];
    };
    expected = {
      out = "HELLO";
    };
  };
  # `config._module.args` is READABLE INSIDE a module (nixpkgs parity: `config._module.args` resolves
  # in a module body; the returned `.config` stays `_module`-free). A module reads the WHOLE arg map —
  # which gen-schema's `mkInstanceType` and den's `resolvedCtxModule` rely on to enumerate entity args
  # dynamically (`config._module.args.${kind} = config` set on one side, read back on the other). The
  # RETURNED config never surfaces `_module`, so `cfg` sees only the declared surface.
  flake.tests.moduleArgs.test-module-args-readable-inside-module = {
    expr =
      (cfg {
        modules = [
          { config._module.args.host = "H"; }
          { config._module.args.user = "U"; }
          (
            { config, ... }:
            {
              options.seen = mkOption {
                type = t.attrsOf t.str;
                # less the engine's own `extendModules` and `moduleType` (nixpkgs' `internalModule`), a
                # function and a type, neither a string
                default = removeAttrs config._module.args [
                  "extendModules"
                  "moduleType"
                ];
              };
            }
          )
        ];
      }).seen;
    expected = {
      host = "H";
      user = "U";
    };
  };
  # The RETURNED config stays `_module`-free (nixpkgs strips it from `(evalModules).config`).
  flake.tests.moduleArgs.test-returned-config-has-no-module = {
    expr =
      (cfg {
        modules = [
          { config._module.args.host = "H"; }
          {
            options.out = mkOption {
              type = t.str;
              default = "o";
            };
          }
        ];
      })
        ? _module;
    expected = false;
  };
  # The accepting arms of the `_module.args` same-name refusal (`../tests-error.nix`
  # `refusal-messages`): one definition resolves, two distinct names are a union, and a priority
  # decides a same-name pair (nixpkgs' `lazyAttrsOf raw` priority-filters before `mergeOneOption`).
  flake.tests.moduleArgs.test-module-args-single-definition-resolves = {
    expr = cfg {
      modules = [
        (
          { pkgs, ... }:
          {
            options.x = mkOption { type = t.str; };
            config.x = pkgs;
          }
        )
        { config._module.args.pkgs = "a"; }
      ];
    };
    expected = {
      x = "a";
    };
  };
  flake.tests.moduleArgs.test-module-args-distinct-names-union = {
    expr = cfg {
      modules = [
        (
          { pkgs, qq, ... }:
          {
            options.x = mkOption { type = t.str; };
            config.x = pkgs + qq;
          }
        )
        { config._module.args.pkgs = "a"; }
        { config._module.args.qq = "q"; }
      ];
    };
    expected = {
      x = "aq";
    };
  };
  flake.tests.moduleArgs.test-module-args-priority-decides-a-same-name-pair = {
    expr = cfg {
      modules = [
        (
          { pkgs, ... }:
          {
            options.x = mkOption { type = t.str; };
            config.x = pkgs;
          }
        )
        { config._module.args.pkgs = mkForce "f"; }
        { config._module.args.pkgs = "a"; }
        { config._module.args.pkgs = mkIf false "i"; }
      ];
    };
    expected = {
      x = "f";
    };
  };
  # A sole winner carrying an order marker hands back its value, as nixpkgs' `mergeOneOption` over
  # sorted definitions does, never the `{ _type = "order"; … }` record. The argument is read raw
  # (`toJSON`): assigned to an option, a leaked record is a property again, and the option's own
  # merge would strip it.
  flake.tests.moduleArgs.test-module-args-sole-mkBefore-resolves-to-its-value = {
    expr = cfg {
      modules = [
        (
          { pkgs, ... }:
          {
            options.x = mkOption { type = t.str; };
            config.x = builtins.toJSON pkgs;
          }
        )
        { config._module.args.pkgs = genMerge.mkBefore "a"; }
      ];
    };
    expected = {
      x = ''"a"'';
    };
  };
  # nullOr / either / oneOf — merge-aware type combinators (gen-schema ref/union fields).
  flake.tests.combinators = {
    test-nullOr-null = {
      expr = cfg {
        modules = [
          {
            options.x = mkOption {
              type = genMerge.nullOr t.str;
              default = null;
            };
          }
        ];
      };
      expected = {
        x = null;
      };
    };
    test-nullOr-value = {
      expr = cfg {
        modules = [
          {
            options.x = mkOption {
              type = genMerge.nullOr t.str;
              default = null;
            };
          }
          { x = "v"; }
        ];
      };
      expected = {
        x = "v";
      };
    };
    test-nullOr-verifies = {
      expr =
        (builtins.tryEval (
          builtins.deepSeq (cfg {
            modules = [
              { options.x = mkOption { type = genMerge.nullOr genTypes.int; }; }
              { x = "not-int"; }
            ];
          }) null
        )).success;
      expected = false;
    };
    test-either-left = {
      expr = cfg {
        modules = [
          { options.x = mkOption { type = genMerge.either t.str genTypes.int; }; }
          { x = "s"; }
        ];
      };
      expected = {
        x = "s";
      };
    };
    test-either-right = {
      expr = cfg {
        modules = [
          { options.x = mkOption { type = genMerge.either t.str genTypes.int; }; }
          { x = 42; }
        ];
      };
      expected = {
        x = 42;
      };
    };
    test-oneOf = {
      expr = cfg {
        modules = [
          {
            options.x = mkOption {
              type = genMerge.oneOf [
                t.str
                genTypes.int
                genTypes.bool
              ];
            };
          }
          { x = true; }
        ];
      };
      expected = {
        x = true;
      };
    };
    test-nullOr-nestedTypes = {
      expr = (genMerge.nullOr t.str).nestedTypes.elemType.name;
      expected = "string";
    };

    # A UNION MERGES THROUGH THE MEMBER THAT ACCEPTS ITS DEFINITIONS, and the container members now
    # answer whether they do. Both container rows below were an INTERPRETER ABORT before that — a
    # LONE, unambiguously valid string definition, dispatched into the container member because the
    # container's inherited `check` accepted it, then handed to a merge that walks lists (`expected a
    # list but found a string: "b"`) or takes a key union (`expected a set but found a string: "b"`).
    # The leaf-first row is the ARMED CONTROL: it selected the right member before this rule and
    # still does, so a green table cannot come from the dispatch having stopped discriminating.
    test-either-dispatches-to-the-member-that-accepts-the-definition = {
      expr =
        let
          one =
            ty: v:
            cfg {
              modules = [
                { options.x = mkOption { type = ty; }; }
                { x = v; }
              ];
            };
        in
        {
          strIntoListFirst = (one (genMerge.either (genMerge.listOf t.str) t.str) "b").x;
          strIntoAttrsFirst = (one (genMerge.either (genMerge.attrsOf t.str) t.str) "b").x;
          listIntoListFirst = (one (genMerge.either (genMerge.listOf t.str) t.str) [ "a" ]).x;
          strIntoLeafFirst = (one (genMerge.either t.str genTypes.int) "b").x;
        };
      expected = {
        strIntoListFirst = "b";
        strIntoAttrsFirst = "b";
        listIntoListFirst = [ "a" ];
        strIntoLeafFirst = "b";
      };
    };

    # DEFINITIONS ONE MEMBER TAKES WHOLE MERGE THROUGH IT, unchanged — the compatibility obligation
    # on the rule above, pinned by VALUE rather than by "it evaluates". Two list definitions still
    # concatenate through the list member, in the same order and to the same bytes as before the
    # dispatch consulted every definition. The refusal these share a construction with is asserted in
    # ci/tests-error.nix `union-merge`, where a message is the only observable.
    test-either-homogeneous-defs-merge-unchanged = {
      expr = cfg {
        modules = [
          { options.x = mkOption { type = genMerge.either (genMerge.listOf t.str) t.str; }; }
          { x = [ "a" ]; }
          { x = [ "b" ]; }
        ];
      };
      expected = {
        x = [
          "b"
          "a"
        ];
      };
    };
  };
  # (7) deferredModule is NEVER forced by composition — reading the merged value's structure must
  # not force a throwing class body.
  flake.tests.deferred.test-not-forced = {
    expr =
      let
        r = cfg {
          modules = [
            {
              options.d = mkOption {
                type = deferredModule;
                default = { };
              };
            }
            {
              d = {
                boom = throw "FORCED-CLASS-CONTENT";
              };
            }
          ];
        };
      in
      builtins.isList r.d.imports && builtins.length r.d.imports == 1;
    expected = true;
  };
  # type checking is gen-types' job — a leaf type error throws at the merged leaf (§4 boundary)
  flake.tests.checking.test-verify-throws = {
    expr =
      (builtins.tryEval (
        builtins.deepSeq (cfg {
          modules = [
            { options.n = mkOption { type = genTypes.int; }; }
            { n = "not-an-int"; }
          ];
        }) null
      )).success;
    expected = false;
  };
  flake.tests.checking.test-verify-passes = {
    expr = cfg {
      modules = [
        {
          options.n = mkOption {
            type = genTypes.int;
            default = 0;
          };
        }
        { n = 7; }
      ];
    };
    expected = {
      n = 7;
    };
  };
}
