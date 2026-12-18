# The declaration-plane misuse walk (`validateDeclSubtree`, `lib/modules.nix`) returns a leaf
# descriptor as it is: a throwing `example` or `description` under nested groups is never forced by
# a config read or by `declaredOptions`. A throwing or misused sibling declaration is observed by
# `tryEval` as the fold forces it. The refusals are `../tests-error/declaration-misuse-walk.nix`.
{ genMerge, ... }:
let
  gm = genMerge;
  t = gm.types;
  poisoned = gm.mkOption {
    type = t.int;
    default = 2;
    example = throw "POISON-EXAMPLE";
    description = throw "POISON-DESCRIPTION";
  };
in
{
  flake.tests.declaration-misuse-walk = {
    test-poisoned-descriptor-fields-stay-lazy-in-groups = {
      expr =
        (gm.evalModuleTree { } [
          {
            options.g.h.p = poisoned;
            options.g.q = poisoned;
            options.r = poisoned;
          }
          { config.g.h.p = 5; }
        ]).config;
      expected = {
        g = {
          h.p = 5;
          q = 2;
        };
        r = 2;
      };
    };
    test-declared-names-under-poisoned-leaves = {
      expr = builtins.attrNames (
        gm.declaredOptions { } [
          {
            options.g.h.p = poisoned;
            options.r = poisoned;
          }
        ]
      );
      expected = [
        "_module"
        "g"
        "r"
      ];
    };
    test-try-eval-sees-a-throwing-sibling-group = {
      expr =
        (builtins.tryEval
          (gm.evalModuleTree { } [
            {
              options.a = gm.mkOption {
                type = t.int;
                default = 1;
              };
              options.b.c = throw "B";
            }
          ]).config.a
        ).success;
      expected = false;
    };
    test-try-eval-sees-a-misuse-sibling-deep = {
      expr =
        (builtins.tryEval
          (gm.evalModuleTree { } [
            {
              options.a = gm.mkOption {
                type = t.int;
                default = 1;
              };
              options.b.c.d = gm.mkForce 1;
            }
          ]).config.a
        ).success;
      expected = false;
    };
  };
}
