# The declaration-plane misuse walk (`validateDeclSubtree`, `lib/modules.nix`) returns a leaf
# descriptor as it is: a throwing `example` or `description` under nested groups is never forced by
# a config read or by `declaredOptions`. A throwing or misused sibling declaration is observed by
# `tryEval` as the fold forces it, and so is a module whose whole `options` is one declaration. The refusals are `../tests-error/declaration-misuse-walk.nix`.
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
  one = gm.mkOption {
    type = t.int;
    default = 1;
  };
  rootLeaf.options = one;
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
    # A module whose whole `options` is one declaration is refused catchably: an abort here would end
    # the suite, not fail the cell. Its message is `../tests-error/declaration-misuse-walk.nix`.
    test-options-root-leaf-is-catchable = {
      expr = {
        closed =
          (builtins.tryEval (builtins.deepSeq (gm.evalModuleTree { } [ rootLeaf ]).config null)).success;
        open =
          (builtins.tryEval (builtins.deepSeq (gm.evalModuleTree { } [ ({ ... }: rootLeaf) ]).config null))
          .success;
        submodule =
          (builtins.tryEval (
            builtins.deepSeq
              (gm.evalModuleTree { } [
                {
                  options.s = gm.mkOption {
                    type = t.submodule rootLeaf;
                    default = { };
                  };
                }
              ]).config
              null
          )).success;
      };
      expected = {
        closed = false;
        open = false;
        submodule = false;
      };
    };
    # The trees the root-leaf refusal must not reach: flat, nested, two modules, a leaf one key down,
    # an open module, and a leaf and a group at one key (the `nix.settings` shape).
    test-options-trees-beside-the-root-leaf-refusal = {
      expr =
        let
          cfg = ms: (gm.evalModuleTree { } ms).config;
        in
        {
          flat = (cfg [ { options.a = one; } ]).a;
          nested =
            (cfg [
              {
                options = {
                  a = one;
                  b.c = one;
                };
              }
            ]).b.c;
          multi =
            (cfg [
              { options.a = one; }
              { options.b = one; }
            ]).b;
          depth1 =
            (cfg [
              {
                options.a = gm.mkOption {
                  type = t.submodule { options.x = one; };
                  default = { };
                };
              }
            ]).a.x;
          open = (cfg [ ({ ... }: { options.a = one; }) ]).a;
          leafGroupMix =
            (cfg [
              {
                options.n = gm.mkOption {
                  type = t.submodule { options.a = one; };
                  default = { };
                };
              }
              { options.n.b = one; }
            ]).n.b;
        };
      expected = {
        flat = 1;
        nested = 1;
        multi = 1;
        depth1 = 1;
        open = 1;
        leafGroupMix = 1;
      };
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
