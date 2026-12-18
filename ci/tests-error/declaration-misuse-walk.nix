# The declaration-plane misuse walk (`validateDeclSubtree`, `lib/modules.nix`) refuses by name at the
# node the declaration fold forces, in the fold's order: of two bad declarations the first key in key
# order refuses, within one group, across modules and at one key two modules declare, and a refusal
# below a group names its full option path. A misused `options` root refuses beside another module's
# tree, a misuse that follows a leaf and a group at one key refuses, not the mix, and a misuse
# refuses before a later module's throwing redeclaration of its key is read. The walk
# classifies an untagged group once and the fold checks the trees it folds, so these pin that the tag
# check still runs on every tagged node. The values are `../tests/declaration-misuse-walk.nix`.
{ genMerge, ... }:
let
  gm = genMerge;
  t = gm.types;
  ev = ms: (gm.evalModuleTree { } ms).config;
in
{
  flake.testsError.declaration-misuse-walk = {
    test-two-misuses-in-one-group-refuse-in-key-order = {
      expr =
        (ev [
          {
            options.g = {
              b = gm.mkMerge [ ];
              a = t.int;
            };
          }
        ]).g;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `g\\.a' is declared as a bare type \\(`int'\\), not a declaration; ";
      };
    };
    test-two-throws-in-one-group-refuse-in-key-order = {
      expr =
        (ev [
          {
            options.g = {
              b = throw "B";
              a = throw "A";
            };
          }
        ]).g;
      expectedError = {
        type = "ThrownError";
        msg = "^A$";
      };
    };
    test-a-deep-throw-against-a-shallow-misuse = {
      expr =
        (ev [
          {
            options = {
              a.x = throw "DEEP";
              b = gm.mkIf true { };
            };
          }
        ]).b;
      expectedError = {
        type = "ThrownError";
        msg = "^DEEP$";
      };
    };
    test-a-misuse-two-groups-down-names-its-path = {
      expr =
        (ev [
          {
            options.g.h = {
              i = gm.mkOrder 1 { };
              j = gm.mkOption { type = t.int; };
            };
          }
        ]).g;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `g\\.h\\.i' is declared as the `order' combinator ";
      };
    };
    test-a-misuse-across-two-modules-in-one-group = {
      expr =
        (ev [
          {
            options.g.b = {
              _type = "configuration";
            };
          }
          { options.g.a.c = t.str; }
        ]).g;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `g\\.a\\.c' is declared as a bare type \\(`string'\\)";
      };
    };
    test-a-misused-options-root-beside-another-module = {
      expr =
        (ev [
          { options = t.int; }
          { options.a = gm.mkOption { type = t.int; }; }
        ]).a;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the `options' attrset itself is declared as a bare type \\(`int'\\)";
      };
    };
    test-a-misuse-after-a-leaf-and-a-group-at-one-key = {
      expr =
        (ev [
          { options.g = gm.mkOption { type = t.int; }; }
          { options.g.x = gm.mkOption { type = t.int; }; }
          { options.g = t.str; }
        ]).g;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `g' is declared as a bare type \\(`string'\\)";
      };
    };
    test-a-misuse-before-a-throwing-redeclaration = {
      expr =
        (ev [
          { options.g.b = t.int; }
          { options.g.b = throw "X"; }
        ]).g;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `g\\.b' is declared as a bare type \\(`int'\\)";
      };
    };
    test-one-key-misused-in-two-modules = {
      expr =
        (ev [
          { options.g.b = t.int; }
          { options.g.b = t.str; }
        ]).g;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `g\\.b' is declared as a bare type \\(`int'\\)";
      };
    };
  };
}
