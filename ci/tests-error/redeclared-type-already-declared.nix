# One option declared twice with types that do not merge. On the seam's stock surface the refusal is nixpkgs'
# `mergeOptionDecls` text: its fold runs last module first, so it names the declaration that first fails to merge into
# the later ones, against every later declaration, latest first (an untyped one included). The native door keeps its
# own refusal, naming the two types.
{
  genMergeWithLib,
  modulesShLib,
  nixpkgsLib,
  ...
}:
let
  L = modulesShLib;
  gm = genMergeWithLib modulesShLib;
  decl = lib: file: o: {
    _file = file;
    options.a = lib.mkOption o;
  };
  stock = ms: (L.evalModules { modules = ms; }).config.a;
  nested =
    ms:
    (L.evalModules {
      modules = [
        {
          options.sub = L.mkOption {
            type = L.types.submoduleWith { modules = ms; };
            default = { };
          };
        }
      ];
    }).config.sub.a;
  already = path: file: earlier: {
    type = "ThrownError";
    msg = "^gen-merge: The option `${path}' in `${file}' is already declared in ${earlier}\\.$";
  };
in
{
  flake.testsError.redeclared-type-already-declared = {
    test-two-stock-declarations-name-the-earlier-module-against-the-later = {
      expr = stock [
        (decl L "f1" { type = L.types.int; })
        (decl L "f2" { type = L.types.str; })
      ];
      expectedError = already "a" "f1" "`f2'";
    };
    test-the-stock-refusal-is-the-first-failing-step-of-the-reversed-fold = {
      expr = stock [
        (decl L "f1" { type = L.types.int; })
        (decl L "f2" { type = L.types.int; })
        (decl L "f3" { type = L.types.str; })
      ];
      expectedError = already "a" "f2" "`f3'";
    };
    test-the-stock-refusal-lists-every-later-declaration-latest-first = {
      expr = stock [
        (decl L "f1" { type = L.types.int; })
        (decl L "f2" { description = "untyped"; })
        (decl L "f3" { type = L.types.str; })
      ];
      expectedError = already "a" "f1" "`f3' and `f2'";
    };
    test-a-stock-submodule-names-its-own-path = {
      expr = nested [
        (decl L "f1" { type = L.types.int; })
        (decl L "f2" { type = L.types.str; })
      ];
      expectedError = already "sub.a" "f1" "`f2'";
    };
    # a partial container is not the lazy one it folds keys as: mixing them is refused, whichever comes first
    test-partial-attrs-of-then-lazy-attrs-of-names-both = {
      expr =
        (gm.evalModuleTree { } [
          (decl gm "f1" { type = gm.partialAttrsOf gm.types.int; })
          (decl gm "f2" { type = gm.lazyAttrsOf gm.types.int; })
        ]).config.a;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `a' is declared with types that do not merge \\(`partialAttrsOf' and `lazyAttrsOf'\\); declared in f1, f2$";
      };
    };
    test-lazy-attrs-of-then-partial-attrs-of-names-both = {
      expr =
        (gm.evalModuleTree { } [
          (decl gm "f1" { type = gm.lazyAttrsOf gm.types.int; })
          (decl gm "f2" { type = gm.partialAttrsOf gm.types.int; })
        ]).config.a;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `a' is declared with types that do not merge \\(`lazyAttrsOf' and `partialAttrsOf'\\); declared in f1, f2$";
      };
    };
    test-nixpkgs-nested-partial-and-lazy-name-the-option-and-files = {
      expr =
        let
          inherit (nixpkgsLib.types) attrsOf lazyAttrsOf int;
        in
        (nixpkgsLib.evalModules {
          modules = [
            (decl nixpkgsLib "f1" { type = attrsOf (gm.partialAttrsOf gm.types.int); })
            (decl nixpkgsLib "f2" { type = attrsOf (lazyAttrsOf int); })
            { a.x.k = nixpkgsLib.mkForce 5; }
          ];
        }).config.a.x.k;
      expectedError = {
        type = "ThrownError";
        msg = "^The option `a' in `f1' is already declared in `f2'\\.$";
      };
    };
    test-partial-and-lazy-freeform-name-both-types = {
      expr =
        (gm.evalModuleTree { } [
          {
            _file = "f1";
            freeformType = gm.partialAttrsOf gm.types.int;
          }
          {
            _file = "f2";
            freeformType = nixpkgsLib.types.lazyAttrsOf nixpkgsLib.types.int;
          }
          { k = gm.mkForce 5; }
        ]).config.k;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the freeform type is defined with types that do not merge \\(`partialAttrsOf' and `lazyAttrsOf'\\); defined in f1, f2$";
      };
    };
    test-partial-module-args-names-the-engine-declaration = {
      expr =
        (gm.evalModuleTree { } [
          {
            _file = "f1";
            options._module.args = gm.mkOption { type = gm.partialAttrsOf gm.types.raw; };
            options.x = gm.mkOption { default = 0; };
            config._module.args.foo = 1;
          }
          ({ foo, ... }: { x = foo; })
        ]).config.x;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `_module\\.args' in `f1' is already declared by the engine's own `_module' options$";
      };
    };
    test-the-native-door-keeps-the-type-merge-refusal = {
      expr =
        (gm.evalModuleTree { } [
          (decl gm "f1" { type = gm.types.int; })
          (decl gm "f2" { type = gm.types.str; })
        ]).config.a;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `a' is declared with types that do not merge \\(.*\\); declared in f1, f2$";
      };
    };
  };
}
