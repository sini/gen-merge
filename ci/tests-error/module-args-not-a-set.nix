# A `_module.args` definition that is not an attribute set: refused as nixpkgs' `lazyAttrsOf raw` option refuses it,
# naming the option at the evaluation's own path and the defining file, on the seam's stock root, inside a nixpkgs
# `submoduleWith`, under a property, and on the native door. The argument is read by a module formal, as nixpkgs reads it.
{
  genMergeWithLib,
  modulesShLib,
  ...
}:
let
  L = modulesShLib;
  gm = genMergeWithLib modulesShLib;
  refused = path: {
    type = "ThrownError";
    msg = "^gen-merge: A definition for option `${path}' is not of type `lazy attribute set of raw value'. TypeError: Definition values:\n- In `args-module': 5$";
  };
  mods = args: [
    {
      options.a = L.mkOption {
        type = L.types.int;
        default = 1;
      };
    }
    {
      _file = "args-module";
      _module = { inherit args; };
    }
    ({ foo, ... }: { a = foo; })
  ];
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
  native = ms: (gm.evalModuleTree { } ms).config.a;
in
{
  flake.testsError.module-args-not-a-set = {
    test-an-integer-at-the-stock-root-is-refused-as-nixpkgs-refuses-it = {
      expr = stock (mods 5);
      expectedError = refused "_module.args";
    };
    test-an-integer-in-a-stock-submodule-names-the-submodule-path = {
      expr = nested (mods 5);
      expectedError = refused "sub._module.args";
    };
    test-an-integer-under-mkForce-is-refused-at-its-priority = {
      expr = stock (mods (L.mkForce 5));
      expectedError = refused "_module.args";
    };
    test-an-integer-on-the-native-door-is-refused-by-name = {
      expr = native (mods 5);
      expectedError = refused "_module.args";
    };
  };
}
