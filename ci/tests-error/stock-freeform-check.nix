# A `_module.freeformType` definition that is not a type, in a submodule instance on the stock surface: refused
# whether or not a key needs the type, in nixpkgs' words, as nixpkgs type-checks the option in every evaluation
# that defines it. Both instance shapes the planted J1 cells reached (`users.users.<n>`, `systemd.services.<n>`),
# with no undeclared key and with one. The native door keeps its lazy reading (`../tests/stock-freeform-check.nix`).
{ modulesShLib, ... }:
let
  L = modulesShLib;
  t = L.types;
  sub = t.attrsOf (
    t.submodule {
      options.home = L.mkOption {
        type = t.str;
        default = "/h";
      };
    }
  );
  base = {
    options.users = L.mkOption {
      type = sub;
      default = { };
    };
    options.services = L.mkOption {
      type = sub;
      default = { };
    };
  };
  run =
    m:
    builtins.deepSeq
      (L.evalModules {
        modules = [
          base
          m
        ];
      }).config
      null;
  refused = loc: value: {
    type = "ThrownError";
    msg = "^gen-merge: a definition for option `${loc}._module.freeformType' is not of type `null or optionType'. Definition values:\n- In `<unknown-file>': ${value}$";
  };
in
{
  flake.testsError.stock-freeform-check = {
    test-an-unapplied-constructor-in-an-unused-instance-is-refused = {
      expr = run { users.tux._module.freeformType = t.attrsOf; };
      expectedError = refused "users.tux" "<a lambda>";
    };
    test-an-int-in-an-unused-instance-is-refused = {
      expr = run { users.tux._module.freeformType = 42; };
      expectedError = refused "users.tux" "42";
    };
    test-an-unapplied-constructor-in-an-unused-service-instance-is-refused = {
      expr = run { services.plant._module.freeformType = t.attrsOf; };
      expectedError = refused "services.plant" "<a lambda>";
    };
    test-an-unapplied-constructor-with-a-freeform-key-is-refused-in-the-same-words = {
      expr = run {
        users.tux = {
          _module.freeformType = t.attrsOf;
          extra = 1;
        };
      };
      expectedError = refused "users.tux" "<a lambda>";
    };
  };
}
