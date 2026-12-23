# The request's prefix sets the structural path. Bare prefix is ordinary caller data.
{ genMerge, ... }:
let
  inherit (genMerge) evalModuleTree mkOption submodule;
  read = args: {
    options.p = mkOption {
      default = {
        inherit (args) _prefix;
        bare = args ? prefix;
      };
    };
  };
  formal = { prefix, ... }: { options.p = mkOption { default = prefix; }; };
  supplied = {
    _module.args.prefix = "module";
  };
  nested =
    modules:
    (evalModuleTree { } [
      {
        options.sub = mkOption {
          type = submodule modules;
          default = { };
        };
      }
    ]).config.sub.p;
  root = opts: modules: (evalModuleTree opts modules).config.p;
in
{
  flake.tests.prefix = {
    test-submodule-reads-own-prefix = {
      expr = nested [ read ];
      expected = {
        _prefix = [ "sub" ];
        bare = false;
      };
    };
    test-root-prefix-empty = {
      expr = root { } [ read ];
      expected = {
        _prefix = [ ];
        bare = false;
      };
    };
    test-module-args-prefix-reaches-formals = {
      expr = [
        (root { } [
          supplied
          formal
        ])
        (nested [
          supplied
          formal
        ])
      ];
      expected = [
        "module"
        "module"
      ];
    };
    test-special-args-prefix-wins = {
      expr = root { specialArgs.prefix = "special"; } [
        supplied
        formal
      ];
      expected = "special";
    };
  };
}
