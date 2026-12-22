# THE PUBLISHED `options` NAME EVERY DECLARING SITE nixpkgs' `evalModules` names. The published tree is
# served off the evaluation's own declaration-site trie, the one its fold reads, so each cell reads the
# declarations, the merged type and the value of an option declared from more than one file, over an open
# set (function modules), a closed set (attribute-set modules), a submodule's own options and a container
# type, on both engines: `expr` is gen-merge's reading and `expected` is nixpkgs'.
{
  evalRequest,
  nixpkgsLib,
  ...
}:
let
  L = nixpkgsLib;
  TY = L.types;
  cells =
    ev:
    let
      opts = ms: (ev { modules = ms; }).options;
    in
    {
      open =
        let
          o = opts [
            {
              _file = "/f/a.nix";
              imports = [
                (_: {
                  options.a = L.mkOption {
                    type = TY.int;
                    default = 1;
                  };
                })
              ];
            }
            {
              _file = "/f/b.nix";
              imports = [
                (_: {
                  options.a = L.mkOption { type = TY.int; };
                  options.g.h = L.mkOption {
                    type = TY.str;
                    default = "x";
                  };
                })
              ];
            }
          ];
        in
        {
          ad = map toString o.a.declarations;
          at = o.a.type.description;
          ghd = map toString o.g.h.declarations;
          ght = o.g.h.type.name;
        };
      closed =
        let
          o = opts [
            {
              _file = "/f/a.nix";
              options.a = L.mkOption {
                type = TY.int;
                default = 1;
              };
            }
            {
              _file = "/f/b.nix";
              options.a = L.mkOption { type = TY.int; };
              options.g.h = L.mkOption {
                type = TY.str;
                default = "x";
              };
            }
          ];
        in
        {
          ad = map toString o.a.declarations;
          at = o.a.type.description;
          ghd = map toString o.g.h.declarations;
          ght = o.g.h.type.name;
        };
      submodule =
        let
          o = opts [
            {
              _file = "/f/s.nix";
              imports = [
                (_: {
                  options.s = L.mkOption {
                    type = TY.submodule {
                      _file = "/f/inner.nix";
                      options.x = L.mkOption {
                        type = TY.bool;
                        default = false;
                      };
                    };
                    default = { };
                  };
                })
              ];
            }
          ];
          sub = o.s.type.getSubOptions [ "s" ];
        in
        {
          sd = map toString o.s.declarations;
          xd = map toString sub.x.declarations;
          xt = sub.x.type.name;
        };
      container =
        let
          o = opts [
            {
              _file = "/f/a.nix";
              imports = [
                (_: {
                  options.e = L.mkOption {
                    type = TY.attrsOf TY.int;
                    default = { };
                  };
                })
              ];
            }
            {
              _file = "/f/b.nix";
              imports = [ (_: { options.e = L.mkOption { type = TY.attrsOf TY.int; }; }) ];
            }
            { e.k = 3; }
          ];
        in
        {
          ed = map toString o.e.declarations;
          et = o.e.type.description;
          ev = o.e.value;
        };
    };
  gen = cells evalRequest;
  nixpkgs = cells L.evalModules;
in
{
  flake.tests.published-options-sites = builtins.listToAttrs (
    map (name: {
      name = "test-the-${name}-case-names-every-declaring-site-as-nixpkgs";
      value = {
        expr = gen.${name};
        expected = nixpkgs.${name};
      };
    }) (builtins.attrNames gen)
  );
}
