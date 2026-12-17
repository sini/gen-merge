# The accepted half of `tests-error/definition-values.nix`, and the choice no printed value may reach: a
# union reads a member's `headError` to pick its member, on a path that may serve, so a definition that
# aborts when printed is never printed there.
{
  genMerge,
  lib,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  n = nixpkgsLib.types;
  cases = import ./_fixtures/definition-values.nix {
    inherit gm;
    nl = nixpkgsLib;
  };
  read =
    type: values:
    (gm.evalModuleTree { } (
      map (type: { options.o = gm.mkOption { inherit type; }; }) (lib.toList type)
      ++ map (v: { config.o = v; }) values
    )).config.o;
  whole = nixpkgsLib.mkOptionType {
    name = "whole";
    merge = _: _: "whole";
  };
  membership = import ./_fixtures/membership-text.nix {
    inherit gm;
    nl = nixpkgsLib;
  };
  # options refused where the refusal had read neither the value nor the file name, and reading it aborts
  unread = {
    file-nothing-can-name = {
      type = t.str;
      value = nixpkgsLib.mkDefinition {
        file = (builtins.unsafeGetAttrPos "absent" { }).file;
        value = 3;
      };
    };
    sole-definition-of-an-always-rejecting-verify = {
      type = t.str // {
        verify = _: "never";
      };
      value = abort "read";
    };
    definition-of-an-empty-enum = {
      type = n.enum [ ];
      value = nixpkgsLib.mkAfter (abort "read");
    };
  };
  # the first byte of a two-byte character
  notUtf8 = builtins.substring 0 1 "é";
  # each definition passes the inner union alone and the two together do not, so the choice moves on to `whole`
  unprintable = [
    { v = abort "printed"; }
    "s"
  ];
  # nixpkgs' union asks a `verify` copy for membership, which folds the definition under a made-up path and file and
  # catches the refusal: what leaf `a` rejects is not printed there, and the last member serves the definition
  asked =
    definition:
    read (n.oneOf [
      (t.defineType (
        t.submodule { options.a = gm.mkOption { type = t.int; }; }
        // {
          verify = v: if v.a == 20 then "a must not be 20" else null;
        }
      ))
      n.int
      whole
    ]) [ definition ];
in
{
  flake.tests.definition-values =
    lib.mapAttrs' (name: c: {
      name = "test-${name}-accepted-twin-serves";
      value = {
        expr = read c.gen [ c.good ];
        expected = c.good;
      };
    }) cases
    # nor is a string that is not UTF-8 a reason to abort, which `toJSON` does on one
    //
      lib.mapAttrs'
        (name: c: {
          name = "test-${name}-refusal-is-caught";
          value = {
            expr = (builtins.tryEval (read c.type c.defs)).success;
            expected = false;
          };
        })
        {
          non-utf8-at-a-nixpkgs-leaf = {
            type = n.int;
            defs = [ notUtf8 ];
          };
          non-utf8-at-a-gen-leaf = {
            type = t.int;
            defs = [ notUtf8 ];
          };
          non-utf8-at-a-container = {
            type = t.listOf t.int;
            defs = [ notUtf8 ];
          };
          # the merged value is refused unread, so the agreement test never read the definitions either
          always-rejecting-verify-beside-an-unread-definition = {
            type = t.typedef' "never" (_: "never");
            defs = [
              (nixpkgsLib.mkBefore 1)
              (nixpkgsLib.mkAfter (abort "read"))
            ];
          };
          file-that-is-no-string = {
            type = t.str;
            defs = [
              (nixpkgsLib.mkDefinition {
                file = { };
                value = 3;
              })
            ];
          };
        }
    # an option refused at its own path is read by another's membership test, which catches the refusal and serves the
    # next member: the text reads nothing the refusal had not there either
    // lib.mapAttrs' (name: x: {
      name = "test-${name}-refused-at-its-own-path-inside-a-membership-test-is-served-past";
      value = {
        expr =
          (gm.evalModuleTree { } [
            { options.x = gm.mkOption { inherit (x) type; }; }
            { config.x = x.value; }
            {
              options.o = gm.mkOption {
                type = n.oneOf [
                  (t.defineType (
                    t.submodule { options.a = gm.mkOption { type = t.str; }; }
                    // {
                      verify = v: if v.a == "no" then "no" else null;
                    }
                  ))
                  n.int
                  whole
                ];
              };
            }
            (
              { config, ... }:
              {
                config.o = {
                  a = config.x;
                };
              }
            )
          ]).config.o;
        expected = "whole";
      };
    }) unread
    # inside a membership test, whichever site refuses, the text reads nothing the refusal had not
    // lib.mapAttrs' (name: kind: {
      name = "test-${name}-refused-inside-a-membership-test-is-served-by-the-next-member";
      value = {
        expr = membership.served kind;
        expected = lib.genAttrs kind.passes (_: [
          "whole"
          "whole"
          "whole"
        ]);
      };
    }) membership.kinds
    # the same where a widened join is asked whether it already holds a value one declaration's check rejects:
    # the leaf's refusal decides nothing, whatever its text could not read
    //
      lib.mapAttrs'
        (name: served: {
          name = "test-a-widened-join-checked-by-${name}-holds-a-value-whose-leaf-is-refused";
          value = {
            expr = membership.servedWidened.${name};
            expected = lib.genAttrs [
              "file-null"
              "unread"
              "nothing-admitted"
              "plain"
            ] (_: served);
          };
        })
        {
          # a nixpkgs `attrsOf` under gen's engine and nixpkgs', then gen's `attrsOf` under each
          add-check = [
            true
            true
            false
            true
          ];
          define-type = [
            true
            true
            false
            false
          ];
          mk-option-type = [
            false
            true
            false
            true
          ];
          types-mk-option-type = [
            false
            true
            false
            true
          ];
        }
    # a caller catching the refusal of a merged value reads a refusal, though an accepted definition aborts when printed
    //
      lib.mapAttrs'
        (name: c: {
          name = "test-${name}-merged-value-refusal-is-caught-beside-an-unprintable-definition";
          value = {
            expr = (builtins.tryEval (read c.type c.defs)).success;
            expected = false;
          };
        })
        (
          import ./_fixtures/definition-values-merged.nix { inherit gm; }
          // import ./_fixtures/definition-values-unread.nix {
            inherit gm;
            nl = nixpkgsLib;
          }
        )
    # the rejected definition itself is read no further than the refusal read it, so a caller catches the refusal
    //
      lib.mapAttrs'
        (name: type: {
          name = "test-${name}-refusal-of-an-unprintable-definition-is-caught";
          value = {
            expr = (builtins.tryEval (read type [ { v = abort "printed"; } ])).success;
            expected = false;
          };
        })
        {
          gen-leaf = t.str;
          nixpkgs-leaf = n.str;
          gen-container = t.listOf t.str;
          gen-union = t.either t.str t.bool;
          gen-checked = n.addCheck (t.attrsOf t.raw) (_: false);
          nixpkgs-checked-redeclared = [
            (n.addCheck (n.lazyAttrsOf n.raw) (_: false))
            (n.lazyAttrsOf n.raw)
          ];
          verify-copy = t.defineType (t.attrsOf t.raw // { verify = _: "never"; });
        }
    // {
      test-a-union-choosing-past-a-member-never-prints-the-definitions = {
        expr = read (t.either (n.nullOr (t.either (t.attrsOf t.raw) t.str)) whole) unprintable;
        expected = "whole";
      };
      test-a-membership-test-never-prints-the-definition = {
        expr = asked { a.v = abort "printed"; };
        expected = "whole";
      };
      # a path or function definition files its contents under the module's real name, below the made-up option path
      test-a-membership-test-never-prints-a-path-definition = {
        expr = asked ./_fixtures/definition-values-unprintable.nix;
        expected = "whole";
      };
      test-a-membership-test-never-prints-a-definition-naming-its-file = {
        expr = asked (_: {
          _file = "real.nix";
          a.v = abort "printed";
        });
        expected = "whole";
      };
      test-a-membership-test-never-prints-an-imported-definition = {
        expr = asked (_: {
          imports = [
            {
              _file = "real.nix";
              a.v = abort "printed";
            }
          ];
        });
        expected = "whole";
      };
      test-control-a-path-definition-the-copy-takes-is-served-by-it = {
        expr = asked ./_fixtures/definition-values-printable.nix;
        expected = {
          a = 1;
        };
      };
      test-nixpkgs-union-choosing-past-a-member-never-prints-the-definitions = {
        expr =
          (nixpkgsLib.evalModules {
            modules = [
              {
                options.o = nixpkgsLib.mkOption {
                  type = n.either (n.nullOr (n.either (n.attrsOf n.raw) n.str)) whole;
                };
              }
            ]
            ++ map (v: { config.o = v; }) unprintable;
          }).config.o;
        expected = "whole";
      };
    };
}
