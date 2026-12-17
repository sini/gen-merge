# A refusal's text reads nothing the refusal had not (`tests-error/definition-values.nix` holds the text), so a caller
# that catches one reads a refusal, and a union that catches one serves its next member.
{
  genMerge,
  lib,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  nl = nixpkgsLib;
  t = gm.types;
  n = nl.types;
  unread = abort "read";
  # a check that rejects and reads nothing: whatever reads a value here is the engine, or the text
  blind = nl.mkOptionType {
    name = "blind";
    check = _: false;
  };
  # ways to state a definition the engine folds; an order marker's content is the one value it never reads
  stated = {
    plain = 3;
    ordered = nl.mkAfter unread;
    forced = nl.mkForce 3;
    forced-ordered = nl.mkForce (nl.mkAfter unread);
    ordered-forced = nl.mkBefore (nl.mkForce unread);
    merged = nl.mkMerge [
      (nl.mkAfter unread)
      3
    ];
    definition = nl.mkDefinition {
      file = "m.nix";
      value = nl.mkForce 3;
    };
  };
  ways = builtins.attrNames stated;
  sequences = lib.cartesianProduct {
    a = ways;
    b = ways;
    c = ways;
  };
  option =
    type: values:
    (gm.evalModuleTree { } (
      [ { options.o = gm.mkOption { inherit type; }; } ] ++ map (v: { config.o = v; }) values
    )).config.o;
  files = map (value: {
    file = "a.nix";
    inherit value;
  });
  caught = v: !(builtins.tryEval (builtins.deepSeq v true)).success;
  # the four spine folds, each through a reader that reaches it
  folds = {
    option = option blind;
    # an option's default taking part, beside a definition that loses to it unread
    defaulted =
      vs:
      (gm.evalModuleTree { } (
        [
          {
            options.o = gm.mkOption {
              type = blind;
              default = builtins.head vs;
            };
          }
        ]
        ++ map (v: { config.o = nl.mkOptionDefault v; }) (builtins.tail vs)
        ++ [ { config.o = nl.mkOverride 1600 unread; } ]
      )).config.o;
    element = vs: option (t.attrsOf blind) (map (k: { inherit k; }) vs);
    public = vs: gm.mergeDefs [ "o" ] blind (files vs);
    partial = vs: gm.mergeDefsPartial [ "o" ] blind (files vs);
  };
in
{
  flake.tests.definition-values =
    lib.mapAttrs' (name: fold: {
      name = "test-every-order-of-definitions-is-refused-catchably-by-the-${name}-fold";
      value = {
        expr = builtins.filter (
          s:
          !(caught (fold [
            stated.${s.a}
            stated.${s.b}
            stated.${s.c}
          ]))
        ) sequences;
        expected = [ ];
      };
    }) folds
    # an option refused unread is read by another's membership test, which catches the refusal and serves the next member
    //
      lib.mapAttrs'
        (name: x: {
          name = "test-${name}-refused-inside-a-membership-test-is-served-past";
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
                      (nl.mkOptionType {
                        name = "whole";
                        merge = _: _: "whole";
                      })
                    ];
                  };
                }
                ({ config, ... }: { config.o.a = config.x; })
              ]).config.o;
            expected = "whole";
          };
        })
        {
          an-ordered-value = {
            type = n.enum [ ];
            value = nl.mkAfter unread;
          };
          a-file-nothing-can-name = {
            type = t.str;
            value = nl.mkDefinition {
              file = (builtins.unsafeGetAttrPos "absent" { }).file;
              value = 3;
            };
          };
        }
    // {
      # a record stating a null `merge` has none to call, and a published leaf stripped of its check folds without one
      test-a-record-with-no-merge-to-call-folds-as-the-import-door-folds-it = {
        expr = map (type: caught (gm.mergeDefsPartial [ "o" ] type (files [ "s" ]))) [
          (n.int // { merge = null; })
          (n.int // { _protoLeafMerge = true; })
        ];
        expected = [
          true
          false
        ];
      };
      # `ownFold` prints values because its callers have read them: the four spine folds, and nothing else
      test-own-fold-is-called-by-the-four-spine-folds-alone = {
        expr = builtins.filter (l: lib.hasInfix "ownFold" l) (
          map (l: lib.trim (builtins.head (lib.splitString "#" l))) (
            lib.splitString "\n" (builtins.readFile ../../lib/modules.nix)
          )
        );
        expected = [
          "ownFold ="
          "fold = ownFold type;"
          "fold = ownFold type;"
          "fold = ownFold type;"
          "ownFold type;"
        ];
      };
    };
}
