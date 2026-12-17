# A nixpkgs leaf refusing a definition lists each it rejected, file and value, as nixpkgs does. Every case is read on
# this engine and on nixpkgs', against the one block both must print; the accepted twin of each is on the value plane
# (`tests/definition-values.nix`). A type whose check is not known to have read the value names the files alone.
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
  cases = import ../tests/_fixtures/definition-values.nix { inherit gm nl; };
  modules =
    mkOption: type: defs:
    [ { options.o = mkOption { inherit type; }; } ]
    ++ map (d: {
      _file = d.file;
      config.o = d.value;
    }) defs;
  refused = config: text: {
    expr = builtins.deepSeq config null;
    expectedError = {
      type = "ThrownError";
      msg = "^${nl.escapeRegex text}$";
    };
  };
  inGen =
    type: value:
    (gm.evalModuleTree { } (
      modules gm.mkOption type [
        {
          file = "a.nix";
          inherit value;
        }
      ]
    )).config;
  never = _: false;
  isA = v: v == "a";
  str' = n.str // {
    check = isA;
  };
in
{
  flake.testsError.definition-values =
    lib.concatMapAttrs (name: c: {
      "test-${name}-in-gen-lists-the-rejected-values" =
        refused (gm.evalModuleTree { } (modules gm.mkOption c.gen c.defs)).config
          "gen-merge: ${c.head} Definition values:${c.values}";
      "test-${name}-in-nixpkgs-lists-the-rejected-values" =
        refused (nl.evalModules { modules = modules nl.mkOption c.np c.defs; }).config
          "${c.npHead} Definition values:${c.npValues or c.values}";
    }) cases
    # an author's check, however it is stated, and a type that admits nothing
    //
      lib.mapAttrs'
        (name: c: {
          name = "test-${name}-names-the-file-alone";
          value = refused (inGen c.type (
            c.value or 3
          )) "gen-merge: a definition for option `o' is not of type `${c.says or "string"}', in `a.nix'";
        })
        {
          add-check.type = n.addCheck n.str isA;
          check-override.type = str';
          parameterised-check-override = {
            type = n.enum [ "b" ] // {
              check = isA;
            };
            says = "value \"b\" (singular enum)";
          };
          verify-beside-a-check.type = n.str // {
            verify = _: null;
          };
          override-through-define-type.type = t.defineType str';
          override-through-mk-option-type.type = gm.mkOptionType str';
          override-through-types-mk-option-type.type = t.mkOptionType str';
          author-type-of-a-nixpkgs-name = {
            type = nl.mkOptionType {
              name = "str";
              check = isA;
            };
            says = "str";
          };
          author-type-through-define-type = {
            type = t.defineType (
              nl.mkOptionType {
                name = "mine";
                check = isA;
              }
            );
            says = "mine";
          };
          empty-enum = {
            type = n.enum [ ];
            value = nl.mkAfter (abort "read");
            says = "impossible (empty enum)";
          };
          # a library extended with a type of its own: the record is its constructor's, and its check reads nothing
          unread-by-a-library-type = {
            type =
              (nl.extend (
                _: prev: {
                  types = prev.types // {
                    blocked = prev.mkOptionType {
                      name = "blocked";
                      check = never;
                    };
                  };
                }
              )).types.blocked;
            value = nl.mkAfter (abort "read");
            says = "blocked";
          };
          attr-tag = {
            type = n.attrTag { x = nl.mkOption { type = n.int; }; };
            says = "attribute-tagged union with choices: x";
          };
        }
    // {
      test-a-nested-option-path-lists-the-rejected-value =
        refused
          (gm.evalModuleTree { } [
            { options.den.attributes.p.description = gm.mkOption { type = n.str; }; }
            {
              _file = "a.nix";
              config.den.attributes.p.description = 3;
            }
          ]).config
          "gen-merge: a definition for option `den.attributes.p.description' is not of type `string'. Definition values:\n- In `a.nix': 3";
      test-a-string-prints-escaped = refused (inGen n.int "q\" b\\ n\n t\t \${x} é") "gen-merge: a definition for option `o' is not of type `signed integer'. Definition values:\n- In `a.nix': \"q\\\" b\\\\ n\\n t\\t \${x} é\"";
    };
}
