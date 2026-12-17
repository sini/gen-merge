# A check refusing definitions lists each it rejected, file and value, as nixpkgs does. Every case is read on
# this engine and on nixpkgs', against the one block both must print; the accepted twin of each is on the value plane
# (`tests/definition-values.nix`). A value the engine is not known to have read names its file alone.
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
  unread = nl.mkAfter (abort "read");
  # refuses without reading, imported with a fold of its own
  door = gm.mkOptionType (n.enum [ ]);
  over =
    merge:
    nl.mkOptionType {
      name = "wrapper";
      inherit merge;
    };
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
    # an author's check, however it is stated: nothing is asked of the type, so a name nixpkgs also gives one of its own
    # constructors is only a name
    //
      lib.mapAttrs'
        (name: c: {
          name = "test-${name}-lists-the-rejected-value";
          value =
            refused (inGen c.type (c.value or 3))
              "gen-merge: a definition for option `o' is not of type `${c.says or "string"}'. Definition values:\n- In `a.nix': ${c.prints or "3"}";
        })
        {
          add-check.type = n.addCheck n.str isA;
          port = {
            type = n.port;
            value = 70000;
            prints = "70000";
            says = n.port.description;
          };
          check-override.type = str';
          verify-beside-a-check.type = n.str // {
            verify = _: null;
          };
          override-through-define-type.type = t.defineType str';
          override-through-mk-option-type.type = gm.mkOptionType str';
          override-through-types-mk-option-type.type = t.mkOptionType str';
          author-type-named-as-a-constructor = {
            type = nl.mkOptionType {
              name = "unique";
              check = builtins.isString;
            };
            says = "unique";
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
          empty-enum-at-a-plain-value = {
            type = n.enum [ ];
            says = "impossible (empty enum)";
          };
          attr-tag = {
            type = n.attrTag { x = nl.mkOption { type = n.int; }; };
            says = "attribute-tagged union with choices: x";
          };
        }
    # a value nothing is known to have read names its file alone: the content of an order marker, and whatever a caller
    # other than the engine hands to a type's published fold
    //
      lib.mapAttrs'
        (name: c: {
          name = "test-${name}-names-the-file-alone";
          value =
            refused (inGen c.type (c.value or 3))
              "gen-merge: a definition for option `o${c.at or ""}' is not of type `${
                c.says or "impossible (empty enum)"
              }', in ${c.files or "`a.nix'"}";
        })
        (
          {
            ordered-value = {
              type = n.enum [ ];
              value = unread;
            };
            ordered-value-beside-a-plain-one = {
              type = n.enum [ ];
              value = nl.mkMerge [
                unread
                3
              ];
              files = "`a.nix', `a.nix'";
            };
            ordered-value-in-a-container = {
              type = t.attrsOf (n.enum [ ]);
              value.k = unread;
              at = ".k";
            };
            # a container holding a module set folds threaded, and its element's check is judged there
            threaded-container-element = {
              type = t.attrsOf (t.submodule { options.a = gm.mkOption { type = t.int; }; } // { check = never; });
              value.k = unread;
              at = ".k";
              says = "submodule";
            };
          }
          // lib.mapAttrs (_: type: { inherit type; }) {
            # an author's type folding another by its published merge, over values it computed and nobody read
            wrapper-over-the-published-merge = over (
              loc: defs: door.merge loc (map (d: d // { value = abort "read"; }) defs)
            );
            wrapper-mapping-over-the-definition = over (
              loc: defs:
              door.merge loc (map (builtins.mapAttrs (k: v: if k == "value" then abort "read" else v)) defs)
            );
            wrapper-over-the-record-fold = over (
              loc: defs: door.mergeDefs loc (map (d: d // { value = abort "read"; }) defs)
            );
          }
        )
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
