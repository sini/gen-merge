# What a foreign type's refusal prints of the definitions its check rejected. Where the engine folds the type it has read
# each value, and prints an integer, a Boolean or null, and the kind of anything else. A value nothing is known to have
# read, and any a caller outside the engine hands over, names its file alone: an abort in the text could not be caught.
{
  genMerge,
  lib,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  nl = nixpkgsLib;
  n = nl.types;
  unread = nl.mkAfter (abort "read");
  # refuses without reading, imported with a fold of its own
  door = gm.mkOptionType (n.enum [ ]);
  over =
    merge:
    nl.mkOptionType {
      name = "wrapper";
      inherit merge;
    };
  lazily = map (d: d // { value = abort "read"; });
  at = file: value: { inherit file value; };
  refused = expr: text: {
    expr = builtins.deepSeq expr null;
    expectedError = {
      type = "ThrownError";
      msg = "^${nl.escapeRegex text}$";
    };
  };
  inGen =
    option: type: defs:
    (gm.evalModuleTree { } (
      [ { options.${option} = gm.mkOption { inherit type; }; } ]
      ++ map (d: {
        _file = d.file;
        config.${option} = d.value;
      }) defs
    )).config;
  # the sentence the engine's refusal and the import door's share, whichever states it
  head = loc: type: "gen-merge: a definition for option `${loc}' is not of type `${type}'";
  prints = values: ". Definition values:${lib.concatStrings (map (v: "\n- In `${v}") values)}";
  names = files: ", in ${lib.concatMapStringsSep ", " (f: "`${f}'") files}";
in
{
  flake.testsError.definition-values =
    lib.mapAttrs'
      (name: c: {
        name = "test-${name}-prints";
        value = refused (inGen (c.at or "o") c.type c.defs) (
          head c.loc or c.at or "o" (c.says or c.type.description) + prints c.prints
        );
      })
      {
        an-integer = {
          type = n.str;
          defs = [ (at "a.nix" 3) ];
          prints = [ "a.nix': 3" ];
        };
        a-boolean = {
          type = n.int;
          defs = [ (at "a.nix" true) ];
          prints = [ "a.nix': true" ];
        };
        null = {
          type = n.str;
          defs = [ (at "a.nix" null) ];
          prints = [ "a.nix': null" ];
        };
        a-string-as-its-kind = {
          type = n.enum [
            "tcp"
            "udp"
          ];
          defs = [ (at "a.nix" "icmp") ];
          prints = [ "a.nix': <a string>" ];
        };
        a-string-that-is-not-utf-8-as-its-kind = {
          type = n.int;
          defs = [ (at "a.nix" (builtins.substring 0 1 "é")) ];
          prints = [ "a.nix': <a string>" ];
        };
        a-set-as-its-kind-unread = {
          type = n.str;
          defs = [ (at "a.nix" { x = abort "read"; }) ];
          prints = [ "a.nix': <a set>" ];
        };
        each-rejected-definition-and-no-other = {
          type = n.str;
          defs = [
            (at "a.nix" 3)
            (at "b.nix" "ok")
            (at "c.nix" 4)
          ];
          prints = [
            "c.nix': 4"
            "a.nix': 3"
          ];
        };
        # nothing is asked of the type, so a name nixpkgs also gives a constructor of its own is only a name
        an-author-type-named-unique = {
          type = nl.mkOptionType {
            name = "unique";
            check = builtins.isString;
          };
          defs = [ (at "a.nix" 3) ];
          prints = [ "a.nix': 3" ];
        };
        # a location gen makes up for a membership test is an option's name like any other
        an-option-named-stock = {
          at = "<stock>";
          type = n.str;
          defs = [ (at "a.nix" 3) ];
          prints = [ "a.nix': 3" ];
        };
      }
    //
      lib.mapAttrs'
        (name: c: {
          name = "test-${name}-names-the-file-alone";
          value = refused c.read (
            head "o" (c.says or "impossible (empty enum)") + names (c.files or [ "a.nix" ])
          );
        })
        {
          an-ordered-value.read = inGen "o" (n.enum [ ]) [ (at "a.nix" unread) ];
          an-ordered-value-beside-a-plain-one = {
            read = inGen "o" (n.enum [ ]) [
              (at "a.nix" 3)
              (at "b.nix" unread)
            ];
            files = [
              "a.nix"
              "b.nix"
            ];
          };
          an-ordered-value-through-the-public-fold.read = gm.mergeDefs [ "o" ] (n.enum [ ]) [
            (at "a.nix" unread)
          ];
          a-value-handed-to-the-published-merge.read = inGen "o" (over (
            loc: defs: door.merge loc (lazily defs)
          )) [ (at "a.nix" 3) ];
          a-value-handed-to-the-record-fold.read = inGen "o" (over (
            loc: defs: door.mergeDefs loc (lazily defs)
          )) [ (at "a.nix" 3) ];
          # the import door's text for the type and value `an-integer` prints
          an-integer-outside-the-engine = {
            read = inGen "o" (over (gm.mkOptionType n.str).merge) [ (at "a.nix" 3) ];
            says = "string";
          };
        }
    // {
      test-a-nested-description-prints =
        refused
          (gm.evalModuleTree { } [
            { options.den.attributes.p.description = gm.mkOption { type = n.str; }; }
            {
              _file = "a.nix";
              config.den.attributes.p.description = 3;
            }
          ]).config
          (head "den.attributes.p.description" "string" + prints [ "a.nix': 3" ]);
    };
}
