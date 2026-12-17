# What a foreign type's refusal prints of the definitions its check rejected. Where the engine folds the type it has read
# each value, and prints an integer, a Boolean, null or a short printable ASCII string, and the kind of anything else. A value nothing is known to have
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
  long = k: lib.concatStrings (lib.genList (_: "x") k);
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
        a-string = {
          type = n.enum [
            "tcp"
            "udp"
          ];
          defs = [ (at "a.nix" "icmp") ];
          prints = [ "a.nix': \"icmp\"" ];
        };
        a-string-escaped = {
          type = n.int;
          defs = [ (at "a.nix" "a\"b\\c \${d}") ];
          prints = [ "a.nix': \"a\\\"b\\\\c \${d}\"" ];
        };
        a-string-of-200-characters = {
          type = n.int;
          defs = [ (at "a.nix" (long 200)) ];
          prints = [ "a.nix': \"${long 200}\"" ];
        };
        a-longer-string-as-its-kind = {
          type = n.int;
          defs = [ (at "a.nix" (long 201)) ];
          prints = [ "a.nix': <a string>" ];
        };
        a-string-with-a-control-character-as-its-kind = {
          type = n.int;
          defs = [
            (at "a.nix" "icmp\n")
            (at "b.nix" (builtins.fromJSON ''"\u001b[31m"''))
          ];
          prints = [
            "b.nix': <a string>"
            "a.nix': <a string>"
          ];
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
        # nixpkgs' `deferred-module.nix`: the file of a definition taken through an option named `default`
        a-definition-taken-through-another-option = {
          type = n.enum [ ];
          defs = [ (at "a.nix, via option default" "bogus") ];
          prints = [ "a.nix, via option default': \"bogus\"" ];
        };
      }
    //
      lib.mapAttrs'
        (name: c: {
          name = "test-${name}-names-the-file-alone";
          value = refused c.read (
            head (c.loc or "o") (c.says or "impossible (empty enum)") + names (c.files or [ "a.nix" ])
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
          an-ordered-option-default.read =
            (gm.evalModuleTree { } [
              {
                _file = "a.nix";
                options.o = gm.mkOption {
                  type = n.enum [ ];
                  default = unread;
                };
              }
            ]).config;
          # a name gen makes up for a membership test's path: an option given it loses its values, never its refusal
          an-option-named-stock = {
            loc = "<stock>";
            read = inGen "<stock>" n.str [ (at "a.nix" 3) ];
            says = "string";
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
      # the option's default wins over a definition nobody reads, and is the value read and printed
      test-an-option-default-beside-a-losing-definition-prints =
        refused
          (gm.evalModuleTree { } [
            {
              _file = "a.nix";
              options.o = gm.mkOption {
                type = n.str;
                default = 3;
              };
            }
            {
              _file = "b.nix";
              config.o = nl.mkOverride 1600 (abort "read");
            }
          ]).config
          (head "o" "string" + prints [ "a.nix': 3" ]);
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
