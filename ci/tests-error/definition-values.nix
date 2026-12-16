# A refusal of definitions their type rejects lists each rejected one, file and value, as nixpkgs' does.
# Every case is read on this engine and on nixpkgs', against the one block both must print; the accepted
# twin of each is on the value plane (`tests/definition-values.nix`).
{
  genMerge,
  lib,
  nixpkgsLib,
  ...
}:
let
  cases = import ../tests/_fixtures/definition-values.nix {
    gm = genMerge;
    nl = nixpkgsLib;
  };
  merged = import ../tests/_fixtures/definition-values-merged.nix { gm = genMerge; };
  unread = import ../tests/_fixtures/definition-values-unread.nix {
    gm = genMerge;
    nl = nixpkgsLib;
  };
  modules =
    mkOption: type: defs:
    [ { options.o = mkOption { inherit type; }; } ]
    ++ map (d: {
      _file = d.file;
      config.o = d.value;
    }) defs;
  t = genMerge.types;
  at = file: value: { inherit file value; };
  # an option declared once by each of `types`
  inGenAll =
    types: defs:
    (genMerge.evalModuleTree { } (
      map (type: { options.o = genMerge.mkOption { inherit type; }; }) types
      ++ builtins.tail (modules genMerge.mkOption null defs)
    )).config;
  inGen = type: defs: (genMerge.evalModuleTree { } (modules genMerge.mkOption type defs)).config;
  inNixpkgs =
    type: defs: (nixpkgsLib.evalModules { modules = modules nixpkgsLib.mkOption type defs; }).config;
  refused = config: text: {
    expr = builtins.deepSeq config.o null;
    expectedError = {
      type = "ThrownError";
      # an evaluator printing the error drops a line's trailing space, and nixpkgs' `TypeError` form has one
      msg = "^${
        builtins.replaceStrings [ "values: \n" ] [ "values: ?\n" ] (nixpkgsLib.escapeRegex text)
      }$";
    };
  };
in
{
  flake.testsError.definition-values =
    lib.concatMapAttrs (name: c: {
      "test-${name}-in-gen-lists-the-rejected-values" =
        refused (genMerge.evalModuleTree { } (modules genMerge.mkOption c.gen c.defs)).config
          "gen-merge: ${c.head} Definition values:${c.values}${c.reason or ""}";
      "test-${name}-in-nixpkgs-lists-the-rejected-values" =
        refused (nixpkgsLib.evalModules { modules = modules nixpkgsLib.mkOption c.np c.defs; }).config
          "${c.npHead} Definition values:${lib.optionalString (lib.hasInfix "TypeError" c.npHead) " "}${c.npValues or c.values}";
    }) cases
    # a merged value is at fault: the accepted definition is named and never printed
    // lib.mapAttrs' (name: c: {
      name = "test-${name}-merged-value-names-both-files-and-prints-neither";
      value =
        refused
          (inGen c.type [
            (at "a.nix" (builtins.head c.defs))
            (at "b.nix" (lib.last c.defs))
          ])
          "gen-merge: a definition for option `o' is not of the expected type: ${c.reason}. Definition values:\n- In `b.nix'\n- In `a.nix'";
    }) merged
    # nor read, where nothing had read it before the refusal
    //
      lib.mapAttrs'
        (name: head: {
          name = "test-${name}-merged-value-names-both-files-and-reads-neither";
          value = refused (inGen unread.${name}.type [
            (at "a.nix" (builtins.head unread.${name}.defs))
            (at "b.nix" (lib.last unread.${name}.defs))
          ]) "gen-merge: a definition for option `o' is not of ${head}\n- In `a.nix'\n- In `b.nix'";
        })
        {
          ordered = "the expected type: not one. Definition values:";
          ordered-published = "type `first'. TypeError: not one. Definition values: ";
          coerced = "type `(first) or (attribute set) convertible to it'. TypeError: not one. Definition values: ";
        }
    // {
      test-an-ordered-sole-definition-prints =
        refused (inGen unread.ordered.type [ (at "a.nix" (nixpkgsLib.mkAfter 1)) ])
          "gen-merge: a definition for option `o' is not of the expected type: not one. Definition values:\n- In `a.nix': 1";
      # the only definition is the one at fault, a compound one included
      test-a-merged-value-from-one-definition-prints-it =
        refused (inGen merged.attrs-of-raw.type [ (at "a.nix" { bad = 1; }) ])
          "gen-merge: a definition for option `o' is not of the expected type: no bad. Definition values:\n- In `a.nix': <a set>";
      # no one of several is known to be at fault where the type merged them, scalars included
      test-a-merged-value-from-scalars-names-the-files =
        refused
          (inGen (genMerge.types.defineType (nixpkgsLib.types.commas // { verify = _: "never"; })) [
            (at "a.nix" "x")
            (at "b.nix" "y")
          ])
          "gen-merge: a definition for option `o' is not of the expected type: never. Definition values:\n- In `b.nix'\n- In `a.nix'";
      test-a-gen-leaf-rejecting-agreed-scalars-names-the-files =
        refused
          (inGen t.str [
            (at "a.nix" 3)
            (at "b.nix" 3)
          ])
          "gen-merge: a definition for option `o' is not of the expected type: expected type 'string' but value 3 is of type 'int'. Definition values:\n- In `b.nix'\n- In `a.nix'";
      # a string is quoted as `toJSON` quotes it
      test-a-string-prints-escaped =
        refused
          (inGen nixpkgsLib.types.int [
            (at "a.nix" "q\" b\\ n\n t\t e${builtins.fromJSON ''"\u001b"''} \${x} é")
          ])
          "gen-merge: a definition for option `o' is not of type `signed integer'. Definition values:\n- In `a.nix': \"q\\\" b\\\\ n\\n t\\t e\\u001b \${x} é\"";
      # a union names each of several, and prints a sole one
      test-a-union-never-prints-a-definition-a-member-takes =
        refused
          (inGen (t.either (t.attrsOf t.raw) t.str) [
            (at "a.nix" { v = abort "printed"; })
            (at "b.nix" "s")
          ])
          "gen-merge: option `o' has definitions no single `either' member accepts (`attrsOf' rejects b.nix; `string' rejects a.nix). Definition values:\n- In `b.nix'\n- In `a.nix'";
      test-a-sole-definition-no-member-takes-prints =
        refused (inGen (t.either t.str t.bool) [ (at "a.nix" { x = 1; }) ])
          "gen-merge: option `o' has definitions no single `either' member accepts (`string' rejects a.nix; `bool' rejects a.nix). Definition values:\n- In `a.nix': <a set>";
      test-a-union-reads-no-definition-its-members-did-not =
        refused
          (inGen unread.union.type (
            lib.zipListsWith at [
              "a.nix"
              "b.nix"
              "c.nix"
            ] unread.union.defs
          ))
          "gen-merge: option `o' has definitions no single `either' member accepts (`nullOr' takes null beside a value (c.nix, b.nix, a.nix); `string' rejects c.nix, b.nix, a.nix). Definition values:\n- In `c.nix'\n- In `b.nix'\n- In `a.nix'";
      # a check asked in turn stops at the first it rejects: that one prints, a later one is named and never asked,
      # and one accepted before it is left out
      test-a-stopped-check-prints-the-first-rejected-and-names-the-rest =
        refused
          (inGenAll unread.stopped.type [
            (at "c.nix" (builtins.head unread.stopped.defs))
            (at "b.nix" (lib.last unread.stopped.defs))
            (at "a.nix" { ok = 1; })
          ])
          "gen-merge: a definition for option `o' is not of type `lazy attribute set of raw value'. TypeError: a definition is rejected by the check of another declaration of this option. Definition values: \n- In `b.nix': <a set>\n- In `c.nix'";
      # gen types read by nixpkgs' engine, through the `headError` gen publishes
      test-a-gen-union-in-nixpkgs-lists-the-rejected-values =
        refused (inNixpkgs (t.either t.str t.bool) [ (at "a.nix" 3) ])
          "A definition for option `o' is not of type `string or boolean'. TypeError: Definition values: \n- In `a.nix': 3";
      # each definition fits a member and no member takes both: the judgement names each member's files
      test-a-gen-union-refusing-whole-in-nixpkgs-names-the-files-by-member =
        refused
          (inNixpkgs (t.either t.str t.bool) [
            (at "a.nix" "s")
            (at "b.nix" true)
          ])
          "A definition for option `o' is not of type `string or boolean'. TypeError: `string' rejects b.nix; `bool' rejects a.nix";
      # null beside a value is refused by its files, as nixpkgs' `nullOr` refuses it
      test-a-gen-nullor-mixed-in-nixpkgs-names-the-files =
        refused
          (inNixpkgs (t.nullOr t.str) [
            (at "a.nix" "s")
            (at "b.nix" null)
          ])
          "A definition for option `o' is not of type `null or string'. TypeError: `nullOr' takes null beside a value (b.nix, a.nix)";
      test-a-gen-leaf-verify-in-nixpkgs-lists-the-rejected-values =
        refused
          (inNixpkgs (t.submodule { options.p = genMerge.mkOption { type = t.str; }; }) [
            (at "a.nix" { p = 3; })
          ])
          "gen-merge: a definition for option `o.p' is not of the expected type: expected type 'string' but value 3 is of type 'int'. Definition values:\n- In `a.nix': 3";
    };
}
