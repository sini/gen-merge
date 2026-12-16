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
  modules =
    mkOption: type: defs:
    [ { options.o = mkOption { inherit type; }; } ]
    ++ map (d: {
      _file = d.file;
      config.o = d.value;
    }) defs;
  t = genMerge.types;
  at = file: value: { inherit file value; };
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
          "${c.npHead} Definition values:${lib.optionalString (lib.hasInfix "TypeError" c.npHead) " "}${c.values}";
    }) cases
    // {
      # gen types read by nixpkgs' engine, through the `headError` gen publishes
      test-a-gen-union-in-nixpkgs-lists-the-rejected-values =
        refused (inNixpkgs (t.either t.str t.bool) [ (at "a.nix" 3) ])
          "A definition for option `o' is not of type `string or boolean'. TypeError: Definition values: \n- In `a.nix': 3";
      # each definition fits a member and no member takes both: the judgement's reason, then every definition
      test-a-gen-union-refusing-whole-in-nixpkgs-lists-the-definitions =
        refused
          (inNixpkgs (t.either t.str t.bool) [
            (at "a.nix" "s")
            (at "b.nix" true)
          ])
          "A definition for option `o' is not of type `string or boolean'. TypeError: `string' rejects b.nix; `bool' rejects a.nix. Definition values: \n- In `b.nix': true\n- In `a.nix': \"s\"";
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
