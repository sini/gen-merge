# THE LIBRARY INSTANTIATES `lib/priority.nix` ONCE, in `lib/default.nix`, and every reader takes that instance.
# The foreign chain's keyed levels (`threadedForeignWith`) discharge, filter and order each key's definitions
# through modules' `addressedDefs`, handed to interface.nix as a formal, not through a copy of it that
# imports the file again per key. This census counts the import, as bytes, in every `.nix` file under `lib/`
# and holds it to one, in `default.nix`: a copy re-inlined at a read reds it. Like `carries-text-census.nix`
# it does not parse Nix, so the import stated in a comment is counted too.
{ lib, ... }:
let
  libDir = ../../lib;
  needle = "import ./priority.nix";
  occurrences = n: text: builtins.length (lib.splitString n text) - 1;
  walk =
    dir:
    lib.concatLists (
      lib.mapAttrsToList (
        n: type:
        if type == "directory" then
          map (f: "${n}/${f}") (walk (dir + "/${n}"))
        else
          lib.optional (lib.hasSuffix ".nix" n) n
      ) (builtins.readDir dir)
    );
  censusOf =
    read: lib.filterAttrs (_: c: c > 0) (lib.genAttrs (walk libDir) (f: occurrences needle (read f)));
  readLib = f: builtins.readFile (libDir + "/${f}");
  interfaceSrc = readLib "interface.nix";
  site = "value = addressedDefs (map (d: d // { at = [ ]; }) x.defs);";
  # Both keyed levels with their copies written back inline, as before (`replaceStrings` takes every site).
  reinlined =
    builtins.replaceStrings
      [ site ]
      [
        "value = (let priority = import ./priority.nix { inherit prelude; }; in defs: priority.filterOverrides (builtins.concatMap priority.dischargeDefAt defs)) (map (d: d // { at = [ ]; }) x.defs);"
      ]
      interfaceSrc;
in
{
  flake.tests.priority-instance-census = {
    test-priority-is-imported-once-in-lib = {
      expr = censusOf readLib;
      expected = {
        "default.nix" = 1;
      };
    };
    # Both keyed levels read the formal.
    test-both-keyed-levels-read-addressedDefs = {
      expr = occurrences site interfaceSrc;
      expected = 2;
    };
    # The re-inlining, seeded into both keyed levels: the seed fired, and the census finds both copies.
    test-a-keyed-level-with-its-copy-re-inlined-is-a-second-instance = {
      expr = {
        sitesAfter = occurrences site reinlined;
        seeded = censusOf (f: if f == "interface.nix" then reinlined else readLib f);
      };
      expected = {
        sitesAfter = 0;
        seeded = {
          "default.nix" = 1;
          "interface.nix" = 2;
        };
      };
    };
  };
}
