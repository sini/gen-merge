# THE UNREADABLE-`carries` REFUSAL IS ONE TEXT (`lib/carries-text.nix`). Each read that refuses a `carries`
# gen cannot read imports that file inside its `throw`, so the text is written once. This census counts the
# refusal's canonical phrase, as bytes, in every `.nix` file under `lib/`, and holds the count to one, in that
# file: a copy re-inlined at a read reds it. It does not parse Nix and claims nothing about code against
# comments: the phrase stated anywhere is counted, in a string or a comment of either form, so a comment
# restating it verbatim reds the census too, loudly. `purity.nix`'s `stripComments` is not reused: it cuts each
# line at its first `#`, inside a string as well, and does not know block comments.
{ lib, ... }:
let
  libDir = ../../lib;
  phrase = "states a `carries' gen cannot read at";
  # How many times `needle` stands in `text`, read literally; a search, never a `.*x.*` match, which
  # overflows the matcher's stack on a large file.
  occurrences = needle: text: builtins.length (lib.splitString needle text) - 1;
  # Every `.nix` file under `dir`, by its path from there, at any depth.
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
  # The files stating the phrase, with how many times each states it, `read` giving each file's text.
  censusOf =
    read: lib.filterAttrs (_: c: c > 0) (lib.genAttrs (walk libDir) (f: occurrences phrase (read f)));
  readLib = f: builtins.readFile (libDir + "/${f}");
  # One read refusing through the file, and the same read with the refusal written inline as before.
  interfaceSrc = readLib "interface.nix";
  site = "throw (import ./carries-text.nix name \"carries\")";
  reinlined =
    builtins.replaceStrings
      [ site ]
      [
        "throw (\"gen-merge: the option type `\" + name + \"' states a `carries' gen cannot read at `carries'\")"
      ]
      interfaceSrc;
in
{
  flake.tests.carries-text-census = {
    # The census: the phrase stands once in the library, in the text's own file.
    test-the-refusal-phrase-stands-once-in-lib = {
      expr = censusOf readLib;
      expected = {
        "carries-text.nix" = 1;
      };
    };
    # The count is of bytes: a `#` before the phrase inside a quoted literal hides nothing, and the phrase
    # in a block or a line comment is counted, not skipped. Other text is not the phrase.
    test-the-phrase-is-counted-wherever-it-stands = {
      expr = lib.mapAttrs (_: occurrences phrase) {
        hashInQuotedLiteral = "        \"gen-merge: the option type `x#1' states a `carries' gen cannot read at `element'\"\n";
        blockComment = "    /* a read refusing it states a `carries' gen cannot read at `element' */\n";
        lineComment = "    # a read refusing it states a `carries' gen cannot read at `element'\n";
        otherText = "    # a read refusing it states a `carries' gen cannot read\n";
      };
      expected = {
        hashInQuotedLiteral = 1;
        blockComment = 1;
        lineComment = 1;
        otherText = 0;
      };
    };
    # The re-inlining, seeded into `roleOf`'s read: the seed fired (the import site is gone and the phrase
    # stands there), and the census over the seeded library finds the copy.
    test-a-read-with-the-text-re-inlined-is-a-copy = {
      expr = {
        sitesBefore = occurrences site interfaceSrc;
        sitesAfter = occurrences site reinlined;
        seeded = censusOf (f: if f == "interface.nix" then reinlined else readLib f);
      };
      expected = {
        sitesBefore = 1;
        sitesAfter = 0;
        seeded = {
          "carries-text.nix" = 1;
          "interface.nix" = 1;
        };
      };
    };
  };
}
