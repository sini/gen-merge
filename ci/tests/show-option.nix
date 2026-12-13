# `showOption` is nixpkgs' `lib.options.showOption`, segment for segment: an identifier prints bare,
# anything else (a dot, a space, a leading digit, a keyword, `listOf`'s `[definition n-entry m]`)
# prints as a string literal with `$` escaped, and the placeholders `*` and `<...>` print bare.
{ genMerge, nixpkgsLib, ... }:
let
  segments = [
    "plain"
    "with-dash_and'prime"
    "dotted.key"
    "spaced key"
    "[definition 1-entry 1]"
    "*"
    "<name>"
    "0"
    "in"
    "inherit"
    ""
    "a$b"
    "q\"uote\\back"
  ];
  paths = map (s: [ s ]) segments ++ [
    [
      "s"
      "[definition 2-entry 1]"
      "a"
    ]
    [
      "a"
      "b.c"
    ]
    [
      "a.b"
      "c"
    ]
    [ ]
    # placeholders inside a path, a placeholder holding a dot, and two segments that only join into one
    [
      "a"
      "*"
      "<name>"
      "b"
    ]
    [
      "<a.b>"
      "c"
    ]
    [
      "<a"
      "b>"
    ]
    [
      "a/b"
      "c"
    ]
  ];
  # Each loc beside the text the base rendering (every segment through `showPart`) printed for it: plain
  # identifier paths, which take the join, and every shape that falls back (a keyword alone or inside a path, a
  # dotted, quoted, empty or non-ASCII segment, a leading digit or `-`, `*`, `<name>`, `$`, the empty path).
  corpus = [
    {
      loc = [ ];
      shown = "";
    }
    {
      loc = [ "s" ];
      shown = "s";
    }
    {
      loc = [
        "a"
        "b"
      ];
      shown = "a.b";
    }
    {
      loc = [
        "a"
        "b.c"
      ];
      shown = "a.\"b.c\"";
    }
    {
      loc = [
        "a"
        "if"
      ];
      shown = "a.\"if\"";
    }
    {
      loc = [ "if" ];
      shown = "\"if\"";
    }
    {
      loc = [
        "a"
        "with"
        "b"
      ];
      shown = "a.\"with\".b";
    }
    {
      loc = [
        "iff"
        "inn"
      ];
      shown = "iff.inn";
    }
    {
      loc = [
        "a"
        "*"
        "b"
      ];
      shown = "a.*.b";
    }
    {
      loc = [
        "<name>"
        "x"
      ];
      shown = "<name>.x";
    }
    {
      loc = [
        "a"
        "<n>"
      ];
      shown = "a.<n>";
    }
    {
      loc = [ "a b" ];
      shown = "\"a b\"";
    }
    {
      loc = [ "$x" ];
      shown = "\"\\$x\"";
    }
    {
      loc = [ "a$b" ];
      shown = "\"a\\$b\"";
    }
    {
      loc = [
        "_a"
        "a'"
        "a-b"
      ];
      shown = "_a.a'.a-b";
    }
    {
      loc = [ "1a" ];
      shown = "\"1a\"";
    }
    {
      loc = [
        "a"
        ""
        "b"
      ];
      shown = "a.\"\".b";
    }
    {
      loc = [ "" ];
      shown = "\"\"";
    }
    {
      loc = [
        "a"
        "1"
      ];
      shown = "a.\"1\"";
    }
    {
      loc = [
        "a"
        "b"
        "c"
        "d"
      ];
      shown = "a.b.c.d";
    }
    {
      loc = [ "or" ];
      shown = "\"or\"";
    }
    {
      loc = [
        "a"
        "rec"
      ];
      shown = "a.\"rec\"";
    }
    {
      loc = [
        "A"
        "Z9"
      ];
      shown = "A.Z9";
    }
    {
      loc = [ "a." ];
      shown = "\"a.\"";
    }
    {
      loc = [ ".a" ];
      shown = "\".a\"";
    }
    {
      loc = [ "a.." ];
      shown = "\"a..\"";
    }
    {
      loc = [ "-a" ];
      shown = "\"-a\"";
    }
    {
      loc = [ "a\"b" ];
      shown = "\"a\\\"b\"";
    }
    {
      loc = [
        "assert"
        "else"
        "in"
        "inherit"
        "let"
        "then"
      ];
      shown = "\"assert\".\"else\".\"in\".\"inherit\".\"let\".\"then\"";
    }
    {
      loc = [
        "x"
        "elsewhere"
      ];
      shown = "x.elsewhere";
    }
    {
      loc = [ "é" ];
      shown = "\"é\"";
    }
  ];
in
{
  flake.tests.show-option = {
    test-show-option-is-nixpkgs-show-option = {
      expr = map genMerge.showOption paths;
      expected = map nixpkgsLib.showOption paths;
    };
    test-show-option-renders-the-corpus-as-the-base-did = {
      expr = map (c: genMerge.showOption c.loc) corpus;
      expected = map (c: c.shown) corpus;
    };
  };
}
