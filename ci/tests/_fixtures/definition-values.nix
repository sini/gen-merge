# One option `o` per case, its definitions and the block a refusal of them lists after `Definition values:`,
# which is nixpkgs' own. `gen` is the type this engine runs and `np` its twin under nixpkgs' engine;
# `head` and `npHead` are each engine's sentence before the block, and `good` a value the type takes.
{ gm, nl }:
let
  t = gm.types;
  n = nl.types;
  a = value: {
    file = "a.nix";
    inherit value;
  };
  b = value: {
    file = "b.nix";
    inherit value;
  };
  sub =
    mkSub: mkOpt: type:
    mkSub { options.p = mkOpt { inherit type; }; };
  string = {
    gen = n.str;
    np = n.str;
    head = "a definition for option `o' is not of type `string'.";
    npHead = "A definition for option `o' is not of type `string'.";
    good = "s";
  };
  # the same definitions read by gen's own leaf, which states its reason first
  leaf = reason: {
    gen = t.str;
    head = "a definition for option `o' is not of the expected type: ${reason}.";
  };
  proto = n.enum [
    "tcp"
    "udp"
  ];
  compound = {
    x = [
      1
      { y = "s"; }
    ];
    z = null;
  };
  compoundText = "\n- In `a.nix':\n    {\n      x = [\n        1\n        {\n          y = \"s\";\n    ...";
in
{
  string = string // {
    defs = [ (a 3) ];
    values = "\n- In `a.nix': 3";
  };
  gen-string =
    string
    // leaf "expected type 'string' but value 3 is of type 'int'"
    // {
      defs = [ (a 3) ];
      values = "\n- In `a.nix': 3";
    };
  enum = {
    gen = proto;
    np = proto;
    head = "a definition for option `o' is not of type `one of \"tcp\", \"udp\"'.";
    npHead = "A definition for option `o' is not of type `one of \"tcp\", \"udp\"'.";
    defs = [ (a "icmp") ];
    values = "\n- In `a.nix': \"icmp\"";
    good = "tcp";
  };
  gen-enum = {
    gen = t.enum "proto" [
      "tcp"
      "udp"
    ];
    np = proto;
    head = "a definition for option `o' is not of the expected type: \"icmp\" is not a member of enum 'proto'.";
    npHead = "A definition for option `o' is not of type `one of \"tcp\", \"udp\"'.";
    defs = [ (a "icmp") ];
    values = "\n- In `a.nix': \"icmp\"";
    good = "tcp";
  };
  attrs = string // {
    defs = [ (a compound) ];
    values = compoundText;
  };
  gen-attrs =
    string
    // leaf "expected type 'string' but value { x = …; z = …; } is of type 'set'"
    // {
      defs = [ (a compound) ];
      values = compoundText;
    };
  list = string // {
    defs = [
      (a [
        1
        "b"
      ])
    ];
    values = "\n- In `a.nix':\n    [\n      1\n      \"b\"\n    ]";
  };
  # a placeholder segment prints bare in an option path and quoted in a value
  placeholder-names = string // {
    defs = [
      (a {
        "*" = 1;
        "<name>" = 2;
        "if" = 3;
      })
    ];
    values = "\n- In `a.nix':\n    {\n      \"*\" = 1;\n      \"<name>\" = 2;\n      \"if\" = 3;\n    }";
  };
  two-rejected = string // {
    defs = [
      (a 3)
      (b 4)
    ];
    values = "\n- In `b.nix': 4\n- In `a.nix': 3";
  };
  one-rejected-beside-one-accepted = string // {
    defs = [
      (a 3)
      (b "ok")
    ];
    values = "\n- In `a.nix': 3";
  };
  # a value that throws while it prints is omitted, its file kept
  throwing-value = string // {
    defs = [ (a { bad = throw "nested"; }) ];
    values = "\n- In `a.nix'";
  };
  submodule-leaf = {
    gen = sub t.submodule gm.mkOption n.str;
    np = sub n.submodule nl.mkOption n.str;
    head = "a definition for option `o.p' is not of type `string'.";
    npHead = "A definition for option `o.p' is not of type `string'.";
    defs = [ (a { p = 3; }) ];
    values = "\n- In `a.nix': 3";
    good = {
      p = "s";
    };
  };
  gen-submodule-leaf = {
    gen = sub t.submodule gm.mkOption t.str;
    np = sub n.submodule nl.mkOption n.str;
    head = "a definition for option `o.p' is not of the expected type: expected type 'string' but value 3 is of type 'int'.";
    npHead = "A definition for option `o.p' is not of type `string'.";
    defs = [ (a { p = 3; }) ];
    values = "\n- In `a.nix': 3";
    good = {
      p = "s";
    };
  };
  gen-container = {
    gen = t.listOf t.str;
    np = n.listOf n.str;
    head = "option `o' has definitions `listOf' cannot consume (a.nix).";
    npHead = "A definition for option `o' is not of type `list of string'. TypeError:";
    defs = [ (a 3) ];
    values = "\n- In `a.nix': 3";
    good = [ "s" ];
  };
  gen-union = {
    gen = t.either t.str t.bool;
    np = n.either n.str n.bool;
    head = "option `o' has definitions no single `either' member accepts (`string' rejects a.nix; `bool' rejects a.nix).";
    npHead = "A definition for option `o' is not of type `string or boolean'. TypeError: The option `o` is neither a value of type `string` nor `boolean`,";
    defs = [ (a 3) ];
    values = "\n- In `a.nix': 3";
    good = true;
  };
  # a typedef's own fold: its reason follows the block
  stated-merge = {
    gen = t.typedef {
      merge = _: defs: builtins.foldl' (s: d: s + d.value) 0 defs;
    } "tally" builtins.isInt;
    np = nl.mkOptionType {
      name = "tally";
      check = builtins.isInt;
      merge = _: defs: builtins.foldl' (s: d: s + d.value) 0 defs;
    };
    head = "a definition for option `o' is not of type `tally'.";
    npHead = "A definition for option `o' is not of type `tally'.";
    defs = [
      (a "x")
      (b 2)
    ];
    values = "\n- In `a.nix': \"x\"";
    reason = "\nexpected type 'tally' but value \"x\" is of type 'string'";
    good = 2;
  };
}
