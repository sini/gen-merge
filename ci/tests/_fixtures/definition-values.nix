# One option `o` per case, its definitions and the block a refusal of them lists after `Definition values:`:
# nixpkgs' own, but for a value holding more than a scalar, which is named by its kind (`npValues` is nixpkgs'). `gen` is the type this engine runs and `np` its twin under nixpkgs' engine;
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
  sub = mkSub: mkOpt: mkSub { options.p = mkOpt { type = n.str; }; };
  string = {
    gen = n.str;
    np = n.str;
    head = "a definition for option `o' is not of type `string'.";
    npHead = "A definition for option `o' is not of type `string'.";
    good = "s";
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
  compoundWhole = "\n- In `a.nix':\n    {\n      x = [\n        1\n        {\n          y = \"s\";\n    ...";
in
{
  string = string // {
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
  attrs = string // {
    defs = [ (a compound) ];
    values = "\n- In `a.nix': <a set>";
    npValues = compoundWhole;
  };
  list = string // {
    defs = [
      (a [
        1
        "b"
      ])
    ];
    values = "\n- In `a.nix': <a list>";
    npValues = "\n- In `a.nix':\n    [\n      1\n      \"b\"\n    ]";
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
  # what a set holds is never read, so a throw in it is neither raised nor, as in nixpkgs, a reason to omit the value
  throwing-value = string // {
    defs = [ (a { bad = throw "nested"; }) ];
    values = "\n- In `a.nix': <a set>";
    npValues = "\n- In `a.nix'";
  };
  submodule-leaf = {
    gen = sub t.submodule gm.mkOption;
    np = sub n.submodule nl.mkOption;
    head = "a definition for option `o.p' is not of type `string'.";
    npHead = "A definition for option `o.p' is not of type `string'.";
    defs = [ (a { p = 3; }) ];
    values = "\n- In `a.nix': 3";
    good = {
      p = "s";
    };
  };
}
