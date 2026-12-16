# Two definitions of one option whose MERGED value the type rejects: a.nix is at fault and prints, b.nix is
# accepted and aborts when printed. `reason` is the type's own.
{ gm }:
let
  t = gm.types;
  refusing =
    type: p: reason:
    t.defineType (type // { verify = v: if p v then reason else null; });
  unprintable = {
    v = abort "printed";
  };
in
{
  attrs-of-raw = {
    type = refusing (t.attrsOf t.raw) (v: v ? bad) "no bad";
    reason = "no bad";
    defs = [
      { bad = 1; }
      { ok = unprintable; }
    ];
  };
  list-of-raw = {
    type = refusing (t.listOf t.raw) (v: builtins.length v > 2) "at most two";
    reason = "at most two";
    defs = [
      [
        1
        2
      ]
      [ unprintable ]
    ];
  };
  submodule = {
    type = refusing (t.submodule {
      options.a = gm.mkOption {
        type = t.int;
        default = 0;
      };
      options.r = gm.mkOption {
        type = t.raw;
        default = 0;
      };
    }) (v: v.a == 20) "a must not be 20";
    reason = "a must not be 20";
    defs = [
      { a = 20; }
      { r = unprintable; }
    ];
  };
}
