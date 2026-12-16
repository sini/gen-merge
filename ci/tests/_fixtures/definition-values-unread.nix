# Two definitions of one option whose merged value the type rejects: a.nix is at fault, and b.nix is accepted and
# read by nothing, so that forcing it at all aborts. `first` merges to its first definition.
{ gm, nl }:
let
  first = nl.mkOptionType {
    name = "first";
    merge = _: defs: (builtins.head defs).value;
  };
  copy = first // {
    verify = v: if v == 1 then "not one" else null;
  };
  notOne = gm.types.defineType copy;
  unreadable = abort "forced";
  # a check reading into the value: it rejects `bad`, and asking it about `unaskable` aborts
  lazy = nl.types.lazyAttrsOf nl.types.raw;
  checked = nl.types.addCheck lazy (v: !(v ? bad) && (!(v ? deep) || v.deep == 0));
  unaskable = {
    deep = unreadable;
  };
in
{
  # the sort unwraps an ordered value without reading it: refused by the engine's own passes, then by the merge a
  # door publishes
  ordered = {
    type = copy;
    defs = [
      (nl.mkBefore 1)
      (nl.mkAfter unreadable)
    ];
  };
  ordered-published = {
    type = notOne;
    defs = [
      (nl.mkBefore 1)
      (nl.mkAfter unreadable)
    ];
  };
  # nixpkgs' `coercedTo` hands its final type the coerced definitions, unread and bearing no mark
  coerced = {
    type = nl.types.coercedTo nl.types.attrs (a: a.x) notOne;
    defs = [
      (nl.mkBefore { x = 1; })
      { x = unreadable; }
    ];
  };
  # a redeclaration stating a check asks it of each in turn, the later module's first, and stops at the first
  # rejected: the other is never asked
  stopped = {
    type = [
      checked
      lazy
    ];
    defs = [
      unaskable
      { bad = 1; }
    ];
  };
  # a union refuses by what each member answers, and `nullOr` answers for the null alone
  union = {
    type = gm.types.either (gm.types.nullOr checked) gm.types.str;
    defs = [
      unaskable
      { bad = 1; }
      null
    ];
  };
}
