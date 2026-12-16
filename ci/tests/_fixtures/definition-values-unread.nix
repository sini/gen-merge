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
}
