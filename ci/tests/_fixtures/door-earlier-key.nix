# A door declared EARLIER than its partner: the fold step's veto against the key agreement (`lib/modules.nix`
# `bandedLeaves`). Each cell is one option declared twice, in the order its name says, with one definition:
#   gen  — the declaration types gen-merge folds;
#   twin — the same declarations built of nixpkgs types alone, which nixpkgs' own `evalModules` folds;
#   defs — the definitions.
# The author closures (`typeMerge`) and the three door shapes are the puvkv panel's:
#   d — a nixpkgs `mkOptionType` named `int` over its own functor `int`, through gen's door (key agrees);
#   e — the same door RENAMED `fnR` over the functor `int` (the type name and the functor name differ);
#   x — the `d` door before a RAW nixpkgs `int` (no gen-native operand in the pair).
# Order: PG declares the door first, GP the gen-native (or raw) partner first.
{ gm, nl }:
let
  np = nl.types;
  gt = gm.types;
  closures = {
    null = _: null;
    compat = f: if f.name == "int" then np.int else null;
    throw = _: throw "tp-throw";
    abort = _: abort "tp-abort";
    abortV = _: np.int // { merge = _: _: abort "tp-abortv"; };
  };
  shapeR =
    c:
    np.mkOptionType {
      name = "fnR";
      check = builtins.isInt;
      functor = np.defaultFunctor "int";
      typeMerge = c;
    };
  shapeF =
    c:
    nl.mkOptionType {
      name = "int";
      check = builtins.isInt;
      merge = nl.mergeEqualOption;
      typeMerge = c;
    };
  partner = {
    d = {
      door = shapeF;
      gen = gt.int;
      twin = np.int;
      v = 4;
    };
    e = {
      door = shapeR;
      gen = gt.int;
      twin = np.int;
      v = 2;
    };
    x = {
      door = shapeF;
      gen = np.int;
      twin = np.int;
      v = 4;
    };
  };
  panel =
    sh: ck: o:
    let
      q = partner.${sh};
      door = q.door closures.${ck};
    in
    {
      gen =
        if o == "GP" then
          [
            q.gen
            (gm.mkOptionType door)
          ]
        else
          [
            (gm.mkOptionType door)
            q.gen
          ];
      twin =
        if o == "GP" then
          [
            q.twin
            door
          ]
        else
          [
            door
            q.twin
          ];
      defs = [ q.v ];
    };
  # a nullary nixpkgs door, named as `name`, through gen's door before `g`
  named =
    name: check: extra: g: n: v:
    let
      door = nl.mkOptionType (
        {
          inherit name check;
          merge = nl.mergeEqualOption;
        }
        // extra
      );
    in
    {
      gen = [
        (gm.mkOptionType door)
        g
      ];
      twin = [
        door
        n
      ];
      defs = [ v ];
    };
  intFunctor = extra: { functor = np.defaultFunctor "int" // extra; };
in
{
  "d/null/PG" = panel "d" "null" "PG";
  "d/throw/PG" = panel "d" "throw" "PG";
  "d/abort/PG" = panel "d" "abort" "PG";
  "e/compat/PG" = panel "e" "compat" "PG";
  "e/null/GP" = panel "e" "null" "GP";
  "e/throw/GP" = panel "e" "throw" "GP";
  "e/abort/GP" = panel "e" "abort" "GP";
  "e/abortV/GP" = panel "e" "abortV" "GP";
  "e/abort/PG" = panel "e" "abort" "PG";
  "e/abortV/PG" = panel "e" "abortV" "PG";
  "d/abort/GP" = panel "d" "abort" "GP";
  "x/abort/PG" = panel "x" "abort" "PG";
  "B/MP-1a" = {
    gen = [
      gt.attrs
      np.attrs
    ];
    twin = [
      np.attrs
      np.attrs
    ];
    defs = [
      { a = 1; }
      { a = 2; }
    ];
  };
  "B/MP-2c/i5" = {
    gen = [
      (gt.either gt.int gt.bool)
      (np.either np.ints.u8 np.bool)
    ];
    twin = [
      (np.either np.int np.bool)
      (np.either np.ints.u8 np.bool)
    ];
    defs = [ 5 ];
  };
  # a nullary door named as a gen CONTAINER key, before that container: the key agrees, so gen's decider answers
  "K2/listOf" = named "listOf" builtins.isList { } (gt.listOf gt.int) (np.listOf np.int) [ 1 ];
  # the guard's conjuncts, one cell each, every door an `int` door whose author relation aborts
  # a door stating a payload (and the relation judging it)
  "C/payload" = named "int" builtins.isInt (
    intFunctor {
      type = _: np.int;
      payload = {
        lo = 0;
      };
      binOp = a: _: a;
    }
    // {
      typeMerge = closures.abort;
    }
  ) gt.int np.int 4;
  # a door stating `wrapped`
  "C/wrapped" = named "int" builtins.isInt (
    intFunctor { wrapped = np.int; }
    // {
      typeMerge = closures.abort;
    }
  ) gt.int np.int 4;
  # a gen-native earlier operand stating no `name`: `keyOf` reads none, so only the presence test on the retained
  # relation tells it from a key-agreeing door
  "C/nameless" = {
    gen = [
      (removeAttrs gt.str [ "name" ])
      gt.int
    ];
    twin = [
      np.str
      np.int
    ];
    defs = [ 4 ];
  };
  # a door before a door: the later operand states its author's relation too
  "C/door-door" = {
    gen = [
      (gm.mkOptionType (shapeF closures.abort))
      (gm.mkOptionType (shapeF closures.compat))
    ];
    twin = [
      (shapeF closures.abort)
      (shapeF closures.compat)
    ];
    defs = [ 4 ];
  };
}
