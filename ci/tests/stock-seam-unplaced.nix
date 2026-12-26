# THE STOCK DOOR'S DEMAND JUDGEMENT AT A POSITION ITS FRONTIER CANNOT PLACE: what is still served. On the replacement
# bar's bridge (`modules-sh-lib.nix`) a v2 record the frontier does not walk (its functor names no forwarding row:
# here nixpkgs' `either vc int` and `attrsOf vc` with the functor renamed `w`), holding a `//' copy `vc` whose
# `verify' rejects "a", is judged at demand (`judgedAt`, `lib/interface.nix`): a value read below it is refused by
# name (`../tests-error/stock-seam-unplaced.nix`), and a value nobody reads is served as nixpkgs serves it. So these
# cells read around the refused position and compare with nixpkgs' own `evalModules` on the same modules:
#   - the option itself unread, beside a plain option that is read, at the root, below `coercedTo`, and over a renamed
#     `attrsOf`;
#   - the keys of a `lazyAttrsOf` over the renamed record, with a thrower beside them (the elements are never forced);
#   - the refusal is catchable (`tryEval` contains it).
# And one recorded OPEN DEFECT, pinned as it stands and never asserted correct (R2): a recognised `either` whose merge
# is overridden by its swapped twin's (`either vd2 vc // { merge = (either vc vd2).merge; }`), below `coercedTo`. The
# frontier re-derives the member from the stated order and chooses `vd2`, where the record's own fold chooses `vc`,
# whose copy rejects "a": the value is served with the copy unread. Nothing on the record says its fold departs from
# its stated structure, so neither the frontier nor its refusal can see it; it stays an open defect beside the narrow
# defer of `// { merge = …; }` identification, until a construction couples a record's fold to its stated structure
# without trusting a copyable assertion. The cells pin today's serve so that a change to it is seen; they are not
# parity and not a guarantee.
# Which defect each cell answers to, each seed applied alone (in `lib/interface.nix`):
#   unplaced-served      the refusal withdrawn, the record's value returned unread: the catchable cell
#   eager-refusal        the unplaceable record refused when its type is completed, not when a value is read: the keys
#   sibling-forced       a container's elements forced when the container is read: the keys
#   refusal-uncatchable  the refusal an abort: the catchable cell
#   choice-lost          the `either` member taken from the stated order, not the fold's choice: the R2 serve
#   r2-refused           the stock door's demand judgement withdrawn (the type-time refusal back): both R2 cells, the keys
#   table-row-added      a row added to the forwarding table and not to `judgedAt`'s comparison: the rows cell
# The three unread-option cells red under none of these: an option nobody reads is never completed, on every arm
# measured, the pre-demand engine's included; they hold that boundary and are not this change's discriminators.
{
  interface,
  modulesShLib,
  nixpkgsLib,
  ...
}:
let
  N = nixpkgsLib;
  L = modulesShLib;
  fixtures = L: rec {
    t = L.types;
    vc =
      t.enum [
        "a"
        "b"
      ]
      // {
        verify = v: if v == "a" then "rejected by the copy" else null;
      };
    e = t.either vc t.int;
    # the renamed records: the frontier walks no constructor named `w`
    ew = e // {
      name = "w";
      functor = e.functor // {
        name = "w";
      };
    };
    a = t.attrsOf vc;
    aw = a // {
      name = "w";
      functor = a.functor // {
        name = "w";
      };
    };
    ct = t.coercedTo t.int toString;
    vd2 = t.enum [
      "a"
      "b"
      "z"
    ];
    # R2: a recognised `either` whose fold is its swapped twin's
    sn = t.either vd2 vc // {
      merge = (t.either vc vd2).merge;
    };
  };
  # `o` of the type under test, defined; `s` a plain string beside it; only `s` is read
  beside =
    L: type: def:
    (L.evalModules {
      modules = [
        {
          options.o = L.mkOption { inherit type; };
          options.s = L.mkOption { type = L.types.str; };
          config.o = def;
          config.s = "s";
        }
      ];
    }).config.s;
  value =
    L: type: def:
    (L.evalModules {
      modules = [
        {
          options.o = L.mkOption { inherit type; };
          config.o = def;
        }
      ];
    }).config.o;
  # the same reading on both engines, the bridge's against nixpkgs'
  both = f: {
    expr = f L (fixtures L);
    expected = f N (fixtures N);
  };
in
{
  flake.tests.stock-seam-unplaced = {
    test-an-unplaceable-option-unread-beside-a-read-one-serves = both (L: x: beside L x.ew "a");
    test-an-unplaceable-option-below-coercedTo-unread-beside-a-read-one-serves = both (
      L: x: beside L (x.ct x.ew) "a"
    );
    test-a-renamed-attrsOf-below-coercedTo-unread-beside-a-read-one-serves = both (
      L: x:
      beside L (x.ct x.aw) {
        k = "a";
      }
    );
    # the keys are read and no element is: the thrower beside `k` is never forced, and nor is `k`'s refusal
    test-the-keys-of-a-lazyAttrsOf-over-an-unplaceable-record-serve-with-a-thrower-beside = both (
      L: x:
      builtins.attrNames (
        value L (x.ct (x.t.lazyAttrsOf x.ew)) {
          k = "a";
          p = throw "sibling forced";
        }
      )
    );
    # the bridge refuses where nixpkgs serves, and the refusal is contained by `tryEval`; nixpkgs' own arm serves
    test-the-refusal-at-an-unplaceable-position-is-catchable = {
      expr = (builtins.tryEval (builtins.deepSeq (value L (fixtures L).ew "a") null)).success;
      expected = false;
    };
    test-the-catchable-cells-nixpkgs-arm-serves = {
      expr = (builtins.tryEval (builtins.deepSeq (value N (fixtures N).ew "a") null)).success;
      expected = true;
    };
    # the eight rows `judgedAt` (`lib/interface.nix`) compares in place for cost: a row added to the forwarding table
    # reds this cell, and is added to `judgedAt`'s comparison with it
    test-the-rows-judgedAt-compares-are-the-forwarding-tables = {
      expr = builtins.attrNames interface.sameValue.foreignForwarding;
      expected = [
        "attrListOf"
        "attrTag"
        "attrsWith"
        "coercedTo"
        "functionTo"
        "listOf"
        "nullOr"
        "unique"
      ];
    };
    # R2, OPEN DEFECT (not correct, not parity): today's serve, pinned as a literal, with the copy that rejects "a"
    # unread; the correct outcome is the copy's refusal, which nothing on the record lets the frontier reach
    test-r2-open-defect-a-merge-override-at-a-recognised-either-is-served-unread = {
      expr = value L ((fixtures L).ct (fixtures L).sn) "a";
      expected = "a";
    };
    test-r2-open-defect-its-admitted-twin-is-served = {
      expr = value L ((fixtures L).ct (fixtures L).sn) "b";
      expected = "b";
    };
  };
}
