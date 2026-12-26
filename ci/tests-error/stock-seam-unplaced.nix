# THE STOCK DOOR'S DEMAND JUDGEMENT AT A POSITION ITS FRONTIER CANNOT PLACE: the named refusals. On the replacement
# bar's bridge (`modules-sh-lib.nix`), a v2 record the frontier does not walk (its functor names no forwarding row:
# nixpkgs' `either vc int`, `either vc2 int` and `attrsOf vc` with the functor renamed `w`), holding a `//' copy whose
# `verify' its fold cannot read, is judged at demand (`judgedAt`, `lib/interface.nix`): the frontier states no position
# for the copy in that record's value, so a value read there is refused by name, naming the option and the record,
# rather than served unread; the refusal is raised by the read itself, so an element read refuses and its unread
# sibling is never forced. A value nobody reads is served (`../tests/stock-seam-unplaced.nix`).
#   - R1, the copy rejects the value read: at the root, below `coercedTo`, an element of a `lazyAttrsOf` over the
#     record (its thrower sibling unforced), the member nixpkgs' `either` chose, and a renamed `attrsOf`.
#   - COMPATIBILITY DIFFERENCE V→R, recorded to repair and NOT parity: the same positions read at a value the copy
#     admits (and an `int` the `either` takes). nixpkgs serves each; gen refuses it, because whether the copy owns the
#     position cannot be judged. Each cell is named `compat-difference-…`.
#   - Controls, refused by the copy's own text and unmoved: the outer member chosen exactly (the copy on the frontier
#     beside the unplaceable record), a renamed `attrsOf` at the root (placed by its functor's rebuild), and U's
#     decidable invalid copy below `coercedTo`.
# Which defect each cell answers to, each seed applied alone (in `lib/interface.nix`):
#   unplaced-served      the refusal withdrawn, the record's value returned unread: every R1 and every compat cell
#   eager-refusal        the unplaceable record refused when its type is completed: every R1 and every compat cell
#   refusal-uncatchable  the refusal an abort: every R1 and every compat cell
#   sibling-forced       a container's elements forced when one is read: the thrower cell gives the thrower's text
#   choice-lost          the `either` member taken from the stated order: the outer-copy control and U's invalid copy
#   r2-refused           the stock door's demand judgement withdrawn (the type-time refusal back): every cell but the
#                        renamed `attrsOf` at the root, which its functor's rebuild places on every arm
{
  modulesShLib,
  ...
}:
let
  L = modulesShLib;
  t = L.types;
  vc =
    t.enum [
      "a"
      "b"
    ]
    // {
      verify = v: if v == "a" then "rejected by the copy" else null;
    };
  vc2 =
    t.enum [
      "c"
      "d"
    ]
    // {
      verify = v: if v == "c" then "rejected by the inner copy" else null;
    };
  renamed =
    r:
    r
    // {
      name = "w";
      functor = r.functor // {
        name = "w";
      };
    };
  ew = renamed (t.either vc t.int);
  ew2 = renamed (t.either vc2 t.int);
  aw = renamed (t.attrsOf vc);
  ct = t.coercedTo t.int toString;
  ev =
    type: def:
    (L.evalModules {
      modules = [
        {
          options.o = L.mkOption { inherit type; };
          config.o = def;
        }
      ];
    }).config.o;
  read = v: builtins.deepSeq v v;
  unplaced = loc: {
    type = "ThrownError";
    msg = "^gen-merge: a definition for option `${loc}' cannot be judged: its type `w' holds a `//' copy whose `verify' its fold cannot read [(]it reads the copy's `check', its base's[)], and the stock frontier places no copy below a record whose functor it does not walk, so the value read here is refused rather than served unread[.] Complete the copy with `types[.]defineType', which publishes its `verify' as its `check'$";
  };
  byCopy = loc: {
    type = "ThrownError";
    msg = "^gen-merge: a definition for option `${loc}' is not of the expected type: rejected by the copy$";
  };
in
{
  flake.testsError.stock-seam-unplaced = {
    # R1: the copy rejects the value read
    test-r1-an-unplaceable-record-at-the-root-refuses-by-name = {
      expr = read (ev ew "a");
      expectedError = unplaced "o";
    };
    test-r1-an-unplaceable-record-below-coercedTo-refuses-by-name = {
      expr = read (ev (ct ew) "a");
      expectedError = unplaced "o";
    };
    test-r1-an-unplaceable-element-of-a-lazyAttrsOf-refuses-by-name-where-it-is-read = {
      expr =
        read
          (ev (ct (t.lazyAttrsOf ew)) {
            k = 1;
            p = "a";
          }).p;
      expectedError = unplaced "o";
    };
    # its sibling throws if forced: the refusal is `k`'s own, so `p` was never read
    test-r1-an-unplaceable-element-refuses-with-a-thrower-sibling-unforced = {
      expr =
        read
          (ev (ct (t.lazyAttrsOf ew)) {
            k = "a";
            p = throw "sibling forced";
          }).k;
      expectedError = unplaced "o";
    };
    test-r1-the-either-member-chosen-unplaceable-refuses-by-name = {
      expr = read (ev (ct (t.either vc ew2)) "c");
      expectedError = unplaced "o";
    };
    test-r1-a-renamed-attrsOf-below-coercedTo-refuses-by-name = {
      expr = read (
        ev (ct aw) {
          k = "a";
        }
      );
      expectedError = unplaced "o";
    };
    # COMPATIBILITY DIFFERENCE V→R (recorded to repair, not parity): nixpkgs serves every value below
    test-compat-difference-v-to-r-the-root-records-admitted-value = {
      expr = read (ev ew "b");
      expectedError = unplaced "o";
    };
    test-compat-difference-v-to-r-the-admitted-value-below-coercedTo = {
      expr = read (ev (ct ew) "b");
      expectedError = unplaced "o";
    };
    test-compat-difference-v-to-r-an-admitted-element-of-a-lazyAttrsOf = {
      expr =
        read
          (ev (ct (t.lazyAttrsOf ew)) {
            k = 1;
            p = "b";
          }).p;
      expectedError = unplaced "o";
    };
    test-compat-difference-v-to-r-an-int-element-the-either-takes = {
      expr =
        read
          (ev (ct (t.lazyAttrsOf ew)) {
            k = 1;
            p = "a";
          }).k;
      expectedError = unplaced "o";
    };
    test-compat-difference-v-to-r-the-admitted-value-of-the-either-member-chosen = {
      expr = read (ev (ct (t.either vc ew2)) "d");
      expectedError = unplaced "o";
    };
    test-compat-difference-v-to-r-an-admitted-renamed-attrsOf-below-coercedTo = {
      expr = read (
        ev (ct aw) {
          k = "b";
        }
      );
      expectedError = unplaced "o";
    };
    # controls: the copy's own text, unmoved
    test-control-the-outer-copy-chosen-beside-an-unplaceable-member-refuses-as-the-copy = {
      expr = read (ev (ct (t.either vc ew2)) "a");
      expectedError = byCopy "o";
    };
    test-control-a-renamed-attrsOf-at-the-root-is-placed-by-its-rebuild = {
      expr = read (
        ev aw {
          k = "a";
        }
      );
      expectedError = byCopy "o[.]k";
    };
    test-control-a-decidable-invalid-copy-below-coercedTo-refuses-as-the-copy = {
      expr = read (ev (ct (t.either vc (t.attrsOf t.str))) "a");
      expectedError = byCopy "o";
    };
  };
}
