# One option redeclared through the `mkOptionType` door owes every declared check (ADR-0039 THE MEET). Each declaration is
# its own `mkOptionType` call, so the fold's debt grows one form per declaration, and each step decides what it owes from
# facts carried beside each form (`interface.nix` `metWith.anything.elemsOf`): its one-value key. The messages are `../tests-error-redeclared-door.nix`'s.
#
# - Served values: n declarations, every one `int` except position k, which rejects 2; definition 2. Served only where
#   nothing is planted (k = 0); a step dropping a debt form serves 2 at a planted k.
# - The stored key: a step owing its listed forms whole tests the join's one-value key against the keys stored beside them,
#   where main compares `closuresFirst [ o ] o` per form. The two agree because the key stored is that expression over the
#   very form appended, in the same update as the append, and nothing else writes the keys (the empty node states none). No fixture here reaches a join
#   whose key IS a debt form's, so this cell, not a value, pins that arm.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  np = nixpkgsLib.types;
  served =
    tyAt: n:
    let
      v =
        (gm.evalModuleTree { } (
          builtins.genList (i: { options.o = nixpkgsLib.mkOption { type = tyAt (i + 1); }; }) n
          ++ [ { config.o = 2; } ]
        )).config.o;
    in
    (builtins.tryEval (builtins.deepSeq v v)).success;
  checked = k: p: gm.mkOptionType (if p == k then np.addCheck np.int (v: v != 2) else np.int);
  text = builtins.readFile ../../lib/interface.nix;
  count = re: (builtins.length (builtins.split re text) - 1) / 2;
in
{
  flake.tests.redeclared-door-owed =
    builtins.listToAttrs (
      map
        (c: {
          name = "test-n${toString (builtins.elemAt c 0)}-check-at-${toString (builtins.elemAt c 1)}-served-only-unplanted";
          value = {
            expr = served (checked (builtins.elemAt c 1)) (builtins.elemAt c 0);
            expected = builtins.elemAt c 1 == 0;
          };
        })
        [
          [
            4
            0
          ]
          [
            4
            1
          ]
          [
            4
            2
          ]
          [
            4
            4
          ]
          [
            16
            0
          ]
          [
            16
            1
          ]
          [
            16
            2
          ]
          [
            16
            8
          ]
          [
            16
            16
          ]
        ]
    )
    // {
      # a foreign `verify` admitting the definition, beside door declarations: served
      test-an-admitting-verify-beside-door-declarations-is-served = {
        expr = served (
          p: if p == 3 then np.int // { verify = _: null; } else gm.mkOptionType gm.types.int
        ) 5;
        expected = true;
      };
      test-the-stored-key-is-the-appended-forms-own = {
        expr = {
          append = count "mkBefore = d\\.mkBefore [+][+] \\[ x ];\n *keys = \\(d\\.keys or \\[ ]\\) [+][+] \\[ \\(closuresFirst \\[ x ] x\\) ];\n";
          # the node's `keys` are written at that append alone (a linkset's own `keys` are `s.keys ++ [ k ]`)
          writers = count "keys = \\(d\\.keys or";
        };
        expected = {
          append = 1;
          writers = 1;
        };
      };
    };
}
