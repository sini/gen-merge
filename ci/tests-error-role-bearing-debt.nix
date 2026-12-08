# The control half of `tests/role-bearing-debt.nix`'s ORDER cell: in these words the listed form forces the aborting door
# A first, so they abort on every arm. That the abort is reached is what makes the cell's "R" words a reading of the
# forcing order rather than of a check that never runs.
{ genMerge, nixpkgsLib, ... }:
let
  gm = genMerge;
  np = nixpkgsLib.types;
  ab = np.listOf (
    np.enum [
      "a"
      "b"
    ]
  );
  W =
    gm.types.listOf (
      np.enum [
        "a"
        "b"
      ]
    )
    // {
      check = v: builtins.length v < 2;
    };
  A = i: gm.mkOptionType (np.addCheck ab (_: abort "role-bearing-debt control A${toString i}"));
  read =
    tys:
    builtins.deepSeq
      (gm.evalModuleTree { } (
        map (t: { options.o = gm.mkOption { type = t; }; }) tys
        ++ [
          {
            config.o = [
              "a"
              "a"
            ];
          }
        ]
      )).config.o
      null;
in
{
  flake.testsError.role-bearing-debt = {
    test-WA-forces-the-aborting-door-first = {
      expr = read [
        W
        (A 1)
      ];
      expectedError = {
        type = "Abort";
        msg = "role-bearing-debt control A1";
      };
    };
    test-AWA-forces-the-aborting-door-first = {
      expr = read [
        (A 0)
        W
        (A 2)
      ];
      expectedError = {
        type = "Abort";
        msg = "role-bearing-debt control A2";
      };
    };
  };
}
