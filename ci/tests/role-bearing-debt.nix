# A ROLE-BEARING DECLARATION IN A FOLD'S DEBT IS OWED IN ONE SET (`lib/interface.nix` `metWith.anything`, `roleBearing`).
# A declaration stating a relation with no `exact` witness and carrying a role (a door over a foreign `addCheck`, built
# fresh per declaration as separate modules write it) is folded into one owed set while the debt node lists no operand.
# Two readings gate it:
#   - ORDER: the set joins only ahead of every listed operand, so the meet forces the owed checks in the order the
#     listed form forced them. W is gen's `listOf` with its check replaced (a witness mismatch, so it stays listed) and
#     rejects two elements; A is a door whose check ABORTS. In each word below the listed form forces W first, so the
#     value is refused by a catchable throw. A set joined behind W would force A first, and the abort is uncatchable
#     (ADR-0025 item 1): the cell then dies instead of reading "R". Words where A is forced first abort on every arm:
#     their control is `../tests-error-role-bearing-debt.nix`.
#   - CONJUNCTION: two role-bearing members with different checks (A refuses two elements, B refuses "b") beside gen's
#     `listOf`. A value is refused exactly when some declaration's check refuses it, so a set that owed only its first
#     member serves what the second refuses.
{ genMerge, nixpkgsLib, ... }:
let
  gm = genMerge;
  gt = gm.types;
  nl = nixpkgsLib;
  np = nl.types;
  ab = np.listOf (
    np.enum [
      "a"
      "b"
    ]
  );
  chars = nl.stringToCharacters;
  read =
    tys: v:
    let
      r = builtins.tryEval (
        builtins.deepSeq
          (gm.evalModuleTree { } (
            map (t: { options.o = gm.mkOption { type = t; }; }) tys ++ [ { config.o = v; } ]
          )).config.o
          true
      );
    in
    if r.success then "S" else "R";
  orderTy = word: {
    W =
      _:
      gt.listOf (
        np.enum [
          "a"
          "b"
        ]
      )
      // {
        check = v: builtins.length v < 2;
      };
    A = i: gm.mkOptionType (np.addCheck ab (_: abort "role-bearing-debt order ${word} A${toString i}"));
    T =
      _:
      gt.listOf (
        np.enum [
          "a"
          "b"
        ]
      );
  };
  spellOrder = word: nl.imap0 (i: c: (orderTy word).${c} i) (chars word);
  orderWords = [
    "AW"
    "AAW"
    "ATW"
    "AWT"
    "AWW"
    "TAW"
    "WAW"
  ];
  conjTy = {
    A = i: gm.mkOptionType (np.addCheck ab (v: i >= 0 && builtins.length v < 2));
    B = i: gm.mkOptionType (np.addCheck ab (v: i >= 0 && !(builtins.elem "b" v)));
    T =
      _:
      gt.listOf (
        np.enum [
          "a"
          "b"
        ]
      );
  };
  wordsOf =
    n:
    if n == 0 then
      [ "" ]
    else
      builtins.concatMap (w: [
        "${w}A"
        "${w}B"
        "${w}T"
      ]) (wordsOf (n - 1));
  conjWords = builtins.filter (
    w:
    builtins.all (c: builtins.elem c (chars w)) [
      "A"
      "B"
      "T"
    ]
  ) (wordsOf 3 ++ wordsOf 4);
  vals = {
    aa = [
      "a"
      "a"
    ];
    b = [ "b" ];
    a = [ "a" ];
  };
  # refused exactly where A (two elements) or B ("b") refuses
  owed = v: if builtins.length v >= 2 || builtins.elem "b" v then "R" else "S";
in
{
  flake.tests.role-bearing-debt = {
    test-a-role-bearing-member-is-forced-where-the-listed-form-forced-it = {
      expr = nl.genAttrs orderWords (
        w:
        read (spellOrder w) [
          "a"
          "a"
        ]
      );
      expected = nl.genAttrs orderWords (_: "R");
    };
    test-every-role-bearing-member-of-the-set-is-owed = {
      expr = nl.genAttrs conjWords (
        w: nl.mapAttrs (_: read (nl.imap0 (i: c: conjTy.${c} i) (chars w))) vals
      );
      expected = nl.genAttrs conjWords (_: nl.mapAttrs (_: owed) vals);
    };
    # the grid's size, so a filter that reads nothing is not a pass: 6 words of length 3 and 36 of length 4
    test-the-conjunction-grid-has-every-word = {
      expr = builtins.length conjWords;
      expected = 42;
    };
  };
}
