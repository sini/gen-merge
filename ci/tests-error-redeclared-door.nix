# One option redeclared through the `mkOptionType` door: WHICH check refuses, by its message (ADR-0039 THE MEET, ADR-0025
# item 1). Each declaration is its own `mkOptionType` call, so the fold's debt grows one form per declaration and every
# later step owes every form. The step decides what it owes from keys carried beside each form, and its `verify` gate
# by a primop presence test, so these cells pin that the owed set, its ORDER and its `verify` gate are main's (`tests/redeclared-door-owed.nix` holds the served values).
#
# - A rejecting `addCheck` at the listed positions of eight: refused with the meet's own message.
# - A foreign `int // { verify }` beside door declarations, rejecting 2 at the listed positions: the message names the
#   rejecting `verify` the merged value reads first, the last declared, so a step that reorders the debt names another.
# - One such `verify` at position k: refused, so a step that loses the debt's `verify` mark serves 2.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  np = nixpkgsLib.types;
  realize =
    tyAt: n:
    let
      v =
        (gm.evalModuleTree { } (
          builtins.genList (i: { options.o = nixpkgsLib.mkOption { type = tyAt (i + 1); }; }) n
          ++ [ { config.o = 2; } ]
        )).config.o;
    in
    builtins.deepSeq v null;
  checked =
    bad: p: gm.mkOptionType (if builtins.elem p bad then np.addCheck np.int (v: v != 2) else np.int);
  verified =
    ks: p:
    if builtins.elem p ks then
      np.int // { verify = v: if v != 2 then null else "rej-${toString p}"; }
    else
      gm.mkOptionType gm.types.int;
  refused = name: expr: msg: {
    inherit name;
    value = {
      inherit expr;
      expectedError = {
        type = "ThrownError";
        inherit msg;
      };
    };
  };
in
{
  flake.testsError.redeclared-door = builtins.listToAttrs (
    map
      (
        bad:
        refused "test-checks-at-${builtins.concatStringsSep "-" (map toString bad)}-of-8-refused"
          (realize (checked bad) 8)
          "^gen-merge: a definition for option `o' is not of type `signed integer'[.] Definition values:\n- In `<unknown-file>':"
      )
      [
        [
          2
          3
        ]
        [
          1
          4
        ]
        [
          2
          5
          7
        ]
        [ 8 ]
      ]
    ++
      map
        (
          c:
          let
            n = builtins.elemAt c 0;
            ks = builtins.elemAt c 1;
          in
          refused
            "test-verifies-at-${builtins.concatStringsSep "-" (map toString ks)}-of-${toString n}-name-rej-${toString (builtins.elemAt c 2)}"
            (realize (verified ks) n)
            "TypeError: rej-${toString (builtins.elemAt c 2)}[.] Definition values: ?\n- In `"
        )
        [
          [
            5
            [
              2
              3
            ]
            3
          ]
          [
            5
            [
              3
              4
            ]
            4
          ]
          [
            5
            [
              2
              3
              4
            ]
            4
          ]
          [
            5
            [
              1
              2
            ]
            2
          ]
          [
            5
            [
              1
              4
            ]
            4
          ]
          [
            16
            [
              2
              3
            ]
            3
          ]
          [
            16
            [
              3
              4
            ]
            4
          ]
          [
            16
            [
              2
              3
              4
            ]
            4
          ]
          [
            16
            [
              8
              9
            ]
            9
          ]
          [
            16
            [
              2
              15
            ]
            15
          ]
          [
            16
            [
              14
              15
              16
            ]
            16
          ]
        ]
    ++
      map
        (
          c:
          let
            n = builtins.elemAt c 0;
            k = builtins.elemAt c 1;
          in
          refused "test-a-verify-at-${toString k}-of-${toString n}-refused" (realize (verified [
            k
          ]) n) "TypeError: rej-${toString k}[.] Definition values: ?\n- In `"
        )
        [
          [
            5
            1
          ]
          [
            5
            2
          ]
          [
            5
            4
          ]
          [
            5
            5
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
  );
}
