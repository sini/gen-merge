# A construction's certificate (`typeMergeRel.exact`) excuses an operand only where the answer carries it: the
# answer is the operand's own construction (its check witness), or a fresh join, one stating parameters that is no
# operand's own construction. These are the values every declaration admits, served unchanged: one construction
# declared twice, a `//` copy keeping its witness, an author record or a same-name `defineType` beside gen's `int`,
# `number` or `pathLike`, a container relation transplanted onto another container, and a fresh payload join (an
# enum union). The values one declaration's own check rejects are pinned on the error plane (`ci/tests-error.nix`,
# `author-check-certification`).
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  t = genMerge.types;
  np = nixpkgsLib.types;
  gen =
    ts: v:
    let
      x =
        (genMerge.evalModuleTree { } (
          map (ty: { options.x = genMerge.mkOption { type = ty; }; }) ts ++ [ { x = v; } ]
        )).config.x;
    in
    builtins.deepSeq x x;
  isInt = builtins.isInt;
  author = c: {
    name = "int";
    check = c;
    merge = np.int.merge;
  };
  borrowing = c: np.mkOptionType (author c) // { inherit (t.int) typeMergeRel; };
  auth = author (v: isInt v && v < 3);
  T = t.defineType auth;
  Tc = t.defineType (author (v: isInt v && v != 4));
  Td = t.defineType (author (v: isInt v && v != 7));
  bn =
    np.mkOptionType {
      inherit (t.number) name;
      check = v: v != 1;
      inherit (t.number) merge;
    }
    // {
      inherit (t.number) typeMergeRel;
    };
  bp =
    np.mkOptionType {
      inherit (t.pathLike) name;
      check = v: v != "s";
      inherit (t.pathLike) merge;
    }
    // {
      inherit (t.pathLike) typeMergeRel;
    };
  tn = t.defineType {
    inherit (t.number) name;
    check = v: v != 1;
    inherit (t.number) merge;
  };
  tpl = t.defineType {
    inherit (t.pathLike) name;
    check = v: v != "s";
    inherit (t.pathLike) merge;
  };
  gl = t.listOf t.int;
  px = t.listOf (t.defineType (author (v: v != 3))) // {
    inherit (gl) typeMergeRel;
  };
  px4 = t.listOf (t.defineType (author (v: isInt v && v != 4))) // {
    inherit (gl) typeMergeRel;
  };
in
{
  flake.tests.author-check-certification = {
    test-a-borrowed-relation-serves-a-value-every-check-admits = {
      expr = gen [
        t.int
        (borrowing (v: isInt v && v < 3))
      ] 1;
      expected = 1;
    };
    test-a-borrowed-relation-through-definetype-serves-a-value-its-check-admits = {
      expr = gen [ (t.defineType (borrowing (v: isInt v && v < 3))) ] 1;
      expected = 1;
    };
    test-a-same-name-definetype-serves-a-value-every-check-admits = {
      expr = gen [
        T
        t.int
      ] 1;
      expected = 1;
    };
    test-two-same-name-definetypes-serve-a-value-both-checks-admit = {
      expr = gen [
        Tc
        Td
      ] 1;
      expected = 1;
    };
    test-gen-int-and-its-description-copy-serve-as-one-construction = {
      expr = gen [
        t.int
        (t.int // { description = "an int"; })
      ] 1;
      expected = 1;
    };
    test-a-definetype-and-its-description-copy-serve-as-one-construction = {
      expr = gen [
        T
        (T // { description = "d"; })
      ] 1;
      expected = 1;
    };
    test-two-borrowed-relations-serve-a-value-both-author-checks-admit = {
      expr = gen [
        (borrowing (v: isInt v && v != 7))
        (borrowing (v: isInt v && v != 4))
      ] 1;
      expected = 1;
    };
    test-a-borrowed-number-relation-serves-a-value-every-check-admits-after-gen-number = {
      expr = gen [
        t.number
        bn
      ] 2;
      expected = 2;
    };
    test-a-borrowed-number-relation-serves-a-value-every-check-admits-before-gen-number = {
      expr = gen [
        bn
        t.number
      ] 2;
      expected = 2;
    };
    test-a-borrowed-pathlike-relation-serves-a-value-every-check-admits = {
      expr = gen [
        bp
        t.pathLike
      ] "t";
      expected = "t";
    };
    test-a-same-name-definetype-serves-a-value-every-check-admits-before-gen-number = {
      expr = gen [
        tn
        t.number
      ] 2;
      expected = 2;
    };
    test-a-same-name-definetype-serves-a-value-every-check-admits-before-gen-pathlike = {
      expr = gen [
        tpl
        t.pathLike
      ] "t";
      expected = "t";
    };
    test-a-transplanted-container-relation-serves-a-value-both-element-checks-admit = {
      expr =
        gen
          [
            gl
            px
          ]
          [ 1 ];
      expected = [ 1 ];
    };
    test-two-transplanted-container-relations-serve-a-value-both-element-checks-admit = {
      expr =
        gen
          [
            px
            px4
          ]
          [ 1 ];
      expected = [ 1 ];
    };
    # a fresh payload join: nixpkgs' union of two same-name enums
    test-an-enum-union-serves-a-value-only-the-later-admits = {
      expr = gen [
        (t.enum "e" [ "a" ])
        (t.enum "e" [
          "a"
          "b"
        ])
      ] "b";
      expected = "b";
    };
    test-gen-number-and-its-description-copy-serve-as-one-construction = {
      expr = gen [
        t.number
        (t.number // { description = "d"; })
      ] 1.5;
      expected = 1.5;
    };
  };
}
