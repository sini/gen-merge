# The message half of `tests/refusal-carry.nix`: a leaf's refusal reads the same text wherever it is thrown, at
# the option's step after a carrying chain handed it up (called and threaded) and where every other fold throws it
# as it judges, and a caller's string `verify` and a primitive's lazy reason read the same.
{
  genMerge,
  genTypes,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  gen =
    ty: defs:
    (gm.evalModuleTree { } (
      [ { options.x = gm.mkOption { type = ty; }; } ] ++ map (v: { x = v; }) defs
    )).config.x;
  nest = n: if n == 0 then genTypes.int else t.nullOr (nest (n - 1));
  def = v: [
    {
      file = "f";
      value = v;
    }
  ];
  boxOf = gm.mkOptionType {
    name = "boxOf";
    check = builtins.isList;
    merge =
      loc: defs: builtins.concatMap (d: map (x: (t.nullOr genTypes.int).merge loc (def x)) d.value) defs;
  };
  evenLeaf = genTypes.typedef' "even" (
    v: if builtins.isInt v && v / 2 * 2 == v then null else "must be even"
  );
  intLeaf = genTypes.typedef' "intish" (v: genTypes.int.verify v);
  int = "expected type 'int' but value \"s\" is of type 'string'[.] Definition values:\n- In `(f|<unknown-file>)': \"s\"$";
  refused = msg: {
    type = "ThrownError";
    inherit msg;
  };
in
{
  flake.testsError.refusal-carry = {
    test-option-called-chain = {
      expr = builtins.deepSeq (gen (nest 3) [ "s" ]) null;
      expectedError = refused "^gen-merge: a definition for option `x' is not of the expected type: ${int}";
    };
    test-option-threaded-chain = {
      expr = builtins.deepSeq (gen (nest 40) [ "s" ]) null;
      expectedError = refused "^gen-merge: a definition for option `x' is not of the expected type: ${int}";
    };
    test-option-threaded-chain-under-mkDefault = {
      expr = builtins.deepSeq (gen (nest 40) [ (gm.mkDefault "s") ]) null;
      expectedError = refused "^gen-merge: a definition for option `x' is not of the expected type: ${int}";
    };
    test-listOf-threaded-chain = {
      expr = builtins.deepSeq (gen (t.listOf (nest 40)) [ [ "s" ] ]) null;
      expectedError = refused "^gen-merge: a definition for option `x\\.\"\\[definition 1-entry 1\\]\"' is not of the expected type: ${int}";
    };
    test-lazyAttrsOf-element = {
      expr = builtins.deepSeq (gen (t.lazyAttrsOf genTypes.int) [ { a = "s"; } ]).a null;
      expectedError = refused "^gen-merge: a definition for option `x\\.a' is not of the expected type: ${int}";
    };
    test-mergeDefs-door = {
      expr = builtins.deepSeq (gm.mergeDefs [ "x" ] (nest 40) (def "s")) null;
      expectedError = refused "^gen-merge: a definition for option `x' is not of the expected type: ${int}";
    };
    test-type-own-fold = {
      expr = builtins.deepSeq ((t.nullOr genTypes.int).mergeDefs [ "x" ] (def "s")) null;
      expectedError = refused "^gen-merge: a definition for option `x' is not of the expected type: ${int}";
    };
    test-type-protocol-merge = {
      expr = builtins.deepSeq ((t.nullOr genTypes.int).merge [ "x" ] (def "s")) null;
      expectedError = refused "^gen-merge: a definition for option `x' is not of the expected type: ${int}";
    };
    test-caller-fold-through-mkOptionType = {
      expr = builtins.deepSeq (gen boxOf [ [ "s" ] ]) null;
      expectedError = refused "^gen-merge: a definition for option `x' is not of the expected type: ${int}";
    };
    test-caller-string-verify = {
      expr = builtins.deepSeq (gen (t.nullOr evenLeaf) [ 3 ]) null;
      expectedError = refused "^gen-merge: a definition for option `x' is not of the expected type: must be even[.] Definition values:\n- In `";
    };
    test-caller-verify-composing-a-primitive = {
      expr = builtins.deepSeq (gen (t.nullOr intLeaf) [ "s" ]) null;
      expectedError = refused "^gen-merge: a definition for option `x' is not of the expected type: ${int}";
    };
    test-copy-restating-verify = {
      expr = builtins.deepSeq (gen (nest 3 // { verify = v: if v == 7 then "seven" else null; }) [
        7
      ]) null;
      expectedError = refused "^gen-merge: a definition for option `x' is not of the expected type: seven[.] Definition values:\n- In `";
    };
  };
}
