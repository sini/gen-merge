# WHAT A HELD STEP OWES ITS HELD RECORD under nixpkgs' own `evalModules` (ADR-0039 THE MEET: every declaration already
# folded stays owed at every later step, by its check only, never its accumulated carrier's check). nixpkgs folds a
# redeclared option by asking each accumulated type's `typeMerge`; where the accumulated type is a held record
# (`lib/interface.nix` `metWith`, the hold), the next step owes it by its DEBT, the declarations it folded, and holds it
# by its unchecked fold. Owed by its own check instead, the record conjoins its join's, and each later step re-enters
# every earlier join once more (the process plane's `held-chain-cost` reads that cost).
#
# Each row declares one option over the listed types and defines one value. The words are spelled by letter, in
# declaration order:
#   A  nixpkgs `listOf` over gen's `int`
#   B  gen `listOf` over gen's `int`
#   C  nixpkgs `listOf` over a checked int (rejects 7)
#   N  nixpkgs `listOf int`
#   U  nixpkgs `listOf` over an author leaf stating a relation gen did not construct, through the door (rejects 5)
#   G  gen `listOf` over such a leaf (rejects 11): the step that forms the hold
# and, for the met chain (`meetOf`'s `[ met ]`): `a` gen `listOf int`, `K` nixpkgs `listOf` over a checked int (rejects
# 5) and `c` its door copy, `D` nixpkgs `listOf` over a checked int (rejects 7), `W` nixpkgs `addCheck` over `listOf
# int` admitting lists shorter than two, `Z` nixpkgs `listOf (ints.between 0 10)`.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  gt = gm.types;
  nl = nixpkgsLib;
  np = nl.types;
  inherit (builtins) deepSeq tryEval;
  # an author leaf named `int` whose relation is its own (`typeMergeRel`, no `exact` witness), through the door
  author =
    ok:
    gm.mkOptionType (
      nl.mkOptionType {
        name = "int";
        check = x: builtins.isInt x && ok x;
        merge = nl.mergeEqualOption;
        functor = np.defaultFunctor "int";
      }
      // {
        typeMergeRel =
          o: if (o.name or null) == "int" then { merged = gt.int; } else { refused = "not an int"; };
      }
    );
  short = l: builtins.isList l && builtins.length l < 2;
  member = {
    A = np.listOf gt.int;
    B = gt.listOf gt.int;
    C = np.listOf (np.addCheck np.int (x: x != 7));
    N = np.listOf np.int;
    U = np.listOf (author (x: x != 5));
    G = gt.listOf (author (x: x != 11));
    a = gt.listOf gt.int;
    c = gm.mkOptionType (np.listOf (np.addCheck np.int (x: x != 5)));
    K = np.listOf (np.addCheck np.int (x: x != 5));
    D = np.listOf (np.addCheck np.int (x: x != 7));
    W = np.addCheck (np.listOf np.int) short;
    Z = np.listOf (np.ints.between 0 10);
  };
  # a word's members, one letter each
  spell =
    w: builtins.concatMap (x: if builtins.isList x then x else [ ]) (builtins.split "([A-Za-z])" w);
  read =
    w: v:
    let
      x =
        (nl.evalModules {
          modules = map (c: { options.x = nl.mkOption { type = member.${c}; }; }) (spell w) ++ [ { x = v; } ];
        }).config.x;
      r = tryEval (deepSeq x x);
    in
    if r.success then r.value else "REFUSED";
  grid =
    v: ws:
    builtins.listToAttrs (
      map (w: {
        name = w;
        value = read w v;
      }) ws
    );
  every =
    val: ws:
    builtins.listToAttrs (
      map (w: {
        name = w;
        value = val;
      }) ws
    );
  # the words of four declarations ending in the hold-forming `G`: every order of three of A, C, N, U before it
  rejects11 = [
    "ACNG"
    "ACUG"
    "ANCG"
    "ANUG"
    "AUCG"
    "AUNG"
    "CANG"
    "CAUG"
    "CNAG"
    "CNUG"
    "CUAG"
    "CUNG"
    "NACG"
    "NAUG"
    "NCAG"
    "NCUG"
    "NUAG"
    "NUCG"
    "UACG"
    "UANG"
    "UCAG"
    "UCNG"
    "UNAG"
    "UNCG"
  ];
  rejects5 = [
    "ACUG"
    "ANUG"
    "CAUG"
    "CNUG"
    "NAUG"
    "NCUG"
  ];
  rejects7 = [
    "ANCG"
    "AUCG"
    "NACG"
    "NUCG"
    "UACG"
    "UNCG"
  ];
  # the same hold beside a gen container over gen's `int` (B)
  beside11 = [
    "ABNG"
    "ABUG"
    "BANG"
    "BAUG"
    "BNAG"
    "BNUG"
    "BUAG"
    "BUNG"
    "NBAG"
    "NBUG"
    "UBAG"
    "UBNG"
  ];
  beside5 = [
    "ABUG"
    "AGUB"
    "ANUB"
    "BAUG"
    "BNUG"
    "GAUB"
    "GNUB"
    "NAUB"
    "NBUG"
    "NGUB"
  ];
  # the met chain: a checked element (K or its door copy c, rejects 5; D, rejects 7) before gen's list
  met5 = [
    "ZKca"
    "ZDKa"
    "ZDca"
    "ZNKa"
    "ZNca"
    "ZWKa"
    "ZWca"
    "ZcKa"
    "KZca"
    "KDca"
    "KNca"
    "KWca"
    "DZKa"
    "DZca"
    "DKca"
    "DNKa"
    "DNca"
    "DWKa"
    "DWca"
    "DcKa"
    "NZKa"
    "NZca"
    "NKca"
    "NDKa"
    "NDca"
    "NWKa"
    "NWca"
    "NcKa"
    "WZKa"
    "WZca"
    "WKca"
    "WDKa"
    "WDca"
    "WNKa"
    "WNca"
    "WcKa"
    "cZKa"
    "cDKa"
    "cNKa"
    "cWKa"
  ];
  met7 = [
    "ZKDa"
    "ZNDa"
    "ZWDa"
    "ZcDa"
    "KZDa"
    "KNDa"
    "KWDa"
    "KcDa"
    "NZDa"
    "NKDa"
    "NWDa"
    "NcDa"
    "WZDa"
    "WKDa"
    "WNDa"
    "WcDa"
    "cZDa"
    "cKDa"
    "cNDa"
    "cWDa"
  ];
in
{
  flake.tests.held-step-debt = {
    # RED (24 words serve [ 11 ], 6 serve [ 5 ], 6 serve [ 7 ]) where a held step owes its held record by nothing: the
    # record's join, nixpkgs' list, owes no declaration, so the hold-forming declaration and every earlier one are
    # owed through the held record alone
    test-a-held-step-owes-every-earlier-declaration = {
      expr = {
        v11 = grid [ 11 ] rejects11;
        v5 = grid [ 5 ] rejects5;
        v7 = grid [ 7 ] rejects7;
      };
      expected = {
        v11 = every "REFUSED" rejects11;
        v5 = every "REFUSED" rejects5;
        v7 = every "REFUSED" rejects7;
      };
    };
    # RED (12 words serve [ 11 ], 10 serve [ 5 ]) where a held step owes its held record by nothing: beside a gen
    # container over gen's `int` too, every earlier declaration is owed through the held record
    test-a-held-step-beside-a-gen-container-owes-every-earlier-declaration = {
      expr = {
        v11 = grid [ 11 ] beside11;
        v5 = grid [ 5 ] beside5;
      };
      expected = {
        v11 = every "REFUSED" beside11;
        v5 = every "REFUSED" beside5;
      };
    };
    # the control: the value every declaration admits is served at every word above
    test-control-a-held-step-serves-what-every-declaration-admits = {
      expr = grid [ 3 ] (rejects11 ++ beside11 ++ beside5);
      expected = every [ 3 ] (rejects11 ++ beside11 ++ beside5);
    };
    # RED (40 words serve [ 5 ], 20 serve [ 7 ]) where a met record no longer owes the met chain (`meetOf`'s `[ met ]`), which this
    # unit leaves in place: the element a declaration rejects is refused
    test-a-met-record-still-owes-its-met-chain = {
      expr = {
        v5 = grid [ 5 ] met5;
        v7 = grid [ 7 ] met7;
      };
      expected = {
        v5 = every "REFUSED" met5;
        v7 = every "REFUSED" met7;
      };
    };
  };
}
