# THE LEAF FOLD KEEPS THE STRING CONTEXTS IT COLLAPSES. `==` ignores string context, so an `==`-equal
# string collapse whose definitions differ in context serves the head with the UNION of every definition's
# context, as Nix's own concatenation does (ADR-0034's quotient rule). The decision stays `==`'s. The fold
# is one at two sites, `lib/modules.nix` `mergeLeaf` (gen's engine) and `lib/interface.nix` `leafFold`
# (what the export publishes to nixpkgs' engine), and every gen leaf that folds by it carries the union.
# The `==` collapse at an agreeing shared attrset key, `lib/modules.nix` `unionAgreeing`, carries it for a
# string at the key (ADR-0034's quotient rule): `attrs`, a check-only `mkOptionType` over attrsets,
# `unspecified`, and an option stating no type in gen's engine. nixpkgs' `//` keeps one definer's.
#
# ★ THE GRID IS THE MOVE'S CENSUS. Every gen leaf arm and its nixpkgs twin, nine cells, both engines
# (`np` = nixpkgs' `lib.evalModules`, `gen` = `genMerge.evalModuleTree`). A reading is the served string's
# context-entry count, prefixed `TEXT:` where the served text is not the definitions' (a concatenating
# fold), or REFUSED. Cells list definitions in module order.
#
# Where gen departs from nixpkgs here it keeps a strict SUPERSET of nixpkgs' context on the same `==`
# decision: nixpkgs' `mergeEqualOption` keeps the head's context, a value that silently drops a dependency
# edge, so parity's silent-value exception and the quotient rule together decide gen's value. Unmoved:
# the concatenating folds (gen `unspecified`, a check-only `mkOptionType`, nixpkgs `lines`), which already
# carry every context, and a NON-STRING at an agreeing shared key (`*-nonstring`), which keeps one
# definition's context as nixpkgs' `attrs` does (an open defect: a union there needs a walk of the value).
#
# The per-key arms also run every order of N = 2, 3 and 4 distinct definitions (`*-every-order`, each
# cell's law computed from its own definitions), and the option declared in 2, 3 and 4 modules
# (`*-declared-N`). `gen-defineType-checkonly-key` is the second door; `gen-raw-key` is the raw form,
# whose attrset is a leaf (the open non-string residue). `*-payload-*` is a payload-dependent functor: a
# descriptor stating a functor payload and its `binOp` and no fold, which takes the constructor's default
# per-key fold, declared at N = 2, 3 and 4 distinct payloads under a reconciling, a constant and an
# equal-only relation, through gen's door and through nixpkgs' (the stock twin).
#
# RED, measured on all three evaluators: a fold serving one definition unchanged moves exactly the
# readings where the union differs from the kept definition's context, and nothing else: on the leaf
# arms the fold before the leaf union, on the per-key arms the fold before the per-key union (the
# sibling cell included). Cells whose definitions carry no context beyond the kept one are controls.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  lib = nixpkgsLib;
  inherit (builtins)
    toFile
    unsafeDiscardStringContext
    appendContext
    getContext
    attrNames
    length
    tryEval
    deepSeq
    isString
    isAttrs
    ;
  a = toFile "merge-leaf-a" "a";
  b = toFile "merge-leaf-b" "b";
  c = toFile "merge-leaf-c" "c";
  plain = unsafeDiscardStringContext a;
  # the text of `a`, carrying only `b`'s (or `c`'s) context
  aWithB = appendContext plain {
    ${unsafeDiscardStringContext b} = {
      path = true;
    };
  };
  aWithC = appendContext plain {
    ${unsafeDiscardStringContext c} = {
      path = true;
    };
  };
  cells = {
    ctxAlone = [ a ];
    plainAlone = [ plain ];
    ctxThenPlain = [
      a
      plain
    ];
    plainThenCtx = [
      plain
      a
    ];
    twoContexts = [
      a
      aWithB
    ];
    threeOneCtx = [
      plain
      a
      plain
    ];
    threeContexts = [
      a
      aWithB
      aWithC
    ];
    bothPlain = [
      plain
      plain
    ];
    # a definition count of 4, the module-first definer carrying no context
    fourMixed = [
      plain
      a
      aWithB
      aWithC
    ];
  };
  gt = genMerge.types;
  nt = lib.types;
  # how a cell's string is placed in a definition, and read back from the value
  direct = {
    put = s: s;
    get = v: v;
  };
  key = {
    put = s: { k = s; };
    get = v: v.k;
  };
  # the string one attrset deeper, so the shared key's value is not a string
  keyNested = {
    put = s: { k.s = s; };
    get = v: v.k.s;
  };
  read =
    v:
    if isString v then
      (if v == plain then "" else "TEXT:") + toString (length (attrNames (getContext v)))
    else
      "shape:" + builtins.typeOf v;
  # `runN n`: the option declared in `n` modules, each stating the arm's type
  runN =
    n: eng: arm: vs:
    let
      mo = if eng == "np" then lib.mkOption else genMerge.mkOption;
      m =
        lib.genList (_: { options.x = mo (if arm ? t then { type = arm.t; } else { }); }) n
        ++ map (v: { config.x = arm.w.put v; }) vs;
      cfg =
        if eng == "np" then
          (lib.evalModules { modules = m; }).config
        else
          (genMerge.evalModuleTree { } m).config;
      r = tryEval (deepSeq cfg.x (arm.w.get cfg.x));
    in
    if r.success then read r.value else "REFUSED";
  run = runN 1;
  # `runTs ts`: the option declared once per type in `ts`, in that module order
  runTs =
    ts: eng: w: vs:
    let
      mo = if eng == "np" then lib.mkOption else genMerge.mkOption;
      m = map (t: { options.x = mo { type = t; }; }) ts ++ map (v: { config.x = w.put v; }) vs;
      cfg =
        if eng == "np" then
          (lib.evalModules { modules = m; }).config
        else
          (genMerge.evalModuleTree { } m).config;
      r = tryEval (deepSeq cfg.x (w.get cfg.x));
    in
    if r.success then read r.value else "REFUSED";

  # A PAYLOAD-DEPENDENT FUNCTOR: a descriptor stating a functor `payload` and its merge relation
  # (`binOp`) and no fold, through a door `mk` (gen's `mkOptionType`, or nixpkgs' for the stock twin).
  # It takes the constructor's default fold, which folds attrsets per key (gen: `unionAgreeing`), and
  # two declarations merge on the payload by `binOp`. `op` is the relation: one that reconciles any two
  # payloads, one that reconciles only equal ones, and a constant one, answering away from its operands.
  payT =
    mk: op: p:
    mk {
      name = "pay";
      check = isAttrs;
      functor = nt.defaultFunctor "pay" // {
        type = payT mk op;
        payload = p;
        binOp = op;
      };
    };
  payOps = {
    reconcile = x: y: { v = x.v ++ y.v; };
    nonreconcile = x: y: if x == y then x else null;
    constant = _: _: { v = [ 0 ]; };
  };
  # one declaration per definition count N, each at a distinct payload
  payDecls =
    mk: op: n:
    lib.genList (i: payT mk op { v = [ i ]; }) n;

  # the law's rows: the union; nixpkgs' head-only collapse; a concatenating fold; the per-key `==` collapse
  # that keeps the last definition's context; and a fold refusing every second definition
  union = {
    ctxAlone = "1";
    plainAlone = "0";
    ctxThenPlain = "1";
    plainThenCtx = "1";
    twoContexts = "2";
    threeOneCtx = "1";
    threeContexts = "3";
    bothPlain = "0";
    fourMixed = "3";
  };
  headOnly = union // {
    ctxThenPlain = "0";
    twoContexts = "1";
    threeOneCtx = "0";
    threeContexts = "1";
    fourMixed = "1";
  };
  concatenated = lib.mapAttrs (n: v: if length cells.${n} > 1 then "TEXT:" + v else v) union;
  perKey = headOnly // {
    ctxThenPlain = "1";
    plainThenCtx = "0";
    fourMixed = "0";
  };
  # every order of N = 2, 3 and 4 distinct definitions drawn from `pool` (one plain, three contexts),
  # each cell's law computed from its own definitions: the union of their contexts, the module-first
  # definer's (`perKey`), the module-last definer's (`headOnly`)
  pool = [
    plain
    a
    aWithB
    aWithC
  ];
  ctxN = s: length (attrNames (getContext s));
  orders =
    n: xs:
    if n == 0 then
      [ [ ] ]
    else
      lib.concatMap (
        i: map (r: [ (builtins.elemAt xs i) ] ++ r) (orders (n - 1) (lib.take i xs ++ lib.drop (i + 1) xs))
      ) (lib.range 0 (length xs - 1));
  permCells = lib.listToAttrs (
    lib.concatMap
      (
        n:
        map (
          ix:
          lib.nameValuePair "n${toString n}-${lib.concatMapStrings toString ix}" (
            map (builtins.elemAt pool) ix
          )
        ) (orders n (lib.range 0 3))
      )
      [
        2
        3
        4
      ]
  );
  permLaw = {
    union = vs: toString (length (lib.unique (lib.concatMap (v: attrNames (getContext v)) vs)));
    perKey = vs: toString (ctxN (builtins.head vs));
    headOnly = vs: toString (ctxN (lib.last vs));
  };
  permArms = {
    gen-attrs-key = "union";
    gen-mkOptionType-checkonly-key = "union";
    gen-unspecified-key = "union";
    gen-defineType-checkonly-key = "union";
    untyped-key = "union";
    gen-attrs-key-nonstring = "perKey";
    gen-raw-key = "headOnly";
    np-attrs-key = "perKey";
    np-unspecified-key = "perKey";
    np-attrs-key-nonstring = "perKey";
    gen-payload-key = "union";
    np-payload-key = "perKey";
  };
  # the option declared in N = 2, 3 and 4 modules, each stating the same type
  declArms = [
    "gen-attrs-key"
    "gen-mkOptionType-checkonly-key"
    "gen-unspecified-key"
    "gen-defineType-checkonly-key"
    "np-attrs-key"
  ];
  declCells = {
    inherit (cells) twoContexts fourMixed;
  };
  refusedAfterOne = lib.mapAttrs (n: v: if length cells.${n} > 1 then "REFUSED" else v) union;

  arms = {
    gen-raw = {
      t = gt.raw;
      w = direct;
      law = union;
    };
    gen-str = {
      t = gt.str;
      w = direct;
      law = union;
    };
    gen-string = {
      t = gt.string;
      w = direct;
      law = union;
    };
    gen-path = {
      t = gt.path;
      w = direct;
      law = union;
    };
    gen-anything = {
      t = gt.anything;
      w = direct;
      law = union;
    };
    gen-anything-key = {
      t = gt.anything;
      w = key;
      law = union;
    };
    gen-attrsOf-str = {
      t = gt.attrsOf gt.str;
      w = key;
      law = union;
    };
    gen-lazyAttrsOf-str = {
      t = gt.lazyAttrsOf gt.str;
      w = key;
      law = union;
    };
    gen-nullOr-str = {
      t = gt.nullOr gt.str;
      w = direct;
      law = union;
    };
    gen-either-str-int = {
      t = gt.either gt.str gt.int;
      w = direct;
      law = union;
    };
    gen-enum = {
      t = gt.enum "e" [ plain ];
      w = direct;
      law = union;
    };
    gen-unspecified = {
      t = gt.unspecified;
      w = direct;
      law = concatenated;
    };
    gen-mkOptionType-checkonly = {
      t = genMerge.mkOptionType {
        name = "chk";
        check = isString;
      };
      w = direct;
      law = concatenated;
    };
    gen-attrs-key = {
      t = gt.attrs;
      w = key;
      law = union;
    };
    gen-mkOptionType-checkonly-key = {
      t = genMerge.mkOptionType {
        name = "chkA";
        check = isAttrs;
      };
      w = key;
      law = union;
    };
    gen-unspecified-key = {
      t = gt.unspecified;
      w = key;
      law = union;
    };
    # an option stating no type: gen's engine folds it by `mergeUntyped`; nixpkgs' engine gives it
    # its own `unspecified`, so that column is nixpkgs' twin
    untyped-key = {
      w = key;
      law = union;
      lawNp = perKey;
    };
    # a NON-STRING at the shared key keeps one definer's context (the open residue; the union is
    # string-only)
    gen-attrs-key-nonstring = {
      t = gt.attrs;
      w = keyNested;
      law = perKey;
    };
    # the second door: a foreign check-only record completed through `defineType`
    gen-defineType-checkonly-key = {
      t = gt.defineType {
        name = "chkD";
        check = isAttrs;
      };
      w = key;
      law = union;
    };
    # the raw form: the attrset is the leaf, so the collapse is `mergeLeaf`'s over a non-string (the
    # open residue), not the per-key fold
    gen-raw-key = {
      t = gt.raw;
      w = key;
      law = headOnly;
    };
    np-raw = {
      t = nt.raw;
      w = direct;
      law = refusedAfterOne;
    };
    np-str = {
      t = nt.str;
      w = direct;
      law = headOnly;
    };
    np-path = {
      t = nt.path;
      w = direct;
      law = headOnly;
    };
    np-anything = {
      t = nt.anything;
      w = direct;
      law = headOnly;
    };
    np-anything-key = {
      t = nt.anything;
      w = key;
      law = headOnly;
    };
    np-attrsOf-str = {
      t = nt.attrsOf nt.str;
      w = key;
      law = headOnly;
    };
    np-nullOr-str = {
      t = nt.nullOr nt.str;
      w = direct;
      law = headOnly;
    };
    np-either-str-int = {
      t = nt.either nt.str nt.int;
      w = direct;
      law = headOnly;
    };
    np-enum = {
      t = nt.enum [ plain ];
      w = direct;
      law = headOnly;
    };
    np-unspecified = {
      t = nt.unspecified;
      w = direct;
      law = concatenated;
    };
    np-lines = {
      t = nt.lines;
      w = direct;
      law = concatenated;
    };
    np-mkOptionType-checkonly = {
      t = lib.mkOptionType {
        name = "chk";
        check = isString;
      };
      w = direct;
      law = concatenated;
    };
    np-attrs-key = {
      t = nt.attrs;
      w = key;
      law = perKey;
    };
    # a payload-dependent functor through gen's door, and its stock twin through nixpkgs'
    gen-payload-key = {
      t = payT genMerge.mkOptionType payOps.reconcile { v = [ 0 ]; };
      w = key;
      law = union;
    };
    np-payload-key = {
      t = payT lib.mkOptionType payOps.reconcile { v = [ 0 ]; };
      w = key;
      law = perKey;
    };
    np-unspecified-key = {
      t = nt.unspecified;
      w = key;
      law = perKey;
    };
    np-attrs-key-nonstring = {
      t = nt.attrs;
      w = keyNested;
      law = perKey;
    };
    np-mkOptionType-checkonly-key = {
      t = lib.mkOptionType {
        name = "chkA";
        check = isAttrs;
      };
      w = key;
      law = perKey;
    };
  };
in
{
  flake.tests.merge-leaf =
    lib.mapAttrs' (
      an: arm:
      lib.nameValuePair "test-${an}-string-context" {
        expr = lib.genAttrs [ "np" "gen" ] (eng: lib.mapAttrs (_: run eng arm) cells);
        expected = {
          np = arm.lawNp or arm.law;
          gen = arm.law;
        };
      }
    ) arms
    // lib.mapAttrs' (
      an: lawName:
      let
        arm = arms.${an};
        lawNp = if an == "untyped-key" then "perKey" else lawName;
      in
      lib.nameValuePair "test-${an}-every-order" {
        expr = lib.genAttrs [ "np" "gen" ] (eng: lib.mapAttrs (_: run eng arm) permCells);
        expected = {
          np = lib.mapAttrs (_: permLaw.${lawNp}) permCells;
          gen = lib.mapAttrs (_: permLaw.${lawName}) permCells;
        };
      }
    ) permArms
    // lib.listToAttrs (
      lib.concatMap
        (
          n:
          map (
            an:
            let
              arm = arms.${an};
            in
            lib.nameValuePair "test-${an}-declared-${toString n}" {
              expr = lib.genAttrs [ "np" "gen" ] (eng: lib.mapAttrs (_: runN n eng arm) declCells);
              expected = lib.genAttrs [ "np" "gen" ] (_: lib.mapAttrs (c: _: arm.law.${c}) declCells);
            }
          ) declArms
        )
        [
          2
          3
          4
        ]
    )
    # the payload-dependent functor declared at N = 2, 3 and 4 distinct payloads, per relation, through
    # gen's door and through nixpkgs' (the stock twin): a reconciling and a constant relation merge the
    # declarations, and the merged type folds as one declaration does; a relation that reconciles only
    # equal payloads refuses the declarations on both doors and both engines
    // lib.listToAttrs (
      lib.concatMap
        (
          n:
          lib.concatMap (
            opName:
            map
              (
                side:
                let
                  door = if side == "gen" then genMerge.mkOptionType else lib.mkOptionType;
                  law =
                    if opName == "nonreconcile" then
                      lib.mapAttrs (_: _: "REFUSED") declCells
                    else
                      lib.mapAttrs (c: _: (if side == "gen" then union else perKey).${c}) declCells;
                in
                lib.nameValuePair "test-${side}-payload-${opName}-declared-${toString n}" {
                  expr = lib.genAttrs [ "np" "gen" ] (
                    eng: lib.mapAttrs (_: runTs (payDecls door payOps.${opName} n) eng key) declCells
                  );
                  expected = lib.genAttrs [ "np" "gen" ] (_: law);
                }
              )
              [
                "gen"
                "np"
              ]
          ) (lib.attrNames payOps)
        )
        [
          2
          3
          4
        ]
    )
    // {
      # reading the shared key serves the union and forces no sibling key
      test-attrs-key-union-sibling-unforced = {
        expr = lib.genAttrs [ "np" "gen" ] (
          eng:
          let
            mo = if eng == "np" then lib.mkOption else genMerge.mkOption;
            m = [
              { options.x = mo { type = gt.attrs; }; }
              {
                config.x = {
                  k = a;
                  j = throw "sibling forced";
                };
              }
              { config.x.k = aWithB; }
            ];
            cfg =
              if eng == "np" then
                (lib.evalModules { modules = m; }).config
              else
                (genMerge.evalModuleTree { } m).config;
          in
          read cfg.x.k
        );
        expected = {
          np = "2";
          gen = "2";
        };
      };
    };
}
