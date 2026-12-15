# TOP-LEVEL DEFINITION ORDER — gen-merge's top-level value is the same function of the caller's module list
# as `lib.evalModules`, row by row over the fixtures below, in each order listed (den-hoag-qvgob). The property
# is order FAITHFULNESS, not invariance: the fold is an ordered fold (ADR-0029), so a list-typed option's value
# changes with the order, and it must change exactly as nixpkgs' does.
#
# nixpkgs reaches its definition order through `mergeModules prefix (reverseList (doCollect { }).modules)`, then
# `filterOverrides'` (keeps arrival order) and a stable `sortProperties`. gen-merge reaches it through three
# sites: `pushedRev = reverse pushed` (feeds `topDefs`), the stable `sortProperties` (ties keep arrival order),
# and `coalesceUnmatched`, which hands the root freeform one wide def per module in ascending `modIndex`.
#
# One option `x` is declared by a first module; the definitions follow as one module each, permuted with the
# declaration kept first. Each row is ORDERED: `gm` in one definition order against `np` in the SAME order, so
# no literal value is written. A row's result is TAGGED (`{ tag = "value"; v; }` or `{ tag = "refused"; }`), so
# no served value can read as a refusal. `foreign-*` rows mount nixpkgs' type on both engines, where gen has no
# twin (`lines`) or its twin refuses a key clash by name (`attrs`, den-hoag-36ov9): they carry the order
# question for those merges without a vocabulary difference. Sibling subjects: redeclared nesting options
# (decl-merge.nix), definitions inside nesting types (gen-nesting-definition-order.nix).
{
  evalRequest,
  genMerge,
  nixpkgsLib,
  ...
}:
let
  np = nixpkgsLib;

  engines = {
    np = {
      ev = np.evalModules;
      mk = np.mkOption;
      t = np.types;
      m = np;
    };
    gm = {
      ev = evalRequest;
      mk = genMerge.mkOption;
      t = genMerge.types;
      m = genMerge;
    };
  };

  settle =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then
      {
        tag = "value";
        v = r.value;
      }
    else
      { tag = "refused"; };

  perms =
    l:
    if l == [ ] then
      [ [ ] ]
    else
      builtins.concatMap (x: map (p: [ x ] ++ p) (perms (builtins.filter (y: y != x) l))) l;
  twoOrders = ds: [
    ds
    (np.lists.reverseList ds)
  ];

  # `s`: order-sensitive. `ty` and `def` take the engine; `free` declares the root freeform instead of `x`.
  fixtures = [
    {
      id = "listof";
      s = true;
      orders = perms;
      tags = [
        "a"
        "b"
        "c"
      ];
      ty = en: en.t.listOf en.t.str;
      def = _: tag: [ tag ];
    }
    {
      id = "listof-mkdefault-tie";
      s = true;
      orders = twoOrders;
      tags = [
        "a"
        "b"
      ];
      ty = en: en.t.listOf en.t.str;
      def = en: tag: en.m.mkDefault [ tag ];
    }
    {
      id = "mkorder-mix";
      s = true;
      orders = twoOrders;
      tags = [
        "a"
        "b"
        "c"
        "d"
        "e"
        "f"
      ];
      ty = en: en.t.listOf en.t.str;
      def =
        en: tag:
        {
          a = en.m.mkAfter;
          b = v: v;
          c = en.m.mkBefore;
          d = en.m.mkOrder 1000;
          e = en.m.mkOrder 750;
          f = v: v;
        }
        .${tag}
          [ tag ];
    }
    {
      id = "mkorder-tie";
      s = true;
      orders = twoOrders;
      tags = [
        "b1"
        "b2"
        "a1"
        "a2"
      ];
      ty = en: en.t.listOf en.t.str;
      def = en: tag: (if builtins.substring 0 1 tag == "b" then en.m.mkBefore else en.m.mkAfter) [ tag ];
    }
    {
      id = "attrsof-listof";
      s = true;
      orders = perms;
      tags = [
        "a"
        "b"
        "c"
      ];
      ty = en: en.t.attrsOf (en.t.listOf en.t.str);
      def = _: tag: { k = [ tag ]; };
    }
    {
      id = "freeform-listof";
      s = true;
      free = true;
      orders = twoOrders;
      tags = [
        "a"
        "b"
      ];
      ty = en: en.t.attrsOf (en.t.listOf en.t.str);
      def = _: tag: [ tag ];
    }
    {
      id = "foreign-lines";
      s = true;
      orders = perms;
      tags = [
        "a"
        "b"
        "c"
      ];
      ty = _: np.types.lines;
      def = _: tag: tag;
    }
    {
      id = "foreign-attrs";
      s = true;
      orders = twoOrders;
      tags = [
        "A"
        "B"
      ];
      ty = _: np.types.attrs;
      def = _: tag: { k = tag; };
    }
    {
      id = "str-equal";
      s = false;
      orders = twoOrders;
      tags = [
        "a"
        "b"
      ];
      ty = en: en.t.str;
      def = _: _: "same";
    }
    {
      id = "str-conflict";
      s = false;
      orders = twoOrders;
      tags = [
        "a"
        "b"
      ];
      ty = en: en.t.str;
      def = _: tag: tag;
    }
    {
      id = "int-mkdefault-conflict";
      s = false;
      orders = twoOrders;
      tags = [
        "a"
        "b"
      ];
      ty = en: en.t.int;
      def =
        en: tag:
        en.m.mkDefault
          {
            a = 1;
            b = 2;
          }
          .${tag};
    }
    {
      id = "int-mkforce";
      s = false;
      orders = twoOrders;
      tags = [
        "a"
        "b"
      ];
      ty = en: en.t.int;
      def = en: tag: if tag == "a" then en.m.mkForce 2 else 1;
    }
    {
      id = "attrs-disjoint";
      s = false;
      orders = twoOrders;
      tags = [
        "a"
        "b"
      ];
      ty = en: en.t.attrs;
      def =
        _: tag:
        {
          a = {
            a = 1;
          };
          b = {
            b = 2;
          };
        }
        .${tag};
    }
  ];

  # the rows refused by design: a conflict in either order, on both engines
  intendedRefusals = [
    "int-mkdefault-conflict/a-b"
    "int-mkdefault-conflict/b-a"
    "str-conflict/a-b"
    "str-conflict/b-a"
  ];

  key = fx: if fx.free or false then "k" else "x";
  idOf = fx: ord: "${fx.id}/${builtins.concatStringsSep "-" ord}";

  run =
    eng: fx: ord:
    let
      en = engines.${eng};
      decl =
        if fx.free or false then
          {
            _file = "decl.nix";
            config._module.freeformType = fx.ty en;
          }
        else
          {
            _file = "decl.nix";
            options.x = en.mk { type = fx.ty en; };
          };
      defMod = tag: {
        _file = "d${tag}.nix";
        ${key fx} = fx.def en tag;
      };
    in
    settle (en.ev { modules = [ decl ] ++ map defMod ord; }).config.${key fx};

  rowList = builtins.concatMap (
    fx:
    map (ord: {
      id = idOf fx ord;
      inherit fx ord;
    }) (fx.orders fx.tags)
  ) fixtures;
  sRows = builtins.filter (r: r.fx.s) rowList;

  table =
    eng:
    builtins.listToAttrs (
      map (r: {
        name = r.id;
        value = run eng r.fx r.ord;
      }) rowList
    );
  reference = table "np";
  gm = table "gm";
in
{
  flake.tests.top-level-definition-order = {

    # THE GUARD. `gm` against the live reference, row by row in the same order. `refused` pins exactly which
    # reference rows refuse, so a sensitive row cannot pass by both engines refusing it. `rows` pins the row
    # count and that every row id is distinct (`listToAttrs` keeps one of two equal names).
    test-top-level-definition-order-equals-nixpkgs = {
      expr = {
        inherit gm;
        refused = builtins.filter (id: reference.${id}.tag == "refused") (builtins.attrNames reference);
        rows = {
          listed = builtins.length rowList;
          distinct = builtins.length (builtins.attrNames reference);
          sensitive = builtins.length sRows;
        };
      };
      expected = {
        gm = reference;
        refused = intendedRefusals;
        rows = {
          listed = 38;
          distinct = 38;
          sensitive = 28;
        };
      };
    };

    # FIXTURE-ORDER ARMING: nixpkgs reads every sensitive fixture differently in some order, so the guard
    # compares something; a fixture edited into order-blindness (`twoOrders = ds: [ ds ds ]`) is named here.
    test-control-nixpkgs-reads-every-sensitive-fixture-order-dependently = {
      expr = map (fx: fx.id) (
        builtins.filter (
          fx:
          fx.s
          && (
            let
              vs = map (ord: reference.${idOf fx ord}) (fx.orders fx.tags);
            in
            builtins.all (v: v == builtins.head vs) vs
          )
        ) fixtures
      );
      expected = [ ];
    };

    # SWAPPED-ENGINE ARMING: an engine reading every order as its reverse disagrees with nixpkgs on every
    # sensitive row, so the guard's equality can fail. A row listed here would pass under that engine, or its
    # reversed order is not a row; a missing reverse is listed by name, never skipped and never an abort.
    test-control-an-order-blind-engine-disagrees = {
      expr = map (r: r.id) (
        builtins.filter (
          r:
          let
            k = idOf r.fx (np.lists.reverseList r.ord);
          in
          !(gm ? ${k}) || gm.${k} == reference.${r.id}
        ) sRows
      );
      expected = [ ];
    };
  };
}
