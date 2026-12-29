# A PUBLISHED DOOR'S CLOSURE ASKS THE CALLER'S CHECK BEFORE MEMBERSHIP, AND A BASE WHOSE FUNCTOR STATES NO PAYLOAD IS
# JUDGED BY ITS HEAD ALONE. `rebuildClosed.own`'s `joined` owes a caller's check relative to the base's
# own parameters (ADR-0039, THE MEET). It asked membership first, and membership forced the base's merge of the value
# whole under `tryEval`: an `abort` in an attribute neither the base nor the check reads aborted where nixpkgs serves,
# and a `throw` there read as "not a member" and served a value the check rejects. Each cell declares the option through
# a door N = 2, 3, 4 times in every order with at least one gen operand `G`, beside nixpkgs' twin `N` (`addCheck` of the
# same base and predicate, or nixpkgs' own record for an imported one), in gen's engine and nixpkgs', and reads the
# value's names only; a tally is one letter per word, S served and R refused.
# Red at gen-merge 7f10db1: `unrelated-abort`, `foreign-import`, `derive-doors` and `parameter-stating-base` (☢, an
# uncatchable abort), `throw-below-a-rejected-value` (❌, a rejected value served where its clean control refuses).
# `widening` pins every door row of the payload-dependent grid, where a join widened the operand's own parameters: red
# where membership is dropped, since the operand's check would then be owed whole. `null-payload-gen-bases` pins gen
# constructors that state parameters with no functor payload beside a widening partner: red if one gains a widening join,
# which the closure's null-payload reading does not admit.
{ genMerge, nixpkgsLib, ... }:
let
  gm = genMerge;
  gt = gm.types;
  nl = nixpkgsLib;
  np = nl.types;
  inherit (builtins)
    all
    attrNames
    attrValues
    bitAnd
    concatMap
    concatStringsSep
    filter
    genList
    isAttrs
    match
    stringLength
    substring
    tryEval
    ;
  letters = w: genList (i: substring i 1 w) (stringLength w);
  # N = 2, 3, 4, every order over G and N with at least one G: 25 words
  words =
    concatMap
      (
        n:
        filter (w: match ".*G.*" w != null) (
          genList (
            i: concatStringsSep "" (genList (j: if bitAnd (i / (pow2 j)) 1 == 1 then "G" else "N") n)
          ) (pow2 n)
        )
      )
      [
        2
        3
        4
      ];
  pow2 = j: if j == 0 then 1 else 2 * pow2 (j - 1);
  eval =
    engine: ts: v:
    let
      mods = mk: map (t: { options.x = mk { type = t; }; }) ts ++ [ { x = v; } ];
    in
    if engine == "gen" then
      (gm.evalModuleTree { } (mods gm.mkOption)).config.x
    else
      (nl.evalModules { modules = mods nl.mkOption; }).config.x;
  # the value's names only: nothing below them is read
  names =
    engine: ts: v:
    if (tryEval (attrNames (eval engine ts v))).success then "S" else "R";
  tally =
    engine: G: N: v:
    concatStringsSep "" (
      map (w: names engine (map (c: if c == "G" then G else N) (letters w)) v) words
    );
  doors = {
    mk = gm.mkOptionType;
    types-mk = gt.mkOptionType;
    define = gt.defineType;
  };
  deriveDoors = {
    derive = gm.deriveType { } "caller-check-membership";
    types-derive = gt.deriveType { } "caller-check-membership";
  };
  # every door x engine tally of `G` (the checked operand through the door) beside `N` on `v`
  grid =
    ds: t: N: v:
    builtins.mapAttrs (_: door: {
      gen = tally "gen" (door t) N v;
      np = tally "np" (door t) N v;
    }) ds;
  served = {
    gen = all25;
    np = all25;
  };
  all25 = concatStringsSep "" (map (_: "S") words);
  tagged = v: isAttrs v && v ? tag;
  checked = base: p: base // { check = v: base.check v && p v; };
  # an abort in an attribute neither the base nor the caller's check reads; the check accepts the value
  aborting = {
    tag = "ok";
    boom = abort "caller-check-membership: forced an unrelated attribute";
  };
  drv = {
    type = "derivation";
    outPath = "/caller-check-membership";
    name = "caller-check-membership";
    boom = abort "caller-check-membership: forced an unrelated attribute";
  };
  # the value-dependent grid: G = the checked operand at parameters [a c] through a door, n nixpkgs' partner at [b], g
  # gen's partner at [b]; every word holds a G and a partner, N = 2, 3, 4, every order (86 words)
  wideWords =
    let
      grow =
        ws:
        concatMap (
          w:
          map (c: w + c) [
            "G"
            "n"
            "g"
          ]
        ) ws;
      w2 = grow [
        "G"
        "n"
        "g"
      ];
      w3 = grow w2;
      w4 = grow w3;
      has = c: w: match ".*${c}.*" w != null;
    in
    filter (w: has "G" w && (has "n" w || has "g" w)) (w2 ++ w3 ++ w4);
  wideFams = {
    # gen's enum takes the doors' `verify` arm
    enum = {
      G = checked (gt.enum "e" [
        "a"
        "c"
      ]) (v: v != "c");
      pn = np.enum [ "b" ];
      pg = gt.enum "e" [ "b" ];
      vals = {
        a = "a";
        b = "b";
        c = "c";
      };
    };
    # nixpkgs' own checked enum, imported through the door
    fenum = {
      G = np.addCheck (np.enum [
        "a"
        "c"
      ]) (v: v != "c");
      pn = np.enum [ "b" ];
      pg = gt.enum "e" [ "b" ];
      vals = {
        a = "a";
        b = "b";
        c = "c";
      };
    };
    # membership decided at the element: `{ x = "b"; }` is outside the base's parameters and served (a caught type-check
    # throw in the base's merge is the membership verdict there)
    nested = {
      G = checked (gt.attrsOf (
        gt.enum "e" [
          "a"
          "c"
        ]
      )) (v: all (x: x == "a") (attrValues v));
      pn = np.attrsOf (np.enum [ "b" ]);
      pg = gt.attrsOf (gt.enum "e" [ "b" ]);
      vals = {
        a.x = "a";
        b.x = "b";
        c.x = "c";
      };
    };
  };
  # S served the value itself, V served another value, R refused
  wideRow =
    f: door: engine: v: w:
    let
      op =
        c:
        if c == "G" then
          door f.G
        else if c == "n" then
          f.pn
        else
          f.pg;
      t = tryEval (
        let
          r = eval engine (map op (letters w)) v;
        in
        builtins.deepSeq r (builtins.toJSON r)
      );
    in
    if !t.success then
      "R"
    else if t.value == builtins.toJSON v then
      "S"
    else
      "V";
  wide = builtins.mapAttrs (
    _: f:
    builtins.mapAttrs (
      _: v:
      builtins.mapAttrs (_: door: {
        gen = concatStringsSep "" (map (wideRow f door "gen" v) wideWords);
        np = concatStringsSep "" (map (wideRow f door "np" v) wideWords);
      }) doors
    ) f.vals
  ) wideFams;
  # `fenum`'s words as nixpkgs reads them: no door, nixpkgs' own `enum` for either partner, nixpkgs' engine. It serves
  # "a" and "b" on every word, and "c" too, its union rebuilt without the caller's check, which gen keeps
  fenumNixpkgs = builtins.mapAttrs (
    _: v:
    concatStringsSep "" (
      map (wideRow (wideFams.fenum // { pg = wideFams.fenum.pn; }) (t: t) "np" v) wideWords
    )
  ) wideFams.fenum.vals;
  # gen constructors stating parameters with no functor payload, each checked against "c", beside a partner at [b];
  # `attrsOf` states a payload and is the control that this instrument sees a widening join
  e1 = gt.enum "e" [
    "a"
    "c"
  ];
  e2 = gt.enum "e" [ "b" ];
  noC = x: x != "c";
  nullPayloadFams = {
    checkedAttrsOf = {
      o = gt.checkedAttrsOf e1;
      w = gt.checkedAttrsOf e2;
      p = v: all noC (attrValues v);
      vals = {
        a.x = "a";
        b.x = "b";
        c.x = "c";
      };
    };
    checkedListOf = {
      o = gt.checkedListOf e1;
      w = gt.checkedListOf e2;
      p = all noC;
      vals = {
        a = [ "a" ];
        b = [ "b" ];
        c = [ "c" ];
      };
    };
    union = {
      o = gt.union [
        e1
        gt.int
      ];
      w = gt.union [
        e2
        gt.int
      ];
      p = noC;
      vals = {
        a = "a";
        b = "b";
        c = "c";
      };
    };
    struct = {
      o = gt.struct "s" { x = e1; };
      w = gt.struct "s" { x = e2; };
      p = v: noC v.x;
      vals = {
        a.x = "a";
        b.x = "b";
        c.x = "c";
      };
    };
    attrsOf = {
      o = gt.attrsOf e1;
      w = gt.attrsOf e2;
      p = v: all noC (attrValues v);
      vals = {
        a.x = "a";
        b.x = "b";
        c.x = "c";
      };
    };
  };
  nullPayload = builtins.mapAttrs (
    _: f:
    let
      forms = {
        plain = f.o;
        checked = checked f.o f.p;
        mk = gm.mkOptionType (checked f.o f.p);
      };
      row =
        engine: G: v:
        if (tryEval (builtins.deepSeq (eval engine [ G f.w ] v) true)).success then "S" else "R";
    in
    builtins.mapAttrs (
      _: G:
      builtins.mapAttrs (_: v: {
        gen = row "gen" G v;
        np = row "np" G v;
      }) f.vals
    ) forms
  ) nullPayloadFams;
in
{
  flake.tests.caller-check-membership = {
    # an abort in an attribute nothing reads, the caller's check accepting the value: every door serves every word
    test-an-unrelated-abort-is-never-forced-through-a-door = {
      expr = {
        raw = grid doors (checked gt.raw tagged) (np.addCheck np.raw tagged) aborting;
        attrs = grid doors (checked gt.attrs tagged) (np.addCheck np.attrs tagged) aborting;
      };
      expected = {
        raw = builtins.mapAttrs (_: _: served) doors;
        attrs = builtins.mapAttrs (_: _: served) doors;
      };
    };
    # a foreign record the door imports with no caller's check (`rebuildClosed.imported`)
    test-a-foreign-import-forces-no-unrelated-payload = {
      expr = grid doors np.package np.package drv;
      expected = builtins.mapAttrs (_: _: served) doors;
    };
    # the derive doors over the same import: a derived id is a distinct type, so a mixed word refuses on every arm
    test-the-derive-doors-force-no-unrelated-payload = {
      expr = grid deriveDoors np.package np.package drv;
      expected = builtins.mapAttrs (_: _: {
        gen = "RRSRRRRRRSRRRRRRRRRRRRRRS";
        np = "RRSRRRRRRSRRRRRRRRRRRRRRS";
      }) deriveDoors;
    };
    # a base stating a parameter keeps its membership, asked only of a value the check rejects; defineType's copy beside
    # nixpkgs' twin in nixpkgs' engine is nixpkgs' own "already declared" (its `typeMerge` answers null), on every arm
    test-a-parameter-stating-base-asks-the-check-first = {
      expr = grid doors (checked (gt.attrsOf gt.raw) (v: v ? k)) (np.addCheck (np.attrsOf np.raw) (
        v: v ? k
      )) { k = aborting; };
      expected = {
        mk = served;
        types-mk = served;
        define = {
          gen = all25;
          np = "RRSRRRRRSRRRRRRRRRRRRSRRR";
        };
      };
    };
    # a value the check rejects, a `throw` in an attribute nothing reads: no membership verdict, so it is refused exactly
    # where the same rejected value with nothing thrown is
    test-a-throw-below-a-rejected-value-is-no-membership-verdict =
      let
        cell =
          base: nb:
          grid doors (checked base tagged) (np.addCheck nb tagged) {
            boom = throw "caller-check-membership";
          };
        control = base: nb: grid doors (checked base tagged) (np.addCheck nb tagged) { boom = 1; };
      in
      {
        expr = {
          raw = cell gt.raw np.raw;
          attrs = cell gt.attrs np.attrs;
        };
        expected = {
          raw = control gt.raw np.raw;
          attrs = control gt.attrs np.attrs;
        };
      };
    # the control for the cell above: the clean rejected value is refused on the words a door's copy decides
    test-a-rejected-value-is-refused-where-the-door-decides = {
      expr = grid doors (checked gt.raw tagged) (np.addCheck np.raw tagged) { boom = 1; };
      expected = {
        mk = {
          gen = "RRRRRRRRRRRRRRRRRRRRRRRRR";
          np = "SRRSSSRRRRSSSSSSSRRRRRRRR";
        };
        types-mk = {
          gen = "RRRRRRRRRRRRRRRRRRRRRRRRR";
          np = "SRRSSSRRRRSSSSSSSRRRRRRRR";
        };
        define = {
          gen = "RRRRRRRRRRRRRRRRRRRRRRRRR";
          np = "SRRSSSRRRRSSSSSSSRRRRRRRR";
        };
      };
    };
    # every door row of the payload-dependent grid; nested's "b" is the throw a membership test must still catch
    test-a-join-that-widened-the-operand-still-exempts-what-it-admitted = {
      expr = wide // {
        fenum-nixpkgs = fenumNixpkgs;
      };
      expected = {
        fenum-nixpkgs = {
          a = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
          b = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
          c = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
        };
        enum = {
          a = {
            mk = {
              gen = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
              np = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
            types-mk = {
              gen = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
              np = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
            define = {
              gen = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
              np = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
          };
          b = {
            mk = {
              gen = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
              np = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
            types-mk = {
              gen = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
              np = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
            define = {
              gen = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
              np = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
          };
          c = {
            mk = {
              gen = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
              np = "SRRRSRRSRRSRRSRRRRSRRRSRRSRRSRRSRRSRRSRRSRRSRRSRRSRRSRRSRRSRRRRSRRRRSRRSRRSRRSRRRRSRRR";
            };
            types-mk = {
              gen = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
              np = "SRRRSRRSRRSRRSRRRRSRRRSRRSRRSRRSRRSRRSRRSRRSRRSRRSRRSRRSRRSRRRRSRRRRSRRSRRSRRSRRRRSRRR";
            };
            define = {
              gen = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
              np = "SRRRSRRSRRSRRSRRRRSRRRSRRSRRSRRSRRSRRSRRSRRSRRSRRSRRSRRSRRSRRRRSRRRRSRRSRRSRRSRRRRSRRR";
            };
          };
        };
        fenum = {
          a = {
            mk = {
              gen = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
              np = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
            types-mk = {
              gen = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
              np = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
            define = {
              gen = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
              np = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
          };
          b = {
            mk = {
              gen = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
              np = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
            types-mk = {
              gen = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
              np = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
            define = {
              gen = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
              np = "SSRRSSRSSRSSRSSRRRSSRRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRRRSSRRRSSRSSRSSRSSRRRSSRR";
            };
          };
          c = {
            mk = {
              gen = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
              np = "SSRRSSRSSRSSRSSRRRSSRRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRRRSSRRRSSRSSRSSRSSRRRSSRR";
            };
            types-mk = {
              gen = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
              np = "SSRRSSRSSRSSRSSRRRSSRRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRRRSSRRRSSRSSRSSRSSRRRSSRR";
            };
            define = {
              gen = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
              np = "SSRRSSRSSRSSRSSRRRSSRRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRSSRRRSSRRRSSRSSRSSRSSRRRSSRR";
            };
          };
        };
        nested = {
          a = {
            mk = {
              gen = "SSSSSSSSRSRSSSSSSSSSSSSSSSSSSSSSSSSRSRRSSSSRRSRSSSSSSRSRSSSRSRSRSRSSSSSSRSRSSSRSRSRSRS";
              np = "SSSSSSSSRSSSSSSSSSSSSSSSSSSSSSSSSSSRSSRSSSSSRSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
            types-mk = {
              gen = "SSSSSSSSRSRSSSSSSSSSSSSSSSSSSSSSSSSRSRRSSSSRRSRSSSSSSRSRSSSRSRSRSRSSSSSSRSRSSSRSRSRSRS";
              np = "SSSSSSSSRSSSSSSSSSSSSSSSSSSSSSSSSSSRSSRSSSSSRSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
            define = {
              gen = "SSSSSSSSRSRSSRSRSSRSRSSSSSSSSSSSSSSRSRRSSSSRRSRSSRSRRRSRSRRRRRSRSRSSRSRRRSRSRRRRRSRSRS";
              np = "RRRRRRRRRRRRSRRRRSRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRSRRRRSRRRRRRRRRRRRRSRRRRSRRRR";
            };
          };
          b = {
            mk = {
              gen = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
              np = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
            types-mk = {
              gen = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
              np = "SSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSSS";
            };
            define = {
              gen = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
              np = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
            };
          };
          c = {
            mk = {
              gen = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
              np = "SSRRSSRSRRSSRSSRRRSSRRSSRSSRSSRSSRSRRSRRSSRSRRSSRSSRSSRSSRSSRRRSSRRRSSRSSRSSRSSRRRSSRR";
            };
            types-mk = {
              gen = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
              np = "SSRRSSRSRRSSRSSRRRSSRRSSRSSRSSRSSRSRRSRRSSRSRRSSRSSRSSRSSRSSRRRSSRRRSSRSSRSSRSSRRRSSRR";
            };
            define = {
              gen = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
              np = "RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR";
            };
          };
        };
      };
    };
    test-a-null-payload-gen-base-gains-no-widening-join = {
      expr = nullPayload;
      expected = {
        checkedAttrsOf = {
          plain = {
            a = {
              gen = "R";
              np = "R";
            };
            b = {
              gen = "R";
              np = "R";
            };
            c = {
              gen = "R";
              np = "R";
            };
          };
          checked = {
            a = {
              gen = "R";
              np = "R";
            };
            b = {
              gen = "R";
              np = "R";
            };
            c = {
              gen = "R";
              np = "R";
            };
          };
          mk = {
            a = {
              gen = "R";
              np = "R";
            };
            b = {
              gen = "R";
              np = "R";
            };
            c = {
              gen = "R";
              np = "R";
            };
          };
        };
        checkedListOf = {
          plain = {
            a = {
              gen = "R";
              np = "R";
            };
            b = {
              gen = "R";
              np = "R";
            };
            c = {
              gen = "R";
              np = "R";
            };
          };
          checked = {
            a = {
              gen = "R";
              np = "R";
            };
            b = {
              gen = "R";
              np = "R";
            };
            c = {
              gen = "R";
              np = "R";
            };
          };
          mk = {
            a = {
              gen = "R";
              np = "R";
            };
            b = {
              gen = "R";
              np = "R";
            };
            c = {
              gen = "R";
              np = "R";
            };
          };
        };
        union = {
          plain = {
            a = {
              gen = "R";
              np = "R";
            };
            b = {
              gen = "R";
              np = "R";
            };
            c = {
              gen = "R";
              np = "R";
            };
          };
          checked = {
            a = {
              gen = "R";
              np = "R";
            };
            b = {
              gen = "R";
              np = "R";
            };
            c = {
              gen = "R";
              np = "R";
            };
          };
          mk = {
            a = {
              gen = "R";
              np = "R";
            };
            b = {
              gen = "R";
              np = "R";
            };
            c = {
              gen = "R";
              np = "R";
            };
          };
        };
        struct = {
          plain = {
            a = {
              gen = "R";
              np = "R";
            };
            b = {
              gen = "R";
              np = "R";
            };
            c = {
              gen = "R";
              np = "R";
            };
          };
          checked = {
            a = {
              gen = "R";
              np = "R";
            };
            b = {
              gen = "R";
              np = "R";
            };
            c = {
              gen = "R";
              np = "R";
            };
          };
          mk = {
            a = {
              gen = "R";
              np = "R";
            };
            b = {
              gen = "R";
              np = "R";
            };
            c = {
              gen = "R";
              np = "R";
            };
          };
        };
        attrsOf = {
          plain = {
            a = {
              gen = "S";
              np = "S";
            };
            b = {
              gen = "S";
              np = "S";
            };
            c = {
              gen = "S";
              np = "S";
            };
          };
          checked = {
            a = {
              gen = "S";
              np = "S";
            };
            b = {
              gen = "S";
              np = "S";
            };
            c = {
              gen = "R";
              np = "S";
            };
          };
          mk = {
            a = {
              gen = "S";
              np = "S";
            };
            b = {
              gen = "S";
              np = "S";
            };
            c = {
              gen = "R";
              np = "S";
            };
          };
        };
      };
    };
  };
}
