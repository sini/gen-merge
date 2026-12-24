# `verifyValue` at a type whose own fold changes or refuses one definition: the judgement is the fold's, so a value
# the raw definition's domain takes and the merged value's does not is never `null`, bare and at every kind of position.
# Red at gen-merge main 82428d47: one definition of a gen record never reached its fold, so each refused row read `null`.
# The text of a fold's own throw is on the error plane (`../tests-error/carriage-and-verify.nix`, `verify-value`).
# The last two tests pin answers that are known to differ from the option's, each with its reason.
{ genMerge, nixpkgsLib, ... }:
let
  gm = genMerge;
  t = gm.types;
  nl = nixpkgsLib;
  nt = nl.types;
  inherit (builtins)
    attrNames
    deepSeq
    elemAt
    head
    isInt
    mapAttrs
    seq
    tryEval
    ;
  only = defs: (head defs).value;
  pick = v: if v == 22 then throw "no 22" else v;
  no22 = _: defs: pick (only defs);
  under100 = v: if isInt v && v < 100 then null else "must be under 100";
  # takes an int below 100 and holds ten times it
  tenfold = t.mkOptionType {
    name = "tenfold";
    verify = under100;
    merge = _: defs: only defs * 10;
  };
  picky = t.mkOptionType {
    name = "picky";
    verify = v: if isInt v then null else "not an int";
    merge = no22;
  };
  pickyCheck = t.mkOptionType {
    name = "picky-check";
    check = isInt;
    merge = no22;
  };
  # states neither `check` nor `verify`: only its merge refuses
  silent = t.mkOptionType {
    name = "silent";
    merge = no22;
  };
  # its text reads the first step of its position, which the judged value itself has none of
  positional = t.mkOptionType {
    name = "positional";
    check = isInt;
    merge =
      loc: defs: if only defs == 22 then throw "option ${head loc}: 22 is not allowed" else only defs;
  };
  foreignSilent = nl.mkOptionType {
    name = "foreign-silent";
    merge = no22;
  };
  port = nt.coercedTo nt.str nl.toInt (nt.ints.between 1 99);
  # its `verify` judges the merged number, which the string "22" is not until it is coerced
  no22Port = gm.mkOptionType (port // { verify = v: if v == 22 then "22 is taken" else null; });
  ints = nt.listOf nt.int;
  foreignSub = nt.submodule { options.i = nl.mkOption { type = nt.int; }; };
  named = nt.submodule (
    { name, ... }:
    {
      options.n = nl.mkOption {
        type = nt.str;
        default = name;
      };
    }
  );
  # gen-schema's `refined` in small: a gen record over `base`, whose fold is the base's
  refine =
    ok: base:
    let
      self = gm.mkOptionType (
        removeAttrs base [
          "functor"
          "typeMerge"
          "__mint"
          "__okAt"
          "__payload"
          "__sealed"
          "__typeSelf"
        ]
        // {
          verify =
            v:
            if !(base.check v) then
              "not of the base"
            else if ok v then
              null
            else
              "fails the condition";
          functor = {
            name = "refine<${base.name}>";
            type = _: self;
            payload = { };
            binOp = _: _: null;
          };
          typeMerge = _: null;
          wraps = base;
        }
      );
    in
    self;
  always = refine (_: true);
  at = {
    bare = {
      type = T: T;
      value = v: v;
    };
    listOf = {
      type = t.listOf;
      value = v: [ v ];
    };
    attrsOf = {
      type = t.attrsOf;
      value = v: { a = v; };
    };
    nullOr = {
      type = t.nullOr;
      value = v: v;
    };
    submodule = {
      type = T: t.submodule { options.p = gm.mkOption { type = T; }; };
      value = v: { p = v; };
    };
    three-levels = {
      type = T: t.attrsOf (t.listOf (t.nullOr T));
      value = v: { a = [ v ]; };
    };
  };
  judged =
    type: value:
    let
      r = tryEval (
        let
          x = gm.verifyValue type value;
        in
        deepSeq x x
      );
    in
    if r.success then r.value else "THROWS";
  held =
    type: value:
    (gm.evalModuleTree { } [
      { options.o = gm.mkOption { inherit type; }; }
      { o = value; }
    ]).config.o;
  serves =
    read: type: value:
    (tryEval (read (held type value))).success;
  deep = x: deepSeq x true;
  whnf = x: seq x true;
  everywhere = T: v: mapAttrs (_: p: judged (p.type T) (p.value v)) at;
  optionServes = T: v: mapAttrs (_: p: serves deep (p.type T) (p.value v)) at;
  all = x: mapAttrs (_: _: x) at;
  payload = throw "payload";
  # row = type, value, whether an option of the type serves the value read whole
  rows = {
    converted-out = [
      tenfold
      22
      false
    ];
    converted-in = [
      tenfold
      5
      true
    ];
    raw-out = [
      tenfold
      500
      false
    ];
    derived-out = [
      (gm.deriveType { } "derived-tenfold" tenfold)
      22
      false
    ];
    derived-in = [
      (gm.deriveType { } "derived-tenfold" tenfold)
      5
      true
    ];
    throws = [
      picky
      22
      false
    ];
    throws-not = [
      picky
      5
      true
    ];
    check-throws = [
      pickyCheck
      22
      false
    ];
    check-throws-not = [
      pickyCheck
      5
      true
    ];
    silent-throws-not = [
      silent
      5
      true
    ];
    silent-refined-throws = [
      (always silent)
      22
      false
    ];
    positional-throws = [
      positional
      22
      false
    ];
    positional-throws-not = [
      positional
      5
      true
    ];
    foreign-silent-refined-throws = [
      (always foreignSilent)
      22
      false
    ];
    foreign-silent-imported-throws = [
      (gm.mkOptionType foreignSilent)
      22
      false
    ];
    foreign-silent-imported-throws-not = [
      (gm.mkOptionType foreignSilent)
      5
      true
    ];
    coerced-out = [
      port
      "500"
      false
    ];
    coerced-in = [
      port
      "22"
      true
    ];
    coercion-throws = [
      port
      "abc"
      false
    ];
    imported-coerced-out = [
      (gm.mkOptionType port)
      "500"
      false
    ];
    imported-coerced-in = [
      (gm.mkOptionType port)
      "22"
      true
    ];
    refined-coerced-out = [
      no22Port
      "22"
      false
    ];
    refined-coerced-in = [
      no22Port
      "23"
      true
    ];
    imported-list-good = [
      (gm.mkOptionType ints)
      [ 1 ]
      true
    ];
    refined-list-good = [
      (always ints)
      [ 1 ]
      true
    ];
    refined-raw = [
      (always nt.raw)
      { a = 1; }
      true
    ];
    imported-undeclared = [
      (gm.mkOptionType foreignSub)
      {
        i = 1;
        z = 2;
      }
      false
    ];
    # nixpkgs' submodule takes `name` from the last step of its position
    foreign-named = [
      named
      { }
      true
    ];
    plain-int = [
      t.int
      22
      true
    ];
  };
  onRows = f: mapAttrs (_: r: f (head r) (elemAt r 1)) rows;
in
{
  flake.tests.verify-value-fold = {
    # the option of the same type is evaluated in the same run; the second reading keeps the comparison from
    # agreeing on nothing
    test-the-judgement-is-null-exactly-where-an-option-serves = {
      expr = onRows (T: v: mapAttrs (_: r: r == null) (everywhere T v));
      expected = onRows optionServes;
    };
    test-an-option-refuses-and-serves-the-rows-it-should = {
      expr = onRows optionServes;
      expected = mapAttrs (_: r: all (elemAt r 2)) rows;
    };
    # the fold refuses these, so its own throw propagates and no reason is returned
    test-a-throwing-merge-is-never-null = {
      expr = map (T: everywhere T 22) [
        tenfold
        picky
        pickyCheck
        positional
      ];
      expected = map (_: all "THROWS") [
        1
        2
        3
        4
      ];
    };
    # a definition the domain refuses is refused before its merge, with the text it always had
    test-a-raw-definition-outside-the-type-keeps-its-reason = {
      expr = everywhere tenfold 500;
      expected = {
        bare = "`<value>': must be under 100";
        listOf = "`\"[definition 1-entry 1]\"': must be under 100";
        attrsOf = "`a': must be under 100";
        nullOr = "`<value>': `nullOr' cannot consume a int (<value>)";
        submodule = "`p': must be under 100";
        three-levels = "`a.\"[definition 1-entry 1]\"': `nullOr' cannot consume a int (<value>)";
      };
    };
    # an element of a type stating no `check` or `verify` is not read, though all but `raw` have a fold of their own. A
    # missing attribute is an abort `tryEval` does not catch, so reading it stops the evaluation.
    test-an-element-under-a-type-stating-no-check-is-not-read = {
      expr =
        map
          (T: {
            judged = judged (t.lazyAttrsOf T) { a = payload; };
            judged-abort = judged (t.lazyAttrsOf T) { a = { }.missing; };
            keys = serves (x: whnf (attrNames x)) (t.lazyAttrsOf T) { a = payload; };
            whole = serves deep (t.lazyAttrsOf T) { a = payload; };
          })
          [
            t.unspecified
            t.anything
            t.raw
            silent
          ];
      expected =
        map
          (_: {
            judged = null;
            judged-abort = null;
            keys = true;
            whole = false;
          })
          [
            1
            2
            3
            4
          ];
    };
    # a part of an element is read only where the type's own fold reads it, so where an option stops as well once
    # that element is read. `keys` is the option's outer key names, which it serves either way.
    test-a-part-is-read-only-where-an-option-reading-the-element-reads-it =
      let
        reads = merge: args: t.mkOptionType ({ name = "reads"; } // args // { inherit merge; });
        readsB = _: defs: seq ((only defs).b or null) (only defs);
        same = _: only;
        part = {
          b = payload;
        };
        row = T: v: {
          judged = judged (t.lazyAttrsOf T) { k = v; } == null;
          keys = serves (x: whnf (attrNames x)) (t.lazyAttrsOf T) { k = v; };
          element = serves (x: whnf x.k) (t.lazyAttrsOf T) { k = v; };
        };
        reading = {
          gen-anything-refined = row (always t.anything) part;
          anything-refined = row (always nt.anything) part;
          anything-imported = row (gm.mkOptionType nt.anything) part;
          attrsOf-raw-imported = row (gm.mkOptionType (nt.attrsOf nt.raw)) part;
          listOf-raw-imported = row (gm.mkOptionType (nt.listOf nt.raw)) [ payload ];
          own-check = row (reads readsB { check = builtins.isAttrs; }) part;
          own-verify = row (reads readsB { verify = _: null; }) part;
          own-refined = row (always (reads readsB { })) part;
        };
        handingBack = {
          raw-refined = row (always nt.raw) part;
          attrs-refined = row (always nt.attrs) part;
          raw-imported = row (gm.mkOptionType nt.raw) part;
          gen-attrs = row t.attrs part;
          own-check = row (reads same { check = builtins.isAttrs; }) part;
          own-verify = row (reads same { verify = _: null; }) part;
        };
      in
      {
        expr = { inherit reading handingBack; };
        expected = {
          reading = mapAttrs (_: _: {
            judged = false;
            keys = true;
            element = false;
          }) reading;
          handingBack = mapAttrs (_: _: {
            judged = true;
            keys = true;
            element = true;
          }) handingBack;
        };
      };
    # as a flake's `self` does: read whole, it is an uncatchable abort
    test-a-value-that-contains-itself-is-judged =
      let
        self = {
          name = "f";
          inherit self;
        };
        isF = refine (v: v.name == "f") nt.raw;
      in
      {
        expr = [
          (judged isF self)
          (held isF self).name
          (judged isF { name = "g"; })
        ];
        expected = [
          null
          "f"
          "`<value>': fails the condition"
        ];
      };
    # several surviving definitions still meet in the fold
    test-disagreeing-definitions-are-never-null = {
      expr = {
        differ = judged t.int (
          gm.mkMerge [
            1
            2
          ]
        );
        agree = judged t.int (
          gm.mkMerge [
            1
            1
          ]
        );
      };
      expected = {
        differ = "THROWS";
        agree = null;
      };
    };
    # each value holds a payload that throws when read; an option of the type serves its head without reading it
    test-the-judgement-forces-no-payload-an-option-does-not = {
      expr =
        let
          row = read: T: v: {
            judged = judged T v;
            option = serves read T v;
          };
          keys = x: whnf (attrNames x);
        in
        {
          attrs = row keys t.attrs { a = payload; };
          attrs-below = row (x: keys x.k) (t.attrsOf t.attrs) { k.a = payload; };
          refined-raw = row whnf (always nt.raw) { a = payload; };
          refined-attrs = row whnf (always nt.attrs) { a = payload; };
          imported-raw = row whnf (gm.mkOptionType nt.raw) { a = payload; };
          own-merge = row whnf silent { a = payload; };
          deferred-module = row (x: whnf (head x)) (t.listOf t.deferredModule) [ { config = payload; } ];
        };
      expected =
        mapAttrs
          (_: _: {
            judged = null;
            option = true;
          })
          {
            attrs = 1;
            attrs-below = 2;
            refined-raw = 3;
            refined-attrs = 4;
            imported-raw = 5;
            own-merge = 6;
            deferred-module = 7;
          };
    };

    # KNOWN WRONG: `null` where an option read whole refuses. A gen record's fold is run to its head, and what lies
    # below the head of the value it returns is not read: nixpkgs does not publish which part of a value a type judged
    # and which it handed back, and reading all of it would refuse the payloads of the test above. The rows named
    # `no-check` have another reason: a type that states no check cannot be judged without reading an entry nobody asked
    # for, and one that aborts would stop the evaluation where an option serves the keys.
    test-known-wrong-a-refusal-below-the-head-of-a-fold-reads-null = {
      expr =
        mapAttrs
          (_: r: {
            judged = judged (head r) (elemAt r 1);
            option = serves deep (head r) (elemAt r 1);
          })
          {
            refined-container = [
              (always ints)
              [ "x" ]
            ];
            refined-container-in-a-gen-one = [
              (t.attrsOf (always ints))
              { a = [ "x" ]; }
            ];
            imported-container = [
              (gm.mkOptionType ints)
              [ "x" ]
            ];
            refined-submodule = [
              (always foreignSub)
              { i = "x"; }
            ];
            refined-submodule-in-a-gen-container = [
              (t.attrsOf (always foreignSub))
              { a.i = "x"; }
            ];
            refined-nixpkgs-anything = [
              (always nt.anything)
              {
                a = nl.mkMerge [
                  1
                  2
                ];
              }
            ];
            own-merge = [
              (t.mkOptionType {
                name = "wraps";
                merge = _: defs: { w = pick (only defs); };
              })
              22
            ];
            # the conflict is inside the value, below the head of gen's own fold
            gen-anything = [
              t.anything
              {
                a = gm.mkMerge [
                  1
                  2
                ];
              }
            ];
            no-check = [
              silent
              22
            ];
            no-check-in-a-container = [
              (t.attrsOf silent)
              { a = 22; }
            ];
            no-check-in-a-list = [
              (t.listOf silent)
              [ 22 ]
            ];
            no-check-in-a-submodule = [
              (t.submodule { options.p = gm.mkOption { type = silent; }; })
              { p = 22; }
            ];
            no-check-gen-anything-in-a-container = [
              (t.attrsOf t.anything)
              { k.a = payload; }
            ];
            no-check-derived = [
              (gm.deriveType { } "derived-silent" silent)
              22
            ];
            no-check-gen-anything-throwing-part = [
              t.anything
              { a = payload; }
            ];
            no-check-gen-unspecified-differing = [
              t.unspecified
              (gm.mkMerge [
                1
                2
              ])
            ];
            # `postFold`'s function is applied where an option is read, not by the fold the judgement runs
            post-fold = [
              (t.postFold pick t.int)
              22
            ];
          };
      expected =
        mapAttrs
          (_: _: {
            judged = null;
            option = false;
          })
          {
            refined-container = 1;
            refined-container-in-a-gen-one = 2;
            imported-container = 3;
            refined-submodule = 4;
            refined-submodule-in-a-gen-container = 5;
            refined-nixpkgs-anything = 6;
            own-merge = 7;
            gen-anything = 8;
            no-check = 9;
            no-check-in-a-container = 10;
            no-check-derived = 11;
            no-check-gen-anything-throwing-part = 12;
            no-check-gen-unspecified-differing = 13;
            no-check-in-a-list = 14;
            no-check-in-a-submodule = 15;
            no-check-gen-anything-in-a-container = 16;
            post-fold = 17;
          };
    };
    # KNOWN WRONG: a refusal where an option serves the value. A bare nixpkgs type's value is read to its bottom, for
    # the reason above, so a payload no type judges is forced; and `verify` is asked of the raw definition before the
    # merge that would have made it good.
    test-known-wrong-a-value-an-option-serves-is-refused = {
      expr =
        mapAttrs
          (_: r: {
            judged = judged (head r) (elemAt r 1);
            option = serves whnf (head r) (elemAt r 1);
          })
          {
            raw = [
              nt.raw
              { a = payload; }
            ];
            nullOr-raw = [
              (nt.nullOr nt.raw)
              { a = payload; }
            ];
            lazyAttrsOf-raw = [
              (nt.lazyAttrsOf nt.raw)
              { a = payload; }
            ];
            submodule-raw = [
              (nt.submodule { options.p = nl.mkOption { type = nt.raw; }; })
              { p.a = payload; }
            ];
            # the domain is asked of the definition, which reads it to its head
            lazyAttrsOf-a-checked-type = [
              (t.lazyAttrsOf pickyCheck)
              { a = payload; }
            ];
            repairing-merge = [
              (t.mkOptionType {
                name = "repairs";
                verify = v: if isInt v then null else "not an int";
                merge = _: defs: builtins.stringLength (toString (only defs));
              })
              "abc"
            ];
          };
      expected =
        mapAttrs
          (_: judged: {
            inherit judged;
            option = true;
          })
          {
            raw = "THROWS";
            nullOr-raw = "THROWS";
            lazyAttrsOf-raw = "THROWS";
            submodule-raw = "THROWS";
            lazyAttrsOf-a-checked-type = "THROWS";
            repairing-merge = "`<value>': not an int";
          };
    };
  };
}
