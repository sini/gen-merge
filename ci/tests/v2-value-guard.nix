# THE VERDICT TRAVELS WITH THE VALUE (`interface.exportTypeWith`'s `merge.v2`). This export
# answers `{ headError, value, valueMeta }`, and its `value` refuses whenever its `headError` is non-null.
# A caller that keeps the value and erases the head (`// { headError = null; }`, or a fresh record carrying
# `m.value`) therefore serves no rejected value: ADR-0039 ledger item (c), "a rejecting value that is read
# refuses, even when masked".
#
# The breach class is a record whose head rejects while its fold still succeeds: a `defineType` copy whose
# published `check` refuses everything over a union whose fold takes 5. Without the guard its `value` is 5.
#
# What the guard must NOT do: fire on a probe. A union that reads a member's `headError` as data and selects
# another member never forces the rejected member's `value`, so union fallback still serves.
#
# The same guard on a door copy (`verifiedMerge`'s `v2` and `verifiedMerge.lifted`): a `defineType` copy of a stock
# `str` whose CHECK rejects an int states a non-null `headError`, and its value refuses too, where it served the int
# before. A rejection by its `verify` refused already (the control). These moves are served -> refused corrections.
#
# What the guard does NOT fix: the `w-` cells at the end are open defects of a foreign reader (nixpkgs'
# `coercedTo`) that decides by `check` and `headError` and serves a value it never asked the guarded `value`
# for. They are pinned at today's (wrong) answer, with their controls, so that no reader takes the guard as
# their repair.
{
  genMerge,
  nixpkgsLib,
  modulesShLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  s = nixpkgsLib.types;
  tryV =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then { ok = r.value; } else "REFUSED";
  doors = {
    gen =
      ty: v:
      (gm.evalModuleTree { } [
        { options.o = gm.mkOption { type = ty; }; }
        { o = v; }
      ]).config.o;
    np =
      ty: v:
      (nixpkgsLib.evalModules {
        modules = [
          { options.o = nixpkgsLib.mkOption { type = ty; }; }
          { o = v; }
        ];
      }).config.o;
    # nixpkgs' lib with its `evalModules` served by this engine
    seam =
      ty: v:
      (modulesShLib.evalModules {
        modules = [
          { options.o = modulesShLib.mkOption { type = ty; }; }
          { o = v; }
        ];
      }).config.o;
  };
  ss = modulesShLib.types;
  # a door copy of a stock `str` whose verify rejects "x"; its check rejects an int
  vetoOn = T: T.str // { verify = v: if v == "x" then "VETO-X" else null; };
  # an authored v2 record over `m`, reading `m`'s own v2
  over =
    m: mode:
    m
    // {
      merge = m.merge // {
        v2 =
          args:
          let
            z = m.merge.v2 args;
          in
          if mode == "consult" then
            (
              if z.headError != null then
                {
                  headError = null;
                  valueMeta = { };
                  value = "OVR";
                }
              else
                z
            )
          else if mode == "mask" then
            z // { headError = null; }
          else if mode == "catch" then
            {
              headError = null;
              valueMeta = { };
              value =
                let
                  c = builtins.tryEval z.value;
                in
                if c.success then c.value else "REC";
            }
          else
            {
              headError = null;
              valueMeta = { };
              inherit (z) value;
            };
      };
    };
  v2At =
    ty: v:
    ty.merge.v2 {
      loc = [ "o" ];
      defs = [
        {
          file = "a";
          value = v;
        }
      ];
    };
  # a member rejecting "bad" by its verify, inside gen's union (exports v2)
  rej = t.str // {
    verify = v: if v == "bad" then "REJ-BAD" else null;
  };
  hb = t.either t.int rej;
  # the breach record: head rejects, fold takes 5
  brk = t.defineType ((t.either t.int t.str) // { check = _: false; });
  # an authored v2 record over `b`, answering with `f a`
  v2rec =
    f: b:
    b
    // {
      merge = {
        __functor =
          self: loc: defs:
          (self.v2 { inherit loc defs; }).value;
        v2 = f;
      };
    };
  maskOverBrk = v2rec (
    a:
    let
      m = brk.merge.v2 a;
    in
    {
      headError = null;
      inherit (m) value;
      valueMeta = { };
    }
  ) (t.either t.int t.str);
  consultOverBrk = v2rec (
    a:
    let
      m = brk.merge.v2 a;
    in
    if m.headError != null then
      {
        headError = null;
        value = "K";
        valueMeta = { };
      }
    else
      m
  ) (t.either t.int t.str);
  # a copy of `base` whose verify also rejects `bad`
  owe =
    base: bad:
    base
    // {
      verify =
        x:
        let
          q = if base ? verify then base.verify x else null;
        in
        if q != null then
          q
        else if x == bad then
          "rejected by the copy"
        else
          null;
    };
  wGeT = s.coercedTo (t.either (owe (t.listOf t.int) [ 7 ]) t.bool) (x: "g") s.str;
  wTcT = s.coercedTo (s.coercedTo t.int (x: [ x ]) (owe (t.listOf t.int) [ 7 ])) (x: "g") s.str;
  wTcUT = s.coercedTo (s.coercedTo t.int (x: [ x ]) (t.either (owe (t.listOf t.int) [ 7 ]) t.bool)) (
    x: "g"
  ) s.str;
  wTsT = s.coercedTo (s.coercedTo s.int (x: [ x ]) (owe (s.listOf s.int) [ 7 ])) (x: "g") s.str;
  stockEither = t.defineType (s.either s.int s.bool);
  verifiedEither = t.defineType (
    s.either s.int s.bool // { verify = v: if v == 3 then "V3" else null; }
  );
  poisonedList =
    type:
    (nixpkgsLib.evalModules {
      modules = [
        {
          options.o = nixpkgsLib.mkOption { inherit type; };
          config.o = throw "unread list definition";
        }
      ];
    }).options.o;
  guardedList = poisonedList (t.defineType (s.listOf s.int));
  # stock-shaped members rejecting every definition by their check or head, whose fold throws when it is read
  unreadFold = s.str // {
    merge = _: _: throw "unread fold";
  };
  unreadV2 = s.str // {
    check = {
      __functor = _: s.str.check;
      isV2MergeCoherent = true;
    };
    merge = {
      __functor =
        _: _: _:
        throw "unread fold";
      v2 = _: {
        headError.message = "rejected";
        value = throw "unread value";
        valueMeta = { };
        extra = "kept";
      };
    };
  };
  # a fold that keeps its definitions lazy under a check that reads none, as a non-v2 and as a v2 type
  lazyFold = defs: {
    count = builtins.length defs;
    items = map (d: d.value) defs;
  };
  lazyType = nixpkgsLib.mkOptionType {
    name = "lazy";
    check = _: true;
    merge = _: lazyFold;
  };
  lazyV2 = lazyType // {
    check = {
      __functor = _: _: true;
      isV2MergeCoherent = true;
    };
    merge = {
      __functor =
        self: loc: defs:
        (self.v2 { inherit loc defs; }).value;
      v2 = a: {
        headError = null;
        value = lazyFold a.defs;
        valueMeta = { };
      };
    };
  };
  # an authored v2 wrapper handing `inner` definitions it computes by `f`
  handing =
    f: inner:
    lazyV2
    // {
      merge = lazyV2.merge // {
        v2 = a: inner.merge.v2 (a // { defs = map f a.defs; });
      };
    };
  # a verify that throws when it is asked
  unasked = ty: ty // { verify = _: throw "unasked verify"; };
  meet =
    ty:
    (nixpkgsLib.evalModules {
      modules = [
        { options.o = nixpkgsLib.mkOption { type = ty; }; }
        { options.o = nixpkgsLib.mkOption { type = ty; }; }
      ];
    }).options.o.type;
  bothReads = ty: bad: {
    plain = tryV (doors.np ty bad);
    masked = tryV (doors.np (over ty "mask") bad);
    accepted = tryV (doors.np (over ty "mask") 4);
  };
  refuses = {
    plain = "REFUSED";
    masked = "REFUSED";
    accepted.ok = 4;
  };
  filtered = s.addCheck (s.either s.int s.str) (x: x != 5);
  twiceDeclaredList =
    type:
    (nixpkgsLib.evalModules {
      modules = [
        { options.o = nixpkgsLib.mkOption { inherit type; }; }
        {
          options.o = nixpkgsLib.mkOption { inherit type; };
          config.o = throw "unread redeclared list";
        }
      ];
    }).options.o;
  listOption = twiceDeclaredList (t.defineType (s.listOf s.int));
  stockListOption = twiceDeclaredList (s.listOf s.int);
  # one option of type `f types`, one definition module per entry of `defs`, on stock nixpkgs, on nixpkgs' lib over
  # this engine, and on this engine alone
  onEach =
    f: defs:
    let
      read =
        L: evalModules: types:
        tryV
          (evalModules (
            [ { options.o = L.mkOption { type = f types; }; } ] ++ map (v: { config.o = v; }) defs
          )).config.o;
    in
    {
      stock = read nixpkgsLib (modules: nixpkgsLib.evalModules { inherit modules; }) s;
      seam = read modulesShLib (modules: modulesShLib.evalModules { inherit modules; }) ss;
      gen = read gm (gm.evalModuleTree { }) s;
    };
  onEachAll = a: {
    stock = a;
    seam = a;
    gen = a;
  };
  nullOrModule = T: T.nullOr (T.submodule { });
in
{
  flake.tests.v2-value-guard = {
    test-carry-stock-once = {
      expr = bothReads stockEither "bad";
      expected = refuses;
    };
    test-carry-stock-twice = {
      expr = bothReads (meet stockEither) "bad";
      expected = refuses;
    };
    test-carry-verified-twice = {
      expr = bothReads (meet verifiedEither) "bad";
      expected = refuses;
    };
    test-carry-added-check-twice = {
      expr = bothReads (meet (t.defineType filtered)) 5;
      expected = refuses;
    };
    test-carry-gen-meet =
      let
        m = gm.evalModuleTree { } [
          { options.o = gm.mkOption { type = stockEither; }; }
          { options.o = gm.mkOption { type = stockEither; }; }
        ];
      in
      {
        expr = bothReads m.options.o.type "bad";
        expected = refuses;
      };
    test-carry-seam-meet =
      let
        ty = t.defineType (ss.either ss.int ss.bool);
        read =
          mask: v:
          (modulesShLib.evalModules {
            modules = [
              ({ options, ... }: {
                options.p = modulesShLib.mkOption {
                  type = if mask then over options.o.type "mask" else options.o.type;
                };
                config.p = v;
              })
              { options.o = modulesShLib.mkOption { type = ty; }; }
              { options.o = modulesShLib.mkOption { type = ty; }; }
            ];
          }).config.p;
      in
      {
        expr = {
          plain = tryV (read false "bad");
          masked = tryV (read true "bad");
          accepted = tryV (read true 4);
        };
        expected = refuses;
      };
    test-carry-stock-control = {
      expr = bothReads (meet (s.either s.int s.bool)) "bad";
      expected = refuses // {
        masked.ok = "bad";
      };
    };
    test-carry-general-arm-check =
      let
        door = t.defineType (filtered // { typeMerge = _: t.either t.int t.str; });
      in
      {
        expr = bothReads (door.typeMerge door.functor) 5;
        expected = refuses;
      };
    # the same arm where the rebuild's own head rejects: a gen record whose fold is an unguarded stock one
    test-carry-general-arm-base-head =
      let
        door = t.defineType (
          filtered // { typeMerge = _: t.either t.int t.str // { inherit (s.either s.int s.str) merge; }; }
        );
      in
      {
        expr = bothReads (door.typeMerge door.functor) true;
        expected = refuses;
      };
    # ── `nullOr` over a module set, null defined beside a value ──
    # nixpkgs' `nullOr` states the clash in its head with a `null` value. The carried record's called form reads that
    # value, so it served null and dropped the other definition, on one declaration and with no head masked
    test-carry-null-beside-a-submodule-refuses = {
      expr = [
        (onEach nullOrModule [
          null
          { }
        ])
        (onEach nullOrModule [
          { }
          null
        ])
      ];
      expected = builtins.genList (_: onEachAll "REFUSED") 2;
    };
    test-carry-null-beside-an-attrsOf-submodule-refuses =
      let
        ty = T: T.nullOr (T.attrsOf (T.submodule { }));
      in
      {
        expr = [
          (onEach ty [
            null
            { a = { }; }
          ])
          (onEach ty [
            { a = { }; }
            null
          ])
        ];
        expected = builtins.genList (_: onEachAll "REFUSED") 2;
      };
    test-carry-null-merged-beside-a-submodule-refuses = {
      expr = [
        (onEach nullOrModule [
          (nixpkgsLib.mkMerge [
            null
            { }
          ])
        ])
        (onEach nullOrModule [
          (nixpkgsLib.mkMerge [
            { }
            null
          ])
        ])
      ];
      expected = builtins.genList (_: onEachAll "REFUSED") 2;
    };
    # the controls: a set of definitions that agree on null serves
    test-carry-null-or-submodule-agreeing-definitions-serve = {
      expr = map (onEach nullOrModule) [
        [ null ]
        [
          null
          null
        ]
        [ { } ]
        [
          { }
          { }
        ]
      ];
      expected = map (v: onEachAll { ok = v; }) [
        null
        null
        { }
        { }
      ];
    };
    # a door copy that owes a `verify`: gen's fold reads its called form, which carries no head
    test-carry-null-beside-a-verified-submodule-copy-refuses =
      let
        ty = T: t.defineType (nullOrModule T // { verify = _: null; });
      in
      {
        expr = [
          (onEach ty [
            null
            { }
          ])
          (onEach ty [
            { }
            null
          ])
          (onEach ty [ { } ])
        ];
        expected = [
          (onEachAll "REFUSED")
          (onEachAll "REFUSED")
          (onEachAll { ok = { }; })
        ];
      };
    # a freeform type is merged by its called form too. The door's check is enforced there (ADR-0039, den-hoag-f66c6):
    # a definition the author's own check rejects refuses, where nixpkgs' `addCheck` alone, never asked at a freeform
    # site, serves it. An accepted definition serves
    test-carry-door-check-is-enforced-at-a-freeform-type =
      let
        checked = T: T.addCheck (T.attrsOf (T.submodule { })) (x: !(x ? refused));
        within = ty: T: T.submodule { freeformType = ty T; };
        door = within (T: t.defineType (checked T));
        # the same copy owing a `verify`
        verified = within (T: t.defineType (checked T // { verify = _: null; }));
      in
      {
        expr = {
          rejected = onEach door [ { refused = { }; } ];
          accepted = onEach door [ { kept = { }; } ];
          rejectedVerified = onEach verified [ { refused = { }; } ];
          acceptedVerified = onEach verified [ { kept = { }; } ];
          withoutTheDoor = (onEach (within checked) [ { refused = { }; } ]).stock;
        };
        expected = {
          rejected = onEachAll "REFUSED";
          accepted = onEachAll { ok.kept = { }; };
          rejectedVerified = onEachAll "REFUSED";
          acceptedVerified = onEachAll { ok.kept = { }; };
          withoutTheDoor.ok.refused = { };
        };
      };
    # a check carried onto a base that accepts, beside an owed `verify`, read by the called form
    test-carry-added-check-beside-a-verify-refuses-by-its-called-form =
      let
        called = (meet (t.defineType (filtered // { verify = _: null; }))).merge [ "o" ];
        def = value: [
          {
            file = "a";
            inherit value;
          }
        ];
      in
      {
        expr = map (v: tryV (called (def v))) [
          5
          4
        ];
        expected = [
          "REFUSED"
          { ok = 4; }
        ];
      };
    # the element of a container declared twice, owing its own `verify`: `verifiedMerge` lies on the join's unguarded
    # element there, so its guard is the only one
    test-carry-verified-element-of-a-twice-declared-container-refuses =
      let
        container = t.defineType (s.attrsOf (s.either s.int s.bool // { verify = _: null; }));
        met =
          (gm.evalModuleTree { } [
            { options.o = gm.mkOption { type = container; }; }
            { options.o = gm.mkOption { type = container; }; }
          ]).options.o.type;
        read =
          v:
          let
            r = v2At met.nestedTypes.elemType v;
          in
          {
            rejected = r.headError != null;
            value = tryV r.value;
          };
      in
      {
        expr = map read [
          "bad"
          4
        ];
        expected = [
          {
            rejected = true;
            value = "REFUSED";
          }
          {
            rejected = false;
            value.ok = 4;
          }
        ];
      };
    # a foreign head stating no message still refuses, catchably, where the merge is called directly
    test-carry-rejecting-head-without-a-message-refuses =
      let
        silent = s.either s.int s.bool // {
          merge = {
            __functor =
              self: loc: defs:
              (self.v2 { inherit loc defs; }).value;
            v2 = _: {
              headError = { };
              value = 1;
              valueMeta = { };
            };
          };
        };
        door = t.defineType (filtered // { typeMerge = _: silent; });
      in
      {
        expr = tryV (
          (door.typeMerge door.functor).merge
            [ "o" ]
            [
              {
                file = "a";
                value = 1;
              }
            ]
        );
        expected = "REFUSED";
      };
    # OPEN DEFECT (den-hoag-vvwui), pinned at today's answer: below a stock `coercedTo` the clash is lost on another
    # path, so null is served and the other definition dropped where nixpkgs refuses
    test-carry-null-beside-a-coerced-submodule-open-serves-null =
      let
        ty = T: T.coercedTo T.int (_: { }) (nullOrModule T);
      in
      {
        expr = [
          (onEach ty [
            null
            { }
          ])
          (onEach ty [
            { }
            null
          ])
        ];
        expected = builtins.genList (_: {
          stock = "REFUSED";
          seam.ok = null;
          gen.ok = null;
        }) 2;
      };
    # OPEN DEFECT (den-hoag-vvwui), pinned at today's answer: on a type declared twice the head is decided before the
    # record is chosen, so a metadata read forces the definition and throws. The stock twin serves
    test-carry-metadata-open-forces-the-definition = {
      expr = {
        twice = tryV (builtins.attrNames listOption.valueMeta);
        stockTwice = tryV (builtins.attrNames stockListOption.valueMeta);
      };
      expected = {
        twice = "REFUSED";
        stockTwice.ok = [
          "_internal"
          "list"
        ];
      };
    };
    test-carry-demanded-poison = {
      expr = tryV listOption.value;
      expected = "REFUSED";
    };
    test-lifted-stock-either-refuses-its-rejected-value = {
      expr =
        let
          r = v2At stockEither "bad";
        in
        {
          rejected = r.headError != null;
          value = tryV r.value;
        };
      expected = {
        rejected = true;
        value = "REFUSED";
      };
    };
    test-masked-stock-either-without-verify-refuses-on-nixpkgs-door = {
      expr = tryV (doors.np (over stockEither "mask") "bad");
      expected = "REFUSED";
    };
    test-verified-merge-after-two-declarations-refuses-its-rejected-value = {
      expr =
        let
          met = nixpkgsLib.evalModules {
            modules = [
              { options.o = nixpkgsLib.mkOption { type = verifiedEither; }; }
              { options.o = nixpkgsLib.mkOption { type = verifiedEither; }; }
            ];
          };
          r = v2At met.options.o.type "bad";
        in
        {
          rejected = r.headError != null;
          value = tryV r.value;
        };
      expected = {
        rejected = true;
        value = "REFUSED";
      };
    };
    test-lifted-list-metadata-leaves-the-definition-unread = {
      expr = map (o: tryV (builtins.attrNames o.valueMeta)) [
        guardedList
        (poisonedList (s.listOf s.int))
      ];
      expected = builtins.genList (_: {
        ok = [
          "_internal"
          "list"
        ];
      }) 2;
    };
    test-lifted-list-value-demands-the-definition = {
      expr = tryV guardedList.value;
      expected = "REFUSED";
    };
    # a union selecting past a rejecting door copy neither folds the rejected value nor asks its verify
    test-union-past-a-rejecting-door-copy-leaves-its-value-and-verify-unread = {
      expr = map (m: tryV (doors.np (s.either (t.defineType m) s.int) 7)) [
        (unasked unreadFold)
        unreadV2
        (unasked unreadV2)
      ];
      expected = builtins.genList (_: { ok = 7; }) 3;
    };
    # the coherence a check declares is no verdict: a copy replacing a v2 base's check by one that rejects everything,
    # still marked coherent, is asked that check, so its head rejects and its value refuses where the base accepts
    test-door-copy-marked-coherent-is-still-asked-its-check = {
      expr =
        let
          ty = t.defineType (
            s.either s.int s.bool
            // {
              check = {
                __functor = _: _: false;
                isV2MergeCoherent = true;
              };
            }
          );
          r = v2At ty 3;
        in
        {
          baseAccepts = (v2At (s.either s.int s.bool) 3).headError == null;
          rejected = r.headError != null;
          value = tryV r.value;
          np = tryV (doors.np ty 3);
        };
      expected = {
        baseAccepts = true;
        rejected = true;
        value = "REFUSED";
        np = "REFUSED";
      };
    };
    # a copy's check is asked of a definition's value, never of the definition itself: an authored wrapper may compute
    # the definitions it hands on, and a check that reads none leaves them unread
    test-door-copy-check-leaves-an-unread-definition-unread = {
      expr = map (inner: tryV (doors.np (handing (_: throw "unread definition") inner) "one").count) [
        (t.defineType (lazyType // { verify = _: null; }))
        (t.defineType lazyV2)
        (s.addCheck lazyV2 (_: true))
      ];
      expected = builtins.genList (_: { ok = 1; }) 3;
    };
    # the same where the wrapper reads the option it defines. Forcing the definition is an infinite recursion, which no
    # `tryEval` catches, so a red here aborts the suite
    test-door-copy-check-serves-definitions-read-from-the-option-itself = {
      expr =
        map
          (
            inner:
            (nixpkgsLib.evalModules {
              modules = [
                (
                  { config, ... }:
                  {
                    options.o = nixpkgsLib.mkOption {
                      type = handing (d: if config.o.count > 1 then d // { value = "many"; } else d) inner;
                    };
                    config.o = "one";
                  }
                )
              ];
            }).config.o
          )
          [
            (t.defineType (lazyType // { verify = _: null; }))
            (t.defineType lazyV2)
            (s.addCheck lazyV2 (_: true))
          ];
      expected = builtins.genList (_: {
        count = 1;
        items = [ "one" ];
      }) 3;
    };
    # a foreign head stating no message: the value still refuses, catchably, with and without a `verify`
    test-door-copy-of-a-head-without-a-message-refuses-its-value =
      let
        silent = lazyV2 // {
          merge = lazyV2.merge // {
            v2 = _: {
              headError = { };
              value = 1;
              valueMeta = { };
            };
          };
        };
        # its `verify` carried onto a rebuild that answers with that head
        rebuilt = t.defineType (
          s.either s.int s.str
          // {
            verify = _: null;
            typeMerge = _: silent;
          }
        );
      in
      {
        expr = map (ty: tryV (v2At ty 1).value) [
          (t.defineType silent)
          (t.defineType (silent // { verify = _: null; }))
          (rebuilt.typeMerge rebuilt.functor)
        ];
        expected = [
          "REFUSED"
          "REFUSED"
          "REFUSED"
        ];
      };
    # the record a door copy answers: a non-v2 base's is the protocol's three fields, a v2 base's keeps its own
    test-door-copy-record-fields = {
      expr = map (m: builtins.attrNames (v2At (t.defineType m) 5)) [
        (vetoOn s)
        unreadV2
      ];
      expected = [
        [
          "headError"
          "value"
          "valueMeta"
        ]
        [
          "extra"
          "headError"
          "value"
          "valueMeta"
        ]
      ];
    };
    # ── the breach: RED (serves 5) without the guard ──
    # the population: the breach record exports v2, and its head rejects 5
    test-breach-record-exports-v2-and-its-head-rejects = {
      expr = {
        hasV2 = brk.merge ? v2;
        headRejects = (v2At brk 5).headError != null;
      };
      expected = {
        hasV2 = true;
        headRejects = true;
      };
    };
    test-breach-value-refuses-when-its-head-rejects = {
      expr = tryV (v2At brk 5).value;
      expected = "REFUSED";
    };
    # nixpkgs' door, an authored record carrying the breach record's value with its head erased
    test-masked-breach-refuses-on-nixpkgs-door = {
      expr = tryV (doors.np maskOverBrk 5);
      expected = "REFUSED";
    };
    # gen's door: the breach record is refused by gen's own engine (unchanged by the guard), and gen's door
    # does not run the authored v2 of the masking record, so it folds `either int str` and serves 5 legitimately
    test-breach-on-gen-door = {
      expr = {
        breach = tryV (doors.gen brk 5);
        masked = tryV (doors.gen maskOverBrk 5);
      };
      expected = {
        breach = "REFUSED";
        masked.ok = 5;
      };
    };
    # authored recovery that tests the verdict as data and never forces the rejected value still serves
    test-consult-over-breach-serves-the-replacement = {
      expr = tryV (doors.np consultOverBrk 5);
      expected.ok = "K";
    };

    # ── the guard does not fire on an accepted value or on a probe ──
    test-accepted-value-serves = {
      expr = v2At hb "s";
      expected = {
        headError = null;
        value = "s";
        valueMeta = { };
      };
    };
    # a union that reads a member's head as data and selects the next member never forces the rejected value
    test-union-fallback-serves-past-a-rejecting-gen-member = {
      expr = {
        stockNp = doors.np (s.either hb s.str) "bad";
        stockGen = doors.gen (s.either hb s.str) "bad";
        genGen = doors.gen (t.either hb t.str) "bad";
        genNp = doors.np (t.either hb t.str) "bad";
        allBadNp = tryV (doors.np (s.either hb (s.addCheck s.str (v: v != "bad"))) "bad");
      };
      expected = {
        stockNp = "bad";
        stockGen = "bad";
        genGen = "bad";
        genNp = "bad";
        allBadNp = "REFUSED";
      };
    };

    # ── the door copy: a CHECK rejection refuses its value too (served 5 before the guard) ──
    test-door-copy-check-rejection-value-refuses = {
      expr =
        let
          r = v2At (t.defineType (vetoOn s)) 5;
        in
        {
          headRejects = r.headError != null;
          value = tryV r.value;
        };
      expected = {
        headRejects = true;
        value = "REFUSED";
      };
    };
    # the control: a VERIFY rejection refused already
    test-door-copy-verify-rejection-value-refuses = {
      expr =
        let
          r = v2At (t.defineType (vetoOn s)) "x";
        in
        {
          headRejects = r.headError != null;
          value = tryV r.value;
        };
      expected = {
        headRejects = true;
        value = "REFUSED";
      };
    };
    # a mask, a no-catch and a catch over the door copy, below a container and at the root, on both nixpkgs doors
    test-door-copy-masked-check-rejection-refuses = {
      expr = {
        maskSeam = tryV (doors.seam (ss.attrsOf (over (t.defineType (vetoOn ss)) "mask")) { a = 5; }).a;
        noCatchSeam =
          tryV
            (doors.seam (ss.attrsOf (over (t.defineType (vetoOn ss)) "nocatch")) { a = 5; }).a;
        maskTopSeam = tryV (doors.seam (over (t.defineType (vetoOn ss)) "mask") 5);
        maskNp = tryV (doors.np (s.attrsOf (over (t.defineType (vetoOn s)) "mask")) { a = 5; }).a;
        noCatchNp = tryV (doors.np (s.attrsOf (over (t.defineType (vetoOn s)) "nocatch")) { a = 5; }).a;
        maskTopNp = tryV (doors.np (over (t.defineType (vetoOn s)) "mask") 5);
      };
      expected = {
        maskSeam = "REFUSED";
        noCatchSeam = "REFUSED";
        maskTopSeam = "REFUSED";
        maskNp = "REFUSED";
        noCatchNp = "REFUSED";
        maskTopNp = "REFUSED";
      };
    };
    # the catch twin: the refused value is caught and replaced, so the author's recovery serves (served 5 before)
    test-door-copy-caught-check-rejection-serves-the-recovery = {
      expr = {
        seam = tryV (doors.seam (ss.attrsOf (over (t.defineType (vetoOn ss)) "catch")) { a = 5; }).a;
        np = tryV (doors.np (s.attrsOf (over (t.defineType (vetoOn s)) "catch")) { a = 5; }).a;
      };
      expected = {
        seam.ok = "REC";
        np.ok = "REC";
      };
    };
    # controls: an accepted value serves through the mask, and a consult replaces without forcing the value
    test-door-copy-accepted-and-consulted-serve = {
      expr = {
        okSeam = doors.seam (ss.attrsOf (over (t.defineType (vetoOn ss)) "mask")) { a = "y"; };
        okNp = doors.np (s.attrsOf (over (t.defineType (vetoOn s)) "mask")) { a = "y"; };
        consultNp = tryV (doors.np (s.attrsOf (over (t.defineType (vetoOn s)) "consult")) { a = 5; }).a;
      };
      expected = {
        okSeam.a = "y";
        okNp.a = "y";
        consultNp.ok = "OVR";
      };
    };
    # a door copy over a stock v2 base (nixpkgs' `either`, whose own value is unguarded by nixpkgs' design): the
    # copy's value refuses, the stock record's own stays nixpkgs'
    test-door-copy-over-stock-v2-base = {
      expr =
        let
          base = s.either s.int s.bool;
          copy = v2At (t.defineType (base // { verify = v: null; })) "bad";
          stock = v2At base "bad";
        in
        {
          copyHeadRejects = copy.headError != null;
          copyValue = tryV copy.value;
          masked = tryV (doors.np (over (t.defineType (base // { verify = v: null; })) "mask") "bad");
          stockHeadRejects = stock.headError != null;
          stockValue = tryV stock.value;
        };
      expected = {
        copyHeadRejects = true;
        copyValue = "REFUSED";
        masked = "REFUSED";
        stockHeadRejects = true;
        stockValue.ok = "bad";
      };
    };

    # ── OPEN, NOT FIXED BY THE GUARD: foreign-reader defects (den-hoag-50dn8), pinned at today's answer ──
    # Unchanged, still open. nixpkgs' `coercedTo` over gen's `either` of a `listOf int` copy rejecting [7]: it
    # neither coerces (the head rejects) nor refuses (the check accepts), and serves [7] where only a string is
    # allowed. The guard is not credited: the served value is not the guarded `value` of a rejecting head.
    test-w-wGe-open-serves-the-rejected-list = {
      expr = {
        gen = tryV (doors.gen wGeT [ 7 ]);
        np = tryV (doors.np wGeT [ 7 ]);
      };
      expected = {
        gen.ok = [ 7 ];
        np.ok = [ 7 ];
      };
    };
    # its controls: what was served is no string; the copy and the union both reject [7]; the union's check
    # accepts it; the stock spelling (verify is no stock field) coerces to "g", and the stock addCheck twin refuses
    test-w-wGe-controls = {
      expr = {
        servedIsString = s.str.check [ 7 ];
        copyRejects = (owe (t.listOf t.int) [ 7 ]).verify [ 7 ];
        unionHeadRejects = (v2At (t.either (owe (t.listOf t.int) [ 7 ]) t.bool) [ 7 ]).headError != null;
        unionCheckAccepts = (t.either (owe (t.listOf t.int) [ 7 ]) t.bool).check [ 7 ];
        stock = tryV (
          doors.np (s.coercedTo (s.either (owe (s.listOf s.int) [ 7 ]) s.bool) (x: "g") s.str) [ 7 ]
        );
        stockAddCheck = tryV (
          doors.np
            (s.coercedTo (s.either (s.addCheck (s.listOf s.int) (x: x != [ 7 ])) s.bool) (x: "g") s.str)
            [
              7
            ]
        );
      };
      expected = {
        servedIsString = false;
        copyRejects = "rejected by the copy";
        unionHeadRejects = true;
        unionCheckAccepts = true;
        stock.ok = "g";
        stockAddCheck = "REFUSED";
      };
    };
    # The wTc family at this tree's spelling (the inner coercion is nixpkgs' own `coercedTo`). Unchanged, still
    # open where it serves a non-string: the union form on nixpkgs' door serves the int 7.
    test-w-wTc-family-unchanged = {
      expr = {
        wTcGen = tryV (doors.gen wTcT 7);
        wTcNp = tryV (doors.np wTcT 7);
        wTcUGen = tryV (doors.gen wTcUT 7);
        wTcUNp = tryV (doors.np wTcUT 7);
        wTsGen = tryV (doors.gen wTsT 7);
        wTsNp = tryV (doors.np wTsT 7);
        stockAddCheck = tryV (
          doors.np (s.coercedTo (s.coercedTo s.int (x: [ x ]) (s.addCheck (s.listOf s.int) (x: x != [ 7 ]))) (
            x: "g"
          ) s.str) 7
        );
        wTcUNpServedIsString = s.str.check 7;
      };
      expected = {
        wTcGen.ok = "g";
        wTcNp.ok = "g";
        wTcUGen = "REFUSED";
        wTcUNp.ok = 7;
        wTsGen.ok = "g";
        wTsNp.ok = "g";
        stockAddCheck = "REFUSED";
        wTcUNpServedIsString = false;
      };
    };
  };
}
