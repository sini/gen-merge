# THE VERDICT TRAVELS WITH THE VALUE (`interface.exportTypeWith`'s `merge.v2`). A record gen exports with a
# `v2` answers `{ headError, value, valueMeta }`, and its `value` refuses whenever its `headError` is non-null.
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
in
{
  flake.tests.v2-value-guard = {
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
