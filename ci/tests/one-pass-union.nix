# Producer-authorized single-pass choice on a re-homed left union (the one-definition arm of `either`).
# Guards check < head < value, F1 nested-defect deferral, verify on/below members, lazy unread
# definitions (P-self), and every single-def/multi-def guard condition. Every fixture here is
# self-referential (or holds a gen nesting submodule) so every cell enters the new path.
{
  genMerge,
  nixpkgsLib,
  modulesShLib,
  genAlgebra,
  ...
}:
let
  t = genMerge.types;
  np = nixpkgsLib;
  lib = modulesShLib;
  lt = lib.types;

  read =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then r.value else "refused";

  serve =
    type: v:
    read (
      (lib.evalModules {
        modules = [
          { options.o = lib.mkOption { inherit type; }; }
          { config.o = v; }
        ];
      }).config.o
    );

  serveMany =
    type: ds:
    read (
      (lib.evalModules {
        modules = [
          { options.o = lib.mkOption { inherit type; }; }
        ]
        ++ builtins.genList (i: {
          _file = "f${toString i}";
          config.o = builtins.elemAt ds i;
        }) (builtins.length ds);
      }).config.o
    );

  serveGen =
    type: v:
    read (
      (genMerge.evalModuleTree { } [
        { options.o = np.mkOption { inherit type; }; }
        { config.o = v; }
      ]).config.o
    );

  owe =
    ty: bad: ty // { verify = x: if x == bad then "member veto" else (ty.verify or (_: null)) x; };

  coh = f: {
    __functor = _: f;
    isV2MergeCoherent = true;
  };

  v2t =
    name: check: head: value:
    lt.mkOptionType {
      inherit name;
      check = coh check;
      merge = {
        __functor =
          _: _: _:
          throw "V1_${name}";
        v2 =
          { loc, defs }:
          {
            headError = head defs;
            inherit value;
            valueMeta = { };
          };
      };
    };

  ok70 = v2t "ok70" builtins.isInt (_: null) 70;
  hrInt = v2t "hrInt" builtins.isInt (_: { message = "HR"; }) 0;
  hr1Int = v2t "hr1Int" builtins.isInt (_: { message = "H1"; }) 0;
  hrAttrs = v2t "hrAttrs" builtins.isAttrs (_: { message = "HR_ATTRS"; }) { };

  gsub = t.submodule {
    options.x = np.mkOption {
      type = np.types.int;
      default = 0;
    };
  };

  # Value-before-head trap: coherent v2 type whose check accepts int, headError rejects, value aborts if forced early.
  valTrap = lt.mkOptionType {
    name = "valTrap";
    check = coh builtins.isInt;
    merge = {
      __functor =
        _: _: _:
        throw "VALUE_FORCED";
      v2 = _: {
        headError = {
          message = "head rejects";
        };
        value = throw "VALUE_FORCED";
        valueMeta = { };
      };
    };
  };

  # Head-before-check trap: coherent v2 type whose check accepts int, merge.v2 aborts if asked before e5's addCheck.
  headTrap = lt.mkOptionType {
    name = "headTrap";
    check = coh builtins.isInt;
    merge = {
      __functor =
        _: _: _:
        throw "HEAD_FORCED";
      v2 = _: throw "HEAD_FORCED";
    };
  };

  # Self-referential nesting branches ensure `homedAt` re-homes both outer and inner `either` (`carried && left true`).
  nestAttrs = lt.attrsOf lt.toml;
  nestList = lt.listOf lt.toml;

  e5ValTrap = lt.either valTrap nestAttrs;
  e5HeadTrap = lt.addCheck (lt.either headTrap nestAttrs) (_: false);

  e5LeafVerify = lt.either (owe lt.int 7) nestAttrs;
  # Foreign coercedTo member holding a verify below it, inside a re-homed left union (`carried && left true`).
  e5BelowCoerced = lt.either (lt.coercedTo lt.int (x: [ x ]) (owe (t.listOf t.int) [ 7 ])) nestAttrs;
  # Foreign attrsOf member carrying a merged-value verify directly on the member, inside a re-homed left union.
  e5AttrsMemberVerify = lt.either lt.str (
    (lt.attrsOf lt.int)
    // {
      verify = x: if (x.x or 0) == 7 then "container-member-veto" else null;
    }
  );

  # Self-referential fixtures for F3 (guaranteed to enter the one-definition or multi-definition reuse arm).
  yCheckNotForced = lt.either (lt.addCheck (lt.either lt.str (lt.attrsOf yCheckNotForced)) (
    _: throw "CHECK_FORCED"
  )) (lt.either (lt.listOf yCheckNotForced) lt.int);

  yVerifyLeftUnion =
    let
      uVerify = (lt.either lt.int (lt.attrsOf yVerifyLeftUnion)) // {
        verify = x: if builtins.isAttrs x && (x.x or 0) == 7 then "left-union-veto" else null;
      };
    in
    lt.oneOf [
      uVerify
      lt.str
      (lt.listOf yVerifyLeftUnion)
    ];

  yVerifyBelowAttrs = lt.either (lt.either lt.str (lt.attrsOf (owe lt.int 7))) (
    lt.listOf yVerifyBelowAttrs
  );
  yVerifyBelowList = lt.either (lt.either lt.str (lt.listOf (owe lt.int 7))) (
    lt.attrsOf yVerifyBelowList
  );

  yAddCheckReject = lt.either (lt.addCheck (lt.either lt.int (lt.attrsOf yAddCheckReject)) (
    x: if builtins.isAttrs x then (x.x or 0) > 10 else true
  )) (lt.either hrAttrs (lt.listOf yAddCheckReject));

  yAddCheckFallback = lt.either (lt.addCheck (lt.either lt.int (lt.attrsOf yAddCheckFallback)) (
    x: !(builtins.isAttrs x)
  )) (lt.attrsOf yAddCheckFallback);

  yHeadJudgeFallback = lt.either (lt.either (lt.coercedTo lt.int (_: "not-a-bool") lt.bool) (
    lt.either lt.int (lt.attrsOf yHeadJudgeFallback)
  )) (lt.listOf yHeadJudgeFallback);

  yProps = lt.either (lt.either lt.int (lt.attrsOf yProps)) (lt.listOf yProps);

  # P-self: self-referential reading through config.o with unread throwing definitions.
  yPSelfLazy = lt.either (lt.either lt.int (lt.lazyAttrsOf yPSelfLazy)) (lt.listOf yPSelfLazy);
  pSelfLazyRes = lib.evalModules {
    modules = [
      (
        { config, ... }:
        {
          options.o = lib.mkOption { type = yPSelfLazy; };
          config.o = {
            a = 7;
            b = config.o.a;
            unused = throw "UNREAD_SIBLING";
          };
        }
      )
    ];
  };
  pSelfTomlRes = lib.evalModules {
    modules = [
      (
        { config, ... }:
        {
          options.o = lib.mkOption { type = lt.addCheck lt.toml builtins.isAttrs; };
          config.o = {
            a = 7;
            b = {
              v = config.o.a;
            };
            unused = {
              boom = throw "UNREAD_SIBLING";
            };
          };
        }
      )
    ];
  };

  # Unread sibling option whose definition throws.
  unreadOptRes = lib.evalModules {
    modules = [
      {
        options.o = lib.mkOption { type = lt.addCheck lt.toml builtins.isAttrs; };
        options.unused = lib.mkOption { type = lt.addCheck lt.toml builtins.isAttrs; };
        config.o = {
          x = 7;
        };
        config.unused = throw "UNREAD_OPT";
      }
    ];
  };

  # F1 fixtures: non-type member one union deeper (or under nullOr).
  yF1Ints = lt.oneOf [
    lt.ints
    (lt.attrsOf yF1Ints)
    (lt.listOf yF1Ints)
    lt.str
  ];
  yF1IntsPos = lt.oneOf [
    lt.ints.positive
    (lt.attrsOf yF1IntsPos)
    (lt.listOf yF1IntsPos)
    lt.str
  ];
  yF1IntsSecond = lt.either (lt.either (lt.attrsOf yF1IntsSecond) (lt.either lt.ints (lt.listOf yF1IntsSecond))) lt.str;
  yF1AlgebraEither = lt.oneOf [
    genAlgebra.either
    (lt.attrsOf yF1AlgebraEither)
    (lt.listOf yF1AlgebraEither)
    lt.str
  ];
  yF1NullOrDefect = lt.oneOf [
    (lt.nullOr (lt.either { } (lt.attrsOf yF1NullOrDefect)))
    (lt.attrsOf yF1NullOrDefect)
    (lt.listOf yF1NullOrDefect)
  ];
  yF1CohLeft =
    let
      e = (lt.either (lt.either { } (lt.attrsOf yF1CohLeft)) (lt.listOf yF1CohLeft)) // {
        check = coh builtins.isList;
      };
    in
    lt.either e (lt.attrsOf lt.int);

  # Killing-cell fixtures from the landing gate mutant table.
  yKillDefect1 = lt.either (lt.either { } (lt.attrsOf yKillDefect1)) (lt.listOf yKillDefect1);
  yKillDefect2 = lt.oneOf [
    (lt.attrsOf yKillDefect2)
    { }
    (lt.listOf yKillDefect2)
  ];
  yKillAc1 = lt.either (lt.addCheck (lt.either lt.int (lt.attrsOf yKillAc1)) (x: x != 7)) (
    lt.either ok70 (lt.listOf yKillAc1)
  );
  yKillAc2 = lt.either (lt.addCheck (lt.either (lt.attrsOf yKillAc2) lt.int) (x: x != 7)) (
    lt.either ok70 (lt.listOf yKillAc2)
  );
  yKillHead1Fall = lt.either (lt.either hrInt (lt.either lt.int (lt.attrsOf yKillHead1Fall))) (
    lt.listOf yKillHead1Fall
  );
  yKillHead12Fall = lt.either (lt.either (lt.either hr1Int (lt.attrsOf yKillHead12Fall)) hrInt) (
    lt.either (lt.listOf yKillHead12Fall) lt.int
  );
  yKillHead2Fall = lt.either (lt.either (lt.attrsOf yKillHead2Fall) hrInt) (
    lt.either (lt.listOf yKillHead2Fall) lt.int
  );
  yKillOtyp = lt.oneOf [
    lt.str
    (lt.attrsOf yKillOtyp)
    (lt.listOf yKillOtyp)
  ];
  yKillMtyp = lt.oneOf [
    lt.int
    (lt.attrsOf yKillMtyp)
    (lt.listOf yKillMtyp)
  ];
  yKillVpr = lt.either (
    (lt.either lt.int (lt.attrsOf yKillVpr))
    // {
      check = coh (_: true) // {
        __verifyProjection = _: false;
      };
    }
  ) (lt.listOf yKillVpr);
  yKillAdhGsm = lt.either (
    (lt.either lt.int (lt.attrsOf yKillAdhGsm))
    // {
      check = _: true;
      getSubModules = [ ];
      substSubModules = _: lt.int;
    }
  ) (lt.listOf yKillAdhGsm);
  yKillAVerGen =
    let
      u = (t.either t.int (t.attrsOf t.int)) // {
        verify = _: "UV";
      };
    in
    lt.oneOf [
      u
      gsub
      (lt.listOf gsub)
    ];
  yKillBHead = lt.either (lt.either lt.str (lt.attrsOf yKillBHead)) hrInt;
in
{
  flake.tests.one-pass-union = {
    # RED for a mutant that forces member value before head judgement (`check < head < value`).
    test-head-before-value-fallback = {
      expr = serve (lt.either e5ValTrap lt.int) 7;
      expected = 7;
    };

    # RED for a mutant that runs head judgement before the left union's own check.
    test-check-before-head-fallback = {
      expr = serve (lt.either e5HeadTrap lt.int) 7;
      expected = 7;
    };

    test-check-not-forced-when-members-reject = {
      expr = serve yCheckNotForced [
        1
        2
      ];
      expected = [
        1
        2
      ];
    };

    # Verify on a nested left union member (re-homed path entered).
    test-verify-on-left-union-refuses = {
      expr = serve yVerifyLeftUnion { x = 7; };
      expected = "refused";
    };
    test-verify-on-left-union-accepts = {
      expr = serve yVerifyLeftUnion { x = 5; };
      expected = {
        x = 5;
      };
    };

    # RED for a mutant that skips a member's verify below the re-homed left union.
    test-verify-below-attrs-member-refuses = {
      expr = serve yVerifyBelowAttrs { x = 7; };
      expected = "refused";
    };
    test-verify-below-attrs-member-accepts = {
      expr = serve yVerifyBelowAttrs { x = 5; };
      expected = {
        x = 5;
      };
    };
    test-verify-below-list-member-refuses = {
      expr = serve yVerifyBelowList [ 7 ];
      expected = "refused";
    };
    test-verify-below-list-member-accepts = {
      expr = serve yVerifyBelowList [ 5 ];
      expected = [ 5 ];
    };
    test-verify-on-leaf-member-refuses = {
      expr = serve (lt.either e5LeafVerify nestList) 7;
      expected = "refused";
    };
    test-verify-on-leaf-member-accepts = {
      expr = serve (lt.either e5LeafVerify nestList) 5;
      expected = 5;
    };
    # RED for a mutant that skips a member's verify (below coercedTo or directly on an attrsOf member).
    test-verify-below-coerced-member-refuses = {
      expr = serve (lt.either e5BelowCoerced nestList) 7;
      expected = "refused";
    };
    test-verify-below-coerced-member-accepts = {
      expr = serve (lt.either e5BelowCoerced nestList) 5;
      expected = [ 5 ];
    };
    test-verify-on-attrs-member-refuses = {
      expr = serve (lt.either e5AttrsMemberVerify nestList) { x = 7; };
      expected = "refused";
    };
    test-verify-on-attrs-member-accepts = {
      expr = serve (lt.either e5AttrsMemberVerify nestList) { x = 5; };
      expected = {
        x = 5;
      };
    };

    # Author addCheck on re-homed inner union E5.
    test-author-addcheck-e5-reject = {
      expr = serve yAddCheckReject { x = 7; };
      expected = "refused";
    };
    test-author-addcheck-e5-accept = {
      expr = serve yAddCheckReject { x = 15; };
      expected = {
        x = 15;
      };
    };
    test-author-addcheck-e5-fallback = {
      expr = serve yAddCheckFallback { x = 7; };
      expected = {
        x = 7;
      };
    };

    # Head failure on u1 falls through to u2 inside E5.
    test-headjudge-fail-falls-to-u2 = {
      expr = serve yHeadJudgeFallback 7;
      expected = 7;
    };

    # P-self and unread throwing definitions stay unread.
    test-p-self-lazy-attrs = {
      expr = pSelfLazyRes.config.o.b;
      expected = 7;
    };
    test-p-self-toml-nested = {
      expr = pSelfTomlRes.config.o.b.v;
      expected = 7;
    };
    test-unread-throwing-sibling-option = {
      expr = unreadOptRes.config.o;
      expected = {
        x = 7;
      };
    };

    # Properties on re-homed left union fall back cleanly.
    test-mkforce-rehomed = {
      expr = serve yProps (lib.mkForce { x = 7; });
      expected = {
        x = 7;
      };
    };
    test-mkif-rehomed = {
      expr = serve yProps (lib.mkIf true { x = 7; });
      expected = {
        x = 7;
      };
    };

    # Nested TOML attr and list values serve identically.
    test-toml-nested-attr-and-list = {
      expr = serve (lt.addCheck lt.toml builtins.isAttrs) {
        a = {
          b = [
            { x = 7; }
            "s"
            true
          ];
        };
      };
      expected = {
        a = {
          b = [
            { x = 7; }
            "s"
            true
          ];
        };
      };
    };

    # F1 cells: non-type member one union deeper (or under nullOr) must remain catchable and refuse.
    test-f1-ints-namespace-catchable = {
      expr = serve yF1Ints 7;
      expected = "refused";
    };
    test-f1-ints-positive-control = {
      expr = serve yF1IntsPos 7;
      expected = 7;
    };
    test-f1-ints-second-member-catchable = {
      expr = serve yF1IntsSecond 7;
      expected = "refused";
    };
    test-f1-gen-algebra-either-catchable = {
      expr = serve yF1AlgebraEither 7;
      expected = "refused";
    };
    test-f1-nullor-nested-defect-catchable = {
      expr = serve yF1NullOrDefect { a = 1; };
      expected = "refused";
    };
    test-f1-evalmoduletree-ints-catchable = {
      expr = serveGen (lt.oneOf [
        lt.ints
        gsub
        (lt.listOf gsub)
        lt.str
      ]) 7;
      expected = "refused";
    };
    test-f1-coherent-check-left-union-refuses = {
      expr = serve yF1CohLeft { a = 1; };
      expected = "refused";
    };

    # Killing cells for every condition in the single- and multi-definition reuse arms.
    test-kill-first-member-defect = {
      expr = serve yKillDefect1 7;
      expected = "refused";
    };
    test-kill-second-member-defect = {
      expr = serve yKillDefect2 7;
      expected = "refused";
    };
    test-kill-acheck-first-member = {
      expr = serve yKillAc1 7;
      expected = 70;
    };
    test-kill-acheck-second-member = {
      expr = serve yKillAc2 7;
      expected = 70;
    };
    test-kill-acheck-second-member-control = {
      expr = serve yKillAc2 5;
      expected = 5;
    };
    test-kill-head1-fallback = {
      expr = serve yKillHead1Fall 7;
      expected = 7;
    };
    test-kill-head12-fallback = {
      expr = serve yKillHead12Fall 7;
      expected = 7;
    };
    test-kill-head2-fallback = {
      expr = serve yKillHead2Fall 7;
      expected = 7;
    };
    test-kill-type-one-def = {
      expr = serve yKillOtyp (lib.mkForce (lib.mkIf false { a = "x"; }));
      expected = "refused";
    };
    test-kill-type-multi-def = {
      expr = serveMany yKillMtyp [
        (lib.mkForce (lib.mkIf false { a = 1; }))
        (lib.mkForce (lib.mkIf false { b = 1; }))
      ];
      expected = "refused";
    };
    test-kill-vpr-one-def = {
      expr = serve yKillVpr 7;
      expected = "refused";
    };
    test-kill-vpr-multi-def = {
      expr = serveMany yKillVpr [
        { a = [ ]; }
        { b = [ ]; }
      ];
      expected = "refused";
    };
    test-kill-adhoc-gsm-one-def = {
      expr = serve yKillAdhGsm 7;
      expected = "refused";
    };
    test-kill-adhoc-gsm-multi-def = {
      expr = serveMany yKillAdhGsm [
        { a = [ ]; }
        { b = [ ]; }
      ];
      expected = "refused";
    };
    test-kill-aver-gen-isvalid-b = {
      expr = serve yKillAVerGen 7;
      expected = "refused";
    };
    test-kill-b-headjudge = {
      expr = serve yKillBHead 7;
      expected = "refused";
    };
  };
}
