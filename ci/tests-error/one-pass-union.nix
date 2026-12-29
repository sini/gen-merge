# Error-plane oracle cells for producer-authorized single-pass choice on a re-homed left union.
# Depth-3 cells catch field-presence recursion (`arm-lean`); depth-2 cells are negative-authority
# guards catching `left true` removal; F1 cells check named refusals for nested non-type members.
{
  genMerge,
  nixpkgsLib,
  modulesShLib,
  genAlgebra,
  interface,
  ...
}:
let
  g = genMerge.types;
  np = nixpkgsLib;
  lib = modulesShLib;
  t = lib.types;

  tree =
    (t.oneOf [
      t.int
      t.str
      t.bool
      t.float
      t.path
      (t.attrsOf tree)
      (t.listOf tree)
    ])
    // {
      description = "TOML";
    };

  child = interface.homedAt "evalModuleTree" [ "p" ] (
    t.oneOf [
      t.int
      t.str
      t.bool
      t.float
      t.path
      (t.attrsOf tree)
    ]
  );

  copied = x: changes: t.either (x // { mergeDefs = x.mergeDefs // changes; }) (t.attrsOf tree);
  headEdit = {
    headJudge = _: _: throw "EDIT-HEAD";
  };
  threadEdit = {
    threaded =
      _: _: _:
      throw "EDIT-THREAD";
  };

  serve =
    type: v:
    let
      result =
        (lib.evalModules {
          modules = [
            { options.p = lib.mkOption { inherit type; }; }
            { config.p = v; }
          ];
        }).config.p;
    in
    builtins.deepSeq result result;

  serveGen =
    type: v:
    let
      result =
        (genMerge.evalModuleTree { } [
          { options.p = np.mkOption { inherit type; }; }
          { config.p = v; }
        ]).config.p;
    in
    builtins.deepSeq result result;

  owe =
    ty: bad: ty // { verify = x: if x == bad then "member-veto" else (ty.verify or (_: null)) x; };

  coh = f: {
    __functor = _: f;
    isV2MergeCoherent = true;
  };

  hrInt = t.mkOptionType {
    name = "hrInt";
    check = coh builtins.isInt;
    merge = {
      __functor =
        _: _: _:
        throw "V1_hrInt";
      v2 = _: {
        headError = {
          message = "HR";
        };
        value = 0;
        valueMeta = { };
      };
    };
  };

  gsub = g.submodule {
    options.x = np.mkOption {
      type = np.types.int;
      default = 0;
    };
  };

  yAdhGsm = t.either (
    (t.either t.int (t.attrsOf yAdhGsm))
    // {
      check = _: true;
      getSubModules = [ ];
      substSubModules = _: t.int;
    }
  ) (t.listOf yAdhGsm);

  yVerifyLeft =
    let
      uVerify = (t.either t.int (t.attrsOf yVerifyLeft)) // {
        verify = x: if builtins.isAttrs x && (x.x or 0) == 7 then "left-union-veto" else null;
      };
    in
    t.oneOf [
      uVerify
      t.str
      (t.listOf yVerifyLeft)
    ];

  yVerifyAttrs = t.either (t.either t.str (t.attrsOf (owe t.int 7))) (t.listOf yVerifyAttrs);
  yVerifyList = t.either (t.either t.str (t.listOf (owe t.int 7))) (t.attrsOf yVerifyList);
  yBothRefuse = t.either (t.either t.str (t.attrsOf yBothRefuse)) hrInt;

  # F1 fixtures: non-type member one union deeper (or under nullOr).
  yF1Ints = t.oneOf [
    t.ints
    (t.attrsOf yF1Ints)
    (t.listOf yF1Ints)
    t.str
  ];
  yF1IntsSecond = t.either (t.either (t.attrsOf yF1IntsSecond) (t.either t.ints (t.listOf yF1IntsSecond))) t.str;
  yKillAVerGen =
    let
      u = (g.either g.int (g.attrsOf g.int)) // {
        verify = _: "UV";
      };
    in
    t.oneOf [
      u
      gsub
      (t.listOf gsub)
    ];
  yF1AlgebraEither = t.oneOf [
    genAlgebra.either
    (t.attrsOf yF1AlgebraEither)
    (t.listOf yF1AlgebraEither)
    t.str
  ];
  yF1NullOrDefect = t.oneOf [
    (t.nullOr (t.either { } (t.attrsOf yF1NullOrDefect)))
    (t.attrsOf yF1NullOrDefect)
    (t.listOf yF1NullOrDefect)
  ];
  yF1CohLeft =
    let
      e = (t.either (t.either { } (t.attrsOf yF1CohLeft)) (t.listOf yF1CohLeft)) // {
        check = coh builtins.isList;
      };
    in
    t.either e (t.attrsOf t.int);
  yKillDefect1 = t.either (t.either { } (t.attrsOf yKillDefect1)) (t.listOf yKillDefect1);
  yKillDefect2 = t.oneOf [
    (t.attrsOf yKillDefect2)
    { }
    (t.listOf yKillDefect2)
  ];

  fail = msg: expr: {
    inherit expr;
    expectedError = {
      type = "ThrownError";
      inherit msg;
    };
  };
in
{
  flake.testsError.one-pass-union = {
    # RED for field-presence recursion (`arm-lean`): depth-3 patched child must still throw.
    test-depth3-edited-head-attr = fail "^EDIT-HEAD$" (
      serve (t.either (copied child headEdit) (t.listOf tree)) { x = 7; }
    );
    test-depth3-edited-head-int = fail "^EDIT-HEAD$" (
      serve (t.either (copied child headEdit) (t.listOf tree)) 7
    );
    test-depth3-edited-threaded-attr = fail "^EDIT-THREAD$" (
      serve (t.either (copied child threadEdit) (t.listOf tree)) { x = 7; }
    );

    # Negative-authority guards (RED for dropping `left true`): depth-2 patched child must bypass the one-definition choice.
    test-depth2-edited-head-attr = fail "^EDIT-HEAD$" (serve (copied child headEdit) { x = 7; });
    test-depth2-edited-threaded-attr = fail "^EDIT-THREAD$" (
      serve (copied child threadEdit) { x = 7; }
    );
    test-depth2-edited-head-int = fail "^EDIT-HEAD$" (serve (copied child headEdit) 7);
    test-depth2-edited-threaded-int = fail "^EDIT-THREAD$" (serve (copied child threadEdit) 7);

    # Incoherent ad-hoc check override on re-homed E5 still routes to coherence refusal (enters OP1).
    test-adhoc-incoherent-e5-refuse = fail "gen-merge:.*option `p'" (serve yAdhGsm 7);

    # RED for skipping verify on/below re-homed left union: location and veto reason preserved.
    test-verify-on-left-union-error = fail "left-union-veto" (serve yVerifyLeft { x = 7; });
    test-verify-below-attrs-member-error = fail "option `p[.]x'.*member-veto" (
      serve yVerifyAttrs { x = 7; }
    );
    test-verify-below-list-member-error =
      fail "option `p[.]\"\\[definition 1-entry 1\\]\"'.*member-veto"
        (serve yVerifyList [ 7 ]);

    test-no-member-accepts-both-definitions =
      let
        y = t.either (t.either t.int (t.attrsOf y)) (t.listOf y);
      in
      fail
        "gen-merge: option `p' has definitions no single `either' member accepts.*list[.]nix.*scalar[.]nix"
        (lib.evalModules {
          modules = [
            { options.p = lib.mkOption { type = y; }; }
            {
              _file = "scalar.nix";
              config.p = 7;
            }
            {
              _file = "list.nix";
              config.p = [ 7 ];
            }
          ];
        }).config.p;

    # Refusal text and location when both branches reject the single definition.
    test-both-refuse-error-text = fail "gen-merge: option `p' has definitions no single `either' member accepts" (
      serve yBothRefuse 7
    );
    test-kill-aver-gen-isvalid-b-error = fail "gen-merge: option `p' has definitions no single `either' member accepts.*UV" (
      serve yKillAVerGen 7
    );

    # F1 named refusals: non-type member one union deeper (or under nullOr) refused by name at option `p`.
    test-f1-ints-namespace-named-refusal = fail "gen-merge: option `p' is folded through an element type that answers neither this library's type vocabulary nor any field of the foreign protocol" (
      serve yF1Ints 7
    );
    test-f1-ints-second-member-named-refusal = fail "gen-merge: option `p' is folded through an element type that answers neither this library's type vocabulary nor any field of the foreign protocol" (
      serve yF1IntsSecond 7
    );
    test-f1-gen-algebra-either-named-refusal = fail "gen-merge: option `p' is folded through an element type that answers neither this library's type vocabulary nor any field of the foreign protocol" (
      serve yF1AlgebraEither 7
    );
    test-f1-nullor-nested-defect-named-refusal =
      fail
        "gen-merge: option `p' is folded through an element type that answers neither this library's type vocabulary nor any field of the foreign protocol"
        (serve yF1NullOrDefect { a = 1; });
    test-f1-evalmoduletree-ints-named-refusal =
      fail
        "gen-merge: option `p' is folded through an element type that answers neither this library's type vocabulary nor any field of the foreign protocol"
        (
          serveGen (t.oneOf [
            t.ints
            gsub
            (t.listOf gsub)
            t.str
          ]) 7
        );
    test-f1-coherent-check-left-union-named-refusal =
      fail
        "gen-merge: option `p' is folded through an element type that answers neither this library's type vocabulary nor any field of the foreign protocol"
        (serve yF1CohLeft { a = 1; });
    test-kill-first-member-defect-named-refusal = fail "gen-merge: option `p' is folded through an element type that answers neither this library's type vocabulary nor any field of the foreign protocol" (
      serve yKillDefect1 7
    );
    test-kill-second-member-defect-named-refusal = fail "gen-merge: option `p' is folded through an element type that answers neither this library's type vocabulary nor any field of the foreign protocol" (
      serve yKillDefect2 7
    );
  };
}
