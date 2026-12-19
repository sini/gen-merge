# THE VERIFY DEBT OF A STOCK SUBMODULE GEN EVALUATED, DISCHARGED ONCE: the values it serves.
# `../tests-error/verify-debt-discharge.nix` holds the refusals and says why. Each cell is one request on the replacement
# bar's bridge (`modules-sh-lib.nix`), a stock submodule `s` hosting `y`, its value against nixpkgs' own `evalModules`
# on the same modules. A copy's `verify` that admits the value serves it; a poisoned copy, whose `emptyValue`,
# `deprecationMessage` and `descriptionClass` throw, is served at the root, below one and two hosts and below `listOf`,
# so its fold forces none of them (nixpkgs' own fold reads `emptyValue` of a bare one, so the poisoned cells assert
# gen's value alone). Not served: an admitted value of an overridden `listOf` element below a host, which the guard's
# refold served; it is refused as at the root (the error file). Which defect each cell answers to, each seed applied alone:
#   verify-inverted        gen's fold rejects what a copy's `verify` admits: every copy cell, the poisoned ones too
#   forced-unread          the discharge forces a copied record's `emptyValue`: the poisoned copy one and two hosts deep
#   fold-forces-unread     gen's leaf fold forces a verified record's `emptyValue`: every poisoned cell, the root's too
#   discharge-drops-value  the discharge serves something other than the value folded: every cell below a host
#   addCheck-as-override   the four `addCheck` controls restated as `// { check }`: each is refused, so the override, not
#                          the check it states, is what refuses the overridden element
{
  modulesShLib,
  nixpkgsLib,
  ...
}:
let
  N = nixpkgsLib;
  value =
    L: modules:
    let
      c = removeAttrs (L.evalModules { inherit modules; }).config [ "_module" ];
    in
    builtins.deepSeq c c;
  hosted = L: T: V: [
    { options.s = L.mkOption { type = L.types.submodule { options.y = L.mkOption { type = T; }; }; }; }
    { config.s.y = V; }
  ];
  copyOf =
    L:
    L.types.attrsOf L.types.int
    // {
      verify = v: if v ? a && v.a == 7 then "rejected by the copy" else null;
    };
  poisonedOf =
    L:
    copyOf L
    // {
      emptyValue = throw "poisoned field forced";
      deprecationMessage = throw "poisoned field forced";
      descriptionClass = throw "poisoned field forced";
    };
  npSub = L: L.types.submodule { options.a = L.mkOption { type = L.types.int; }; };
  # the same request on both engines, the bridge's value against nixpkgs'
  both = mk: {
    expr = value modulesShLib (mk modulesShLib);
    expected = value N (mk N);
  };
  # caught, so a forced poison fails this cell and not the whole plane
  served = expected: modules: {
    expr = builtins.tryEval (value modulesShLib modules);
    expected = {
      success = true;
      value = expected;
    };
  };
  L = modulesShLib;
in
{
  flake.tests.verify-debt-discharge = {
    test-a-copy-in-a-gen-evaluated-host-serves-what-it-admits = both (
      L: hosted L (copyOf L) { a = 1; }
    );
    test-a-copy-under-listOf-in-a-gen-evaluated-host-serves-what-it-admits = both (
      L: hosted L (L.types.listOf (copyOf L)) [ { a = 1; } ]
    );
    test-a-copy-two-gen-evaluated-hosts-deep-serves-what-it-admits = both (L: [
      {
        options.t = L.mkOption {
          type = L.types.submodule {
            options.s = L.mkOption {
              type = L.types.submodule { options.y = L.mkOption { type = copyOf L; }; };
            };
          };
        };
      }
      { config.t.s.y.a = 1; }
    ]);
    test-an-either-of-a-submodule-in-a-gen-evaluated-host-serves-its-value = both (
      L: hosted L (L.types.either (npSub L) L.types.str) { a = 1; }
    );
    # The overridden element's controls, each against nixpkgs' own engine: a copy with no override, and the override
    # restated as `addCheck` (over the bare type and over the copy), are served below a host and at the root; the
    # override itself is refused on both engines (`../tests-error/verify-debt-discharge.nix`).
    test-a-copy-under-a-root-listOf-serves-what-it-admits = both (L: [
      { options.y = L.mkOption { type = L.types.listOf (copyOf L); }; }
      { config.y = [ { a = 1; } ]; }
    ]);
    test-an-addCheck-under-listOf-in-a-gen-evaluated-host-serves-what-it-admits = both (
      L:
      hosted L (L.types.listOf (L.types.addCheck (L.types.attrsOf L.types.int) (_: true))) [ { a = 1; } ]
    );
    test-an-addCheck-under-a-root-listOf-serves-what-it-admits = both (L: [
      {
        options.y = L.mkOption {
          type = L.types.listOf (L.types.addCheck (L.types.attrsOf L.types.int) (_: true));
        };
      }
      { config.y = [ { a = 1; } ]; }
    ]);
    test-an-addCheck-over-a-copy-under-listOf-in-a-gen-evaluated-host-serves-what-it-admits = both (
      L: hosted L (L.types.listOf (L.types.addCheck (copyOf L) (_: true))) [ { a = 1; } ]
    );
    test-an-addCheck-over-a-copy-under-a-root-listOf-serves-what-it-admits = both (L: [
      { options.y = L.mkOption { type = L.types.listOf (L.types.addCheck (copyOf L) (_: true)); }; }
      { config.y = [ { a = 1; } ]; }
    ]);
    test-a-poisoned-copy-at-the-root-is-served-unforced = served { y.a = 1; } [
      { options.y = L.mkOption { type = poisonedOf L; }; }
      { config.y.a = 1; }
    ];
    test-a-poisoned-copy-in-a-gen-evaluated-host-is-served-unforced = served { s.y.a = 1; } (
      hosted L (poisonedOf L) { a = 1; }
    );
    test-a-poisoned-copy-two-gen-evaluated-hosts-deep-is-served-unforced = served { t.s.y.a = 1; } [
      {
        options.t = L.mkOption {
          type = L.types.submodule {
            options.s = L.mkOption {
              type = L.types.submodule { options.y = L.mkOption { type = poisonedOf L; }; };
            };
          };
        };
      }
      { config.t.s.y.a = 1; }
    ];
    test-a-poisoned-copy-under-listOf-in-a-gen-evaluated-host-is-served-unforced = served {
      s.y = [ { a = 1; } ];
    } (hosted L (L.types.listOf (poisonedOf L)) [ { a = 1; } ]);
  };
}
