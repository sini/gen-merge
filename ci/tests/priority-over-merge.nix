# A PRIORITY OVER A CONFIG-LEVEL `mkMerge` IS MAPPED ONTO EACH BRANCH BEFORE THE BRANCHES JOIN; A CONDITION ALONE
# STILL WRAPS THE JOINED KEYS, WHICH DISCHARGES TO THE SAME DEFINITIONS (lib/priority.nix, `pushDownProperties`). nixpkgs' `pushDownProperties` returns the branches as a list and
# `pushDownContent` maps the outer property onto each one, so `config = mkForce (mkMerge [ { x = a; } { x = b; } ])`
# is two definitions of `x` at 50. Joining first and wrapping the join gives `x = mkForce (mkMerge [ a b ])`, one
# definition whose winning payload is the merge marker: `anything` served the marker, a list refused it, a
# submodule list came back in the other order, and a priority-73 pair counted one winner where nixpkgs counts two.
#
# The successful shapes are in the shared parity corpus (`_fixtures/corpus.nix`, `priority-over-merge-*`), where
# the oracle and the differential both run them. This file holds what the corpus cannot: the construction itself,
# refusals, provenance, and the replayed basis rows, each read under four arms and compared with an expected
# value written out, so an abort on both sides is never read as parity:
#
#   gen            gen-merge's engine and its own constructors and types
#   genStockCtors  gen-merge's engine over nixpkgs' constructors and types (foreign values)
#   stockSurface   the stock-surface instance (`modules-sh-lib.nix`): nixpkgs' lib, `evalModules` served by gen
#   stock          nixpkgs' `lib.evalModules`
#
# `REFUSED` is `tryEval` failing. Which refusal it is lives on the error plane
# (`../tests-error/priority-over-merge.nix`), where nix-unit can read the message.
{
  lib,
  genMerge,
  modulesShLib,
  prelude,
  ...
}:
let
  gm = genMerge;
  np = lib;
  priority = import ../../lib/priority.nix { inherit prelude; };
  try =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  arms = {
    gen = {
      l = gm;
      ev = gm.evalModuleTree { };
    };
    genStockCtors = {
      l = np;
      ev = gm.evalModuleTree { };
    };
    stockSurface = {
      l = modulesShLib;
      ev = modules: modulesShLib.evalModules { inherit modules; };
    };
    stock = {
      l = np;
      ev = modules: np.evalModules { inherit modules; };
    };
  };
  # Every arm reads one row; `expected` names one value for all four unless a row states it per arm.
  cell = row: expected: {
    expr = builtins.mapAttrs (_: a: row a.l a.ev) arms;
    expected = if expected ? perArm then expected.perArm else builtins.mapAttrs (_: _: expected) arms;
  };
  marker = {
    _type = "merge";
    contents = [
      { p = 1; }
      { q = 2; }
    ];
  };
  pq = {
    p = 1;
    q = 2;
  };

  inherit (import ./_fixtures/priority-over-merge.nix { inherit try np; })
    gateRows
    archivedRow
    archived
    ;
  ab = [
    "a"
    "b"
  ];
  gateExpected = {
    c01-force-anything = pq;
    c02-default-anything = pq;
    c03-override-73-anything = pq;
    c04-if-true-anything = pq;
    # nixpkgs serves the marker for an authored leaf merge under a priority too: no leaf payload is expanded
    c05-explicit-leaf-anything = marker;
    c06-list-force = ab;
    c07-list-73-over-bare = ab;
    c08-list-73-over-lazy-loser = ab;
    c09-default-under-bare = [ "win" ];
    c10-nested-force = [
      "a"
      "b"
      "c"
    ];
    c11-group-via-root = ab;
    c12-group-at-g = ab;
    c13-tie-70 = [
      "a"
      "b"
      "c"
    ];
    c14-force-beats-73 = [ "c" ];
    c15-forced-pair-over-bare = ab;
    c16-if-around-force = ab;
    c17-force-around-if = "REFUSED";
    c18-if-false-poisoned = [ ];
    c19-order-inside-force = [
      "b"
      "a"
    ];
    c20-attrs-of-list = {
      k = ab;
    };
    c21-submodule-list = [
      "b"
      "a"
    ];
    c22-module-args-force = [
      "l"
      "r"
    ];
    c23-module-args-if = [
      "l"
      "r"
    ];
    c24-distinct-keys = {
      x = [ "a" ];
      y = [ "b" ];
    };
    c25-pre-distributed = ab;
    c26-default-around-force = "REFUSED";
    d2-module-arg-overlap-force = "REFUSED";
    d3-module-arg-force-over-bare = [ "f" ];
    d4-module-arg-forced-pair-over-bare = [ "f" ];
    e1-forced-branch-in-a-forced-merge-anything = {
      _type = "override";
      priority = 50;
      content = {
        p = 1;
      };
      q = 2;
    };
    e2-conditioned-branch-in-a-forced-merge-anything = {
      _type = "if";
      condition = true;
      content = {
        p = 1;
      };
      q = 2;
    };
    e3-named-merge-under-default-anything = pq;
    e4-forced-merge-in-an-imported-module-anything = pq;
    basis-force-around-one-conditional-branch = "REFUSED";
    basis-force-around-if-false = "REFUSED";
    basis-losing-default-with-throwing-branch = [ "win" ];
    basis-forced-group-pair-over-bare-third = ab;
  };

  # ── provenance: an override 73 pair over a losing `mkDefault` whose payload throws ──
  provenanceOf =
    l: ev:
    let
      r = ev [
        { options.x = l.mkOption { type = l.types.anything; }; }
        {
          _file = "pair";
          config = l.mkOverride 73 (
            l.mkMerge [
              { x.p = 1; }
              { x.q = 2; }
            ]
          );
        }
        {
          _file = "loser";
          x = l.mkDefault (throw "LOSER");
        }
      ];
      o = r.options.x;
    in
    try {
      inherit (r.config) x;
      priority = o.highestPrio;
      files = map (d: d.file) o.definitionsWithLocations;
      values = map (d: d.value) o.definitionsWithLocations;
    };
  pushed = priority.pushDownProperties;
in
{
  flake.tests.priority-over-merge =
    lib.mapAttrs' (n: e: {
      name = "test-${n}";
      value = cell (l: ev: (gateRows l ev).${n}) e;
    }) gateExpected
    // lib.mapAttrs' (n: e: {
      name = "test-archived-${n}";
      value = cell (archivedRow e.row) e.expected;
    }) archived
    // {
      test-provenance-two-winners-at-73-in-branch-order = cell provenanceOf {
        x = pq;
        priority = 73;
        files = [
          "pair"
          "pair"
        ];
        values = [
          { p = 1; }
          { q = 2; }
        ];
      };
      # gen's own winners record agrees with the stock-shaped read above
      test-provenance-gen-winners = {
        expr =
          let
            r = gm.evalModuleTree { } [
              { options.x = gm.mkOption { type = gm.types.anything; }; }
              {
                _file = "pair";
                config = gm.mkOverride 73 (
                  gm.mkMerge [
                    { x.p = 1; }
                    { x.q = 2; }
                  ]
                );
              }
              {
                _file = "loser";
                x = gm.mkDefault (throw "LOSER");
              }
            ];
          in
          {
            n = builtins.length r.provenance.x.winners;
            inherit (r.provenance.x) priority;
          };
        expected = {
          n = 2;
          priority = 73;
        };
      };

      # ── the construction, read off `pushDownProperties` itself ──
      test-construction-a-wrapper-maps-onto-each-branch-before-the-join = {
        expr = pushed (
          priority.mkForce (
            priority.mkMerge [
              {
                x = 1;
                y = 0;
              }
              { x = 2; }
            ]
          )
        );
        expected = {
          x = priority.mkMerge [
            (priority.mkForce 1)
            (priority.mkForce 2)
          ];
          y = priority.mkForce 0;
        };
      };
      # outermost property outermost, each condition thunk and priority carried as authored
      test-construction-wrappers-compose-outermost-first = {
        expr = pushed (
          priority.mkIf true (
            priority.mkOverride 73 (
              priority.mkMerge [
                { x = 1; }
                (priority.mkIf false { x = 2; })
              ]
            )
          )
        );
        # a condition above the override wraps the joined key; the override below it is distributed
        expected = {
          x = priority.mkIf true (
            priority.mkMerge [
              (priority.mkOverride 73 1)
              (priority.mkOverride 73 (priority.mkIf false 2))
            ]
          );
        };
      };
      # the override outermost: the condition below it composes inside, per branch
      test-construction-an-override-carries-the-conditions-below-it = {
        expr = pushed (
          priority.mkOverride 73 (
            priority.mkIf true (
              priority.mkMerge [
                { x = 1; }
                { x = 2; }
              ]
            )
          )
        );
        expected = {
          x = priority.mkMerge [
            (priority.mkOverride 73 (priority.mkIf true 1))
            (priority.mkOverride 73 (priority.mkIf true 2))
          ];
        };
      };
      # an authored leaf merge under the wrapper is a payload, never distributed into
      test-construction-a-leaf-payload-is-not-expanded = {
        expr = pushed (
          priority.mkForce {
            x = priority.mkMerge [
              1
              2
            ];
          }
        );
        expected = {
          x = priority.mkForce (
            priority.mkMerge [
              1
              2
            ]
          );
        };
      };
      # no wrapper met: the branch record is returned as it stands, its attribute positions its own
      test-construction-an-unwrapped-record-is-returned-as-it-stands =
        let
          first = {
            a = 1;
          };
        in
        {
          expr = builtins.unsafeGetAttrPos "a" (
            pushed (
              priority.mkMerge [
                first
                { b = 2; }
              ]
            )
          );
          expected = builtins.unsafeGetAttrPos "a" first;
        };
      # a wrapped content that is not an attrset is the result as it stands, its wrappers dropped
      test-construction-a-wrapped-non-attrset-stands = {
        expr = {
          alone = pushed (priority.mkForce (priority.mkMerge [ 5 ]));
          first = pushed (
            priority.mkForce (
              priority.mkMerge [
                5
                { a = 1; }
              ]
            )
          );
          conditioned = pushed (priority.mkIf true (priority.mkForce 5));
        };
        expected = {
          alone = 5;
          first = 5;
          conditioned = 5;
        };
      };
      # the wrapper is mapped, never applied to a value it reads: a branch's `type` key and payloads stay unforced
      test-construction-no-payload-is-forced = {
        expr = builtins.attrNames (
          pushed (
            priority.mkForce (
              priority.mkMerge [
                {
                  type = throw "TYPE-FORCED";
                  a = throw "A-FORCED";
                }
                { b = 2; }
                { c = 3; }
              ]
            )
          )
        );
        expected = [
          "a"
          "b"
          "c"
          "type"
        ];
      };
      test-construction-the-condition-is-not-forced = {
        expr = builtins.attrNames (
          pushed (
            priority.mkIf (throw "COND-FORCED") (
              priority.mkMerge [
                { a = 1; }
                { a = 2; }
              ]
            )
          )
        );
        expected = [ "a" ];
      };
    };
}
