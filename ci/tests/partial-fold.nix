# A PARTIAL fold keeps its priority: `mergeDefsPartial` over some of a position's definitions
# is a definition again, its winners merged under the priority that selected them, so folding it with the
# remaining definitions is the fold over all of them. `filterOverrides` is a fold of the (priority, values)
# monoid; a partial result that dropped its priority would leave the monoid, and a `mkForce` among the first
# definitions would lose to a plain one among the rest.
#
# ★ THE REFERENCE IS nixpkgs OVER ALL THE DEFINITIONS AT ONCE, and each cell runs it. The gen arm folds the
# first group partially, then folds that result with the second group.
#
# A partial fold is partial at the positions of the type it folds by, and only there: `anything` below it
# resolves its own nested priorities, so a nested priority is carried only through a `partialAttrsOf` key.
#
# RED: `mergeDefsPartial` returning its value without the wrapper gives the plain second group's value where
# the first group's `mkForce` should win (`force`, `nested`), and both groups' content where `mkDefault`
# should lose (`default`). With no winners, an empty value at the default priority in place of the identity
# beats the second group's `mkDefault` (`empty`).
# `partialAttrsOf` built as an overlay on `lazyAttrsOf` gives `declared` for the single declaration alone and the
# bare value for every rebuilt container, and serves the mixed pair.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  np = nixpkgsLib;
  inherit (genMerge.types) anything;
  # the two groups, written with constructor set `L`
  fx = L: {
    force = {
      p = [
        (L.mkForce { a = "P"; })
        { b = "Q"; }
      ];
      f = [ { c = "F"; } ];
    };
    default = {
      p = [ (L.mkDefault { a = "P"; }) ];
      f = [ { c = "F"; } ];
    };
    tie = {
      p = [ (L.mkForce { a = "P"; }) ];
      f = [ (L.mkForce { c = "F"; }) ];
    };
    plain = {
      p = [ { a = "P"; } ];
      f = [ { c = "F"; } ];
    };
    # no winners: the partial result is the monoid's identity, so a later `mkDefault` still wins
    empty = {
      p = [ (L.mkIf false { a = "P"; }) ];
      f = [ (L.mkDefault { c = "F"; }) ];
    };
    # the priority one key down: partial at that key too (`partialAttrsOf`), then folded by the full type
    nested = {
      p = [ { s = L.mkForce { x = "P"; }; } ];
      f = [ { s.y = "F"; } ];
    };
  };
  defsOf = map (value: {
    file = "f";
    inherit value;
  });
  # the partial type and the full type each case folds by
  types =
    n:
    if n == "nested" then
      {
        partial = genMerge.partialAttrsOf anything;
        full = genMerge.types.lazyAttrsOf anything;
      }
    else
      {
        partial = anything;
        full = anything;
      };
  gen =
    n:
    let
      c = (fx genMerge).${n};
      t = types n;
    in
    genMerge.mergeDefs [ "o" ] t.full (
      defsOf ([ (genMerge.mergeDefsPartial [ "o" ] t.partial (defsOf c.p)) ] ++ c.f)
    );
  nixpkgs =
    n:
    let
      c = (fx np).${n};
    in
    (np.evalModules {
      modules = [
        { options.o = np.mkOption { type = np.types.anything; }; }
      ]
      ++ map (v: { o = v; }) (c.p ++ c.f);
    }).config.o;
  ref = {
    force.a = "P";
    default.c = "F";
    tie = {
      a = "P";
      c = "F";
    };
    plain = {
      a = "P";
      c = "F";
    };
    empty.c = "F";
    nested.s.x = "P";
  };
  # Force the selected key, since a declaration can merge successfully and lose its priority on read.
  partial = genMerge.partialAttrsOf genMerge.types.int;
  lazy = np.types.lazyAttrsOf np.types.int;
  pairTests =
    lib: eval:
    let
      read =
        types: value:
        (eval (map (type: { options.o = lib.mkOption { inherit type; }; }) types ++ [ { o = value; } ]))
        .config.o;
      key = types: (read types { k = lib.mkForce 5; }).k;
      nested = types: (read (map np.types.attrsOf types) { x.k = lib.mkForce 5; }).x.k;
      freeform =
        types:
        (eval (
          map (type: { freeformType = type; }) types
          ++ [
            { k = lib.mkForce 5; }
            { k = 3; }
          ]
        )).config.k;
      argument =
        type:
        (eval [
          {
            options._module.args = lib.mkOption { inherit type; };
            options.x = lib.mkOption { default = 0; };
          }
          { config._module.args.foo = 1; }
          ({ foo, ... }: { x = foo; })
        ]).config.x;
      succeeds = v: (builtins.tryEval (builtins.deepSeq v true)).success;
      mixed =
        f:
        map (types: succeeds (f types)) [
          [
            partial
            lazy
          ]
          [
            lazy
            partial
          ]
        ];
      same = f: [
        (f [
          partial
          partial
        ])
        (f [
          lazy
          lazy
        ])
      ];
      retained = [
        (lib.mkForce 5)
        5
      ];
    in
    {
      mixed = {
        expr = mixed key;
        expected = [
          false
          false
        ];
      };
      nested = {
        expr = mixed nested;
        expected = [
          false
          false
        ];
      };
      freeform = {
        expr = mixed freeform;
        expected = [
          false
          false
        ];
      };
      args = {
        expr = [
          (succeeds (argument (genMerge.partialAttrsOf genMerge.types.raw)))
          (argument (np.types.lazyAttrsOf np.types.raw))
        ];
        expected = [
          false
          1
        ];
      };
      reconstruction = {
        expr = map same [
          key
          nested
          freeform
        ];
        expected = [
          retained
          retained
          retained
        ];
      };
      ordinary = {
        expr =
          let
            g = genMerge.lazyAttrsOf genMerge.types.int;
            a = np.types.attrsOf np.types.int;
          in
          [
            (key [
              g
              lazy
            ])
            (key [
              lazy
              g
            ])
            (succeeds (key [
              a
              lazy
            ]))
            (succeeds (key [
              lazy
              a
            ]))
          ];
        expected = [
          5
          5
          false
          false
        ];
      };
    };
in
{
  flake.tests.partial-fold =
    np.mapAttrs' (name: np.nameValuePair "test-native-partial-${name}") (
      pairTests genMerge (genMerge.evalModuleTree { })
    )
    // np.mapAttrs' (name: np.nameValuePair "test-nixpkgs-partial-${name}") (
      pairTests np (modules: np.evalModules { inherit modules; })
    )
    // builtins.listToAttrs (
      map (n: {
        name = "test-${n}";
        value = {
          expr = {
            gen = gen n;
            nixpkgs = nixpkgs n;
          };
          expected = {
            gen = ref.${n};
            nixpkgs = ref.${n};
          };
        };
      }) (builtins.attrNames ref)
    )
    // {
      test-partial-and-stock-lazy-have-no-common-reconstruction = {
        expr = [
          (genMerge.mergeTypes partial lazy)
          (genMerge.mergeTypes lazy partial)
          (partial.typeMerge lazy.functor)
          (lazy.typeMerge partial.functor)
        ];
        expected = [
          null
          null
          null
          null
        ];
      };
      test-partial-exports-its-own-constructor = {
        expr = partial.functor.name;
        expected = "partialAttrsOf";
      };
      # the partial result's shape: a definition at the winning priority, the plain value at the default,
      # and with no winners a definition that discharges to nothing
      test-the-partial-result-is-a-definition = {
        expr = {
          force = genMerge.mergeDefsPartial [ "o" ] anything (defsOf (fx genMerge).force.p);
          plain = genMerge.mergeDefsPartial [ "o" ] anything (defsOf (fx genMerge).plain.p);
          empty = genMerge.mergeDefsPartial [ "o" ] anything (defsOf (fx genMerge).empty.p);
        };
        expected = {
          force = {
            _type = "override";
            priority = 50;
            content.a = "P";
          };
          plain.a = "P";
          empty = {
            _type = "if";
            condition = false;
            content = { };
          };
        };
      };
      # `partialAttrsOf` through an evaluation, whose nested trees fold on the threaded path: each key is
      # its partial result
      test-partial-attrs-of-a-nested-tree = {
        expr =
          (genMerge.evalModuleTree { } [
            {
              options.o = genMerge.mkOption {
                type = genMerge.partialAttrsOf (
                  genMerge.types.submodule { freeformType = genMerge.types.lazyAttrsOf anything; }
                );
              };
            }
            { o.k = genMerge.mkForce { x = "P"; }; }
            { o.k.y = "Q"; }
            { o.j.z = "Z"; }
          ]).config.o;
        expected = {
          k = {
            _type = "override";
            priority = 50;
            content.x = "P";
          };
          j.z = "Z";
        };
      };
      # A partial container is one however it is reached: declared again, joined, re-carried, or rebuilt from
      # its own functor
      test-partial-attrs-of-every-rebuild-is-partial = {
        expr =
          let
            t = genMerge.partialAttrsOf genMerge.types.int;
            read =
              types:
              (genMerge.evalModuleTree { } (
                map (type: { options.o = genMerge.mkOption { inherit type; }; }) types
                ++ [ { o.k = genMerge.mkForce 5; } ]
              )).config.o.k;
          in
          builtins.mapAttrs (_: read) {
            once = [ t ];
            twice = [
              t
              t
            ];
            thrice = [
              t
              t
              t
            ];
            joined = [ (genMerge.mergeTypes t t) ];
            recarried = [ (t.recarry t.carries) ];
            functor = [ (t.functor.type t.functor.payload) ];
          };
        expected =
          let
            partial = {
              _type = "override";
              priority = 50;
              content = 5;
            };
          in
          {
            once = partial;
            twice = partial;
            thrice = partial;
            joined = partial;
            recarried = partial;
            functor = partial;
          };
      };
      # and rebuilt over its element's module set, as a foreign engine's fix-up rebuilds a declared type
      test-partial-attrs-of-substituted-modules-is-partial = {
        expr =
          let
            t = genMerge.partialAttrsOf (
              genMerge.types.submodule { options.a = genMerge.mkOption { type = genMerge.types.int; }; }
            );
          in
          (genMerge.evalModuleTree { } [
            { options.o = genMerge.mkOption { type = t.substSubModules t.getSubModules; }; }
            { o.k = genMerge.mkForce { a = 5; }; }
          ]).config.o.k;
        expected = {
          _type = "override";
          priority = 50;
          content.a = 5;
        };
      };
      # A single declaration read through the foreign protocol stays partial: inside a nixpkgs container, through the
      # `mkOptionType` door, and mounted in nixpkgs' `evalModules`, once and twice
      test-partial-attrs-of-through-the-foreign-protocol-is-partial = {
        expr =
          let
            t = genMerge.partialAttrsOf genMerge.types.int;
            d.k = genMerge.mkForce 5;
            gen =
              type: v:
              (genMerge.evalModuleTree { } [
                { options.o = genMerge.mkOption { inherit type; }; }
                { o = v; }
              ]).config.o;
            nixpkgs =
              types:
              (np.evalModules {
                modules = map (type: { options.o = np.mkOption { inherit type; }; }) types ++ [ { o = d; } ];
              }).config.o.k;
          in
          {
            attrsOf = (gen (np.types.attrsOf t) { x = d; }).x.k;
            nullOr = (gen (np.types.nullOr t) d).k;
            door = (gen (genMerge.mkOptionType t) d).k;
            mounted = nixpkgs [ t ];
            mountedTwice = nixpkgs [
              t
              t
            ];
          };
        expected =
          let
            partial = {
              _type = "override";
              priority = 50;
              content = 5;
            };
          in
          {
            attrsOf = partial;
            nullOr = partial;
            door = partial;
            mounted = partial;
            mountedTwice = partial;
          };
      };
      # It is described as the lazy container it is, not by its own name
      test-partial-attrs-of-is-described-as-lazy = {
        expr = (genMerge.partialAttrsOf genMerge.types.int).description;
        expected = (genMerge.lazyAttrsOf genMerge.types.int).description;
      };
      # Beside gen's own `lazyAttrsOf` it refuses in both orders, as `partialSubmodule` does beside `submodule`; the
      # refusal's text is in ../tests-error
      test-partial-attrs-of-refuses-lazy-attrs-of = {
        expr =
          let
            p = genMerge.partialAttrsOf genMerge.types.int;
            l = genMerge.lazyAttrsOf genMerge.types.int;
          in
          [
            (genMerge.mergeTypes p l)
            (genMerge.mergeTypes l p)
          ];
        expected = [
          null
          null
        ];
      };
    };
}
