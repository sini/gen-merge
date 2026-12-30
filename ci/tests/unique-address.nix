{ genMerge, nixpkgsLib, ... }:
let
  inherit (import ./_fixtures/unique.nix { inherit genMerge nixpkgsLib; })
    g
    t
    stock
    element
    elemWith
    at
    read
    engines
    custom
    observe
    ;
  value = {
    tag = "silk";
  };
  root = ty: (at ty [ value ]).seen;
  keyed =
    ty: mods:
    (engines.gen ([ { options.loom = g.mkOption { type = ty; }; } ] ++ mods)).config.loom.seen;
  seed = {
    key = "spindle";
    config.loom = value;
  };
  other = {
    key = "idle";
    config.loom = g.mkIf false value;
  };
  default =
    ty:
    (engines.gen [
      {
        options.loom = g.mkOption {
          type = ty;
          default = value;
        };
      }
    ]).config.loom.seen;
  attrs =
    ty:
    (at ty [
      {
        warp = value;
        weft = value;
      }
    ]);
  list =
    ty:
    map (x: x.seen) (
      at ty [
        [
          value
          value
        ]
      ]
    );
  expected = root element;
  eq = expr: reference: {
    inherit expr;
    expected = reference;
  };
  cases =
    u:
    let
      wrapped = u element;
      attr = t.attrsOf element;
      lazy = t.lazyAttrsOf element;
      pair = x: [
        x.warp.seen
        x.weft.seen
      ];
      lazyValue = at (t.lazyAttrsOf wrapped) [
        {
          warp = value;
          weft = throw "cold";
        }
      ];
      declares = t.submodule {
        options.thread = g.mkOption {
          type = element;
          default = { };
        };
      };
      empty = t.submodule { };
      through = xs: (read engines.gen xs [ { thread = value; } ]).thread.seen;
    in
    {
      test-root = eq (root wrapped) expected;
      test-distinct = eq (map (ty: pair (attrs ty)) [
        (u attr)
        (t.attrsOf wrapped)
        (u lazy)
        (t.lazyAttrsOf wrapped)
      ]) (builtins.genList (_: pair (attrs attr)) 4);
      test-nullable =
        eq
          [ (root (t.nullOr wrapped)) (root (u (t.nullOr element))) ]
          [ expected expected ];
      test-list =
        eq
          [ (list (u (t.listOf element))) (list (t.listOf wrapped)) ]
          [ (list (t.listOf element)) (list (t.listOf element)) ];
      test-union = eq (map root [
        (t.either wrapped t.int)
        (t.either t.int wrapped)
        (u (t.either t.int element))
        (t.oneOf [
          t.int
          t.str
          wrapped
        ])
        (t.uniq wrapped)
      ]) (builtins.genList (_: expected) 5);
      test-reorder =
        eq
          [
            (keyed wrapped [
              seed
              other
            ])
            (keyed wrapped [
              other
              seed
            ])
          ]
          [
            (keyed element [ seed ])
            (keyed element [ seed ])
          ];
      test-default = eq (default wrapped) (default element);
      test-unflagged = eq (at (u (elemWith false [ ])) [ value ]).handed [
        [
          "file"
          "value"
        ]
      ];
      test-cold =
        eq
          [ (builtins.attrNames lazyValue) lazyValue.warp.seen (observe lazyValue.weft) ]
          [
            [
              "warp"
              "weft"
            ]
            (attrs attr).warp.seen
            "REFUSED"
          ];
      test-native-pair =
        eq
          (map through [
            [
              (u declares)
              (u empty)
            ]
            [
              (u empty)
              (u declares)
            ]
          ])
          [
            (through [
              declares
              empty
            ])
            (through [
              empty
              declares
            ])
          ];
      test-mixed =
        eq
          (map through [
            [
              (u declares)
              (stock.uniq empty)
            ]
            [
              (stock.uniq empty)
              (u declares)
            ]
          ])
          (
            map through [
              [
                (stock.uniq declares)
                (stock.uniq empty)
              ]
              [
                (stock.uniq empty)
                (stock.uniq declares)
              ]
            ]
          );
      test-open-control =
        eq
          (through [
            (stock.uniq declares)
            (stock.uniq empty)
          ])
          [
            [
              { open = [ "loom" ]; }
              "a:2"
              "thread"
            ]
          ];
      test-forced =
        eq
          (at wrapped [
            (g.mkForce value)
            (g.mkDefault (throw "cold"))
          ]).seen
          (at element [
            (g.mkForce value)
            (g.mkDefault (throw "cold"))
          ]).seen;
      test-mixed-control =
        eq
          (through [
            declares
            empty
          ])
          [
            [
              "a:2"
              "loom"
              "thread"
            ]
          ];
    };
in
{
  flake.tests.unique-address = {
    test-exact-control = eq expected [
      [
        "a:1"
        "loom"
      ]
    ];
    test-distinct-control = eq (
      (attrs (t.attrsOf element)).warp.seen != (attrs (t.attrsOf element)).weft.seen
    ) true;
  };
  flake.tests.unique-address-short = cases t.uniq;
  flake.tests.unique-address-long = cases (custom t);
}
