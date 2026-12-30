{
  genMerge,
  genTypes,
  nixpkgsLib,
  ...
}:
let
  inherit (import ./_fixtures/unique.nix { inherit genMerge nixpkgsLib; })
    g
    n
    t
    stock
    elemWith
    element
    engines
    forms
    write
    read
    at
    reject
    custom
    free
    observe
    foreign
    ;
  check = expr: expected: { inherit expr expected; };
  conflict = "REFUSED";
  cases =
    isGen: ev: types: u:
    let
      x = ty: defs: observe (read ev [ ty ] defs);
      i = u types.int;
      a = types.attrsOf types.int;
      sub = types.submodule {
        options.width = n.mkOption {
          type = types.int;
          default = 4;
        };
      };
      one = {
        a = 1;
      };
      two = {
        b = 2;
      };
      outer = types.attrsOf i;
      inner = u a;
      nullable = types.nullOr i;
      lazy =
        read ev
          [ (types.lazyAttrsOf i) ]
          [
            {
              a = 1;
              b = 2;
              c = throw "cold sibling";
            }
            { b = 2; }
          ];
      bare =
        read ev
          [ (u (types.listOf types.int)) ]
          [
            [
              1
              2
            ]
          ];
    in
    {
      test-singleton =
        check
          [
            bare
            (x (u sub) [ { } ]).width
            (x i [ 1 ])
          ]
          [
            [
              1
              2
            ]
            4
            1
          ];
      test-invalid = check (x (u (types.listOf types.int)) [
        [
          1
          "s"
        ]
      ]) conflict;
      test-conflicts =
        check
          [
            (x i [
              1
              1
            ])
            (x i [
              1
              2
            ])
          ]
          [ conflict conflict ];
      test-empty =
        check
          [
            (x i [ ])
            (x inner [ ])
            (x (u (types.nullOr types.int)) [ ])
          ]
          [
            conflict
            { }
            null
          ];
      test-condition =
        check
          [
            (x i [
              (n.mkIf false 1)
              2
            ])
            (x i [
              (n.mkIf true 1)
              2
            ])
          ]
          [ 2 conflict ];
      test-merge =
        check
          [
            (x i [
              (n.mkMerge [
                1
                1
              ])
            ])
            (x i [
              (n.mkMerge [
                1
                (n.mkIf false 2)
              ])
            ])
          ]
          [ conflict 1 ];
      test-force =
        check
          [
            (x i [
              (n.mkForce 1)
              (n.mkDefault (throw "cold"))
            ])
            (x i [
              (n.mkForce 1)
              (n.mkForce 1)
            ])
          ]
          [ 1 conflict ];
      test-default = check (observe
        (ev [
          {
            options.loom = n.mkOption {
              type = i;
              default = 1;
            };
          }
          (write "explicit" (n.mkOptionDefault 1))
        ]).config.loom
      ) conflict;
      test-attrs =
        check
          [
            (x outer [
              one
              two
            ])
            (x outer [
              one
              one
            ])
            (x inner [
              one
              two
            ])
          ]
          [
            (one // two)
            conflict
            conflict
          ];
      test-null =
        check
          [
            (x nullable [
              null
              null
            ])
            (x nullable [
              null
              1
            ])
            (x (u (types.nullOr types.int)) [ null ])
            (x (u (types.nullOr types.int)) [
              null
              null
            ])
          ]
          [ null conflict null conflict ];
      test-stack =
        check
          [
            (x (u (types.uniq types.int)) [ 1 ])
            (x (types.uniq i) [
              1
              1
            ])
          ]
          [ 1 conflict ];
      test-sibling =
        check
          [ (builtins.attrNames lazy) lazy.a (observe lazy.b) (observe lazy.c) ]
          [
            [
              "a"
              "b"
              "c"
            ]
            1
            conflict
            conflict
          ];
      test-message-cold = check (x (types.unique { message = throw "cold message"; } types.int) [ 1 ]) 1;
      test-union =
        check
          [
            (x (u (types.either types.int types.str)) [ "x" ])
            (x (types.either i types.int) [
              1
              1
            ])
          ]
          [ "x" conflict ];
      test-freeform =
        check
          (map (ds: observe (free ev inner ds)) [
            [ one ]
            [ (one // two) ]
            [
              one
              two
            ]
          ])
          [
            one
            (if isGen then one // two else conflict)
            conflict
          ];
    };
  matrix = builtins.listToAttrs (
    n.concatMap (
      engine:
      n.concatMap (
        form:
        let
          types = forms.${form};
          run = cases (engine == "gen") engines.${engine} types;
        in
        [
          {
            name = "unique-${engine}-${form}-short";
            value = run types.uniq;
          }
          {
            name = "unique-${engine}-${form}-long";
            value = run (custom types);
          }
        ]
      ) (builtins.attrNames forms)
    ) (builtins.attrNames engines)
  );
  u = t.uniq;
  a = t.attrsOf t.int;
  bad = {
    bad = 1;
  };
  good = {
    ok = 2;
  };
  defined = ty: t.defineType (reject ty);
  fallback = first: at (t.either first a) [ bad ];
  eitherStock = first: observe (read engines.nixpkgs [ (stock.either first a) ] [ bad ]);
  mixed =
    left: right: value:
    map (ts: observe (read engines.gen ts [ value ])) [
      [
        left
        right
      ]
      [
        right
        left
      ]
    ];
  foreignAttrs = stock.uniq (stock.attrsOf stock.int);
  sub = types: types.submodule { options.width = n.mkOption { type = types.int; }; };
  docs =
    types: wrap:
    map
      (
        ty:
        let
          v = wrap types (types.uniq ty);
        in
        [
          v.description
          v.descriptionClass
          (builtins.attrNames (v.getSubOptions [ "loom" ]))
        ]
      )
      [
        (types.listOf types.int)
        (types.either types.int types.str)
        (sub types)
      ];
  wrap = message: t.unique { inherit message; } t.int;
  enum = name: t.enum "thread" [ name ];
  unique = {
    test-public =
      check
        [
          (t ? attrsOf)
          (t ? nullOr)
          (t ? unique)
          (t ? uniq)
          (g ? unique)
          (g ? uniq)
        ]
        [ true true true true false false ];
    test-identity =
      check
        [
          ((wrap "a").__mint == (wrap "b").__mint)
          ((wrap "a").__mint == (wrap "a").__mint)
          ((u t.int).__mint == (wrap "").__mint)
        ]
        [ false true true ];
    test-cold-join = check (read engines.gen
      [ (wrap (throw "cold left")) (wrap (throw "cold right")) ]
      [ 1 ]
    ) 1;
    test-own-description =
      let
        named = t.deriveType { description = "chosen"; } "named";
      in
      check
        [ (t.nullOr (named (u t.int))).description (u (named t.int)).description ]
        [ "null or chosen" "chosen" ];
    test-reordered-list =
      check
        (at (u (t.listOf t.int)) [
          (n.mkBefore [
            2
            1
          ])
        ])
        [
          2
          1
        ];
    test-joined-check =
      let
        both = (t.attrsOf t.int) // {
          verify = v: if v ? a && v ? b then null else "both keys required";
        };
        parts = [
          { a = 1; }
          { b = 2; }
        ];
      in
      check
        [ (at both parts) (observe (at (u both) parts)) ]
        [
          {
            a = 1;
            b = 2;
          }
          conflict
        ];
    test-lazy-rejected =
      let
        v = at (t.lazyAttrsOf (u (reject a))) [
          {
            here = good;
            there = bad;
          }
        ];
      in
      check [ v.here (observe v.there) ] [ good conflict ];
    test-both-good = check (at (reject (u (reject a))) [ good ]) good;
    test-either-reordered = check (at (t.either t.int (u (reject a))) [ good ]) good;
    test-duplicate-invalid = check (observe (
      at (t.either (u (reject a)) a) [
        bad
        bad
      ]
    )) conflict;
    test-freeform-same-source = check (observe
      (engines.gen [
        { freeformType = u a; }
        {
          _file = "same";
          config.a = 1;
        }
        {
          _file = "same";
          config.b = 2;
        }
      ]).config
    ) conflict;
    test-freeform-invalid = check (observe (free engines.gen (u a) [ { a = "wrong"; } ])) conflict;
    test-name =
      check
        [
          (u t.int).name
          (u t.int).functor.name
          (builtins.attrNames (u t.int).functor.payload)
          ((u a).merge ? v2)
        ]
        [
          "unique"
          "unique"
          [ "elemType" ]
          false
        ];
    test-foreign-check =
      check
        (map (b: observe (read engines.nixpkgs [ ((u a) // { check = _: b; }) ] [ good ])) [
          true
          false
        ])
        [
          good
          conflict
        ];
    test-gen-union = check (map fallback [
      (reject a)
      (u (reject a))
      (u (defined a))
      (u (u (reject a)))
      (reject (u a))
      (defined (u a))
      (u (t.nullOr (reject a)))
      (t.nullOr (u (reject a)))
      (t.oneOf [
        (u (reject a))
        t.int
      ])
    ]) (builtins.genList (_: bad) 9);
    test-stock-union =
      check
        (map eitherStock [
          (defined a)
          (u (defined a))
          (u (reject a))
        ])
        [
          bad
          bad
          conflict
        ];
    test-rejected =
      check
        (map (ty: observe (at ty [ bad ])) [
          (u (reject a))
          (reject (u a))
          (reject (u (reject a)))
        ])
        [
          conflict
          conflict
          conflict
        ];
    test-losing-arm =
      check
        (map
          (
            ty:
            at (t.either ty (
              t.int
              // {
                check = _: throw "cold check";
                verify = _: throw "cold verify";
              }
            )) [ good ]
          )
          [
            a
            (u a)
          ]
        )
        [
          good
          good
        ];
    test-gen-types-membership =
      let
        exercise =
          ty: good:
          let
            wrapped = u ty;
            serve = type: value: observe (read engines.nixpkgs [ type ] [ value ]);
            choice = stock.either wrapped stock.str;
            attrs = stock.attrsOf wrapped;
          in
          [
            (wrapped.check good)
            (wrapped.check false)
            (serve wrapped good)
            (serve wrapped false)
            (serve choice good)
            (serve choice "other")
            (serve choice false)
            (serve attrs { x = good; })
            (serve attrs { x = false; })
          ];
        expected = good: [
          true
          false
          good
          conflict
          good
          "other"
          conflict
          { x = good; }
          conflict
        ];
      in
      check
        [
          (exercise genTypes.int 1)
          (exercise (genTypes.enum "colour" [ "red" ]) "red")
          (exercise (genTypes.struct "point" { x = genTypes.int; }) { x = 1; })
        ]
        [
          (expected 1)
          (expected "red")
          (expected { x = 1; })
        ];
    test-unrelated-carries-stays-cold =
      check
        (map
          (
            ty:
            (t.either (ty // { carries = throw "unread carries"; }) t.int).merge
              [ "loom" ]
              [
                {
                  file = "silk";
                  value = "ok";
                }
              ]
          )
          [
            stock.str
            t.str
          ]
        )
        [
          "ok"
          "ok"
        ];
    test-mixed-element = check (mixed (u (reject a)) foreignAttrs bad) [
      conflict
      conflict
    ];
    test-mixed-wrapper = check (mixed (reject (u a)) foreignAttrs bad) [
      conflict
      conflict
    ];
    test-mixed-stock =
      check (mixed (u a) (stock.uniq (stock.addCheck (stock.attrsOf stock.int) (v: !(v ? bad)))) bad)
        [
          conflict
          conflict
        ];
    test-mixed-good =
      check
        (mixed (u (reject a)) (stock.uniq (stock.addCheck (stock.attrsOf stock.int) (v: !(v ? bad)))) good)
        [
          good
          good
        ];
    test-docs = check (docs t (_: x: x)) (docs stock (_: x: x));
    test-docs-nested = check (docs t (types: types.nullOr)) (docs stock (types: types.nullOr));
    test-join =
      check
        (map (ty: ty.check "b") [
          ((u (enum "a")).typeMerge (u (enum "b")).functor)
          ((u (enum "b")).typeMerge (u (enum "a")).functor)
        ])
        [
          true
          true
        ];
    test-incompatible =
      check
        [
          ((u t.int).typeMerge (u t.str).functor == null)
          ((u t.int).typeMerge t.int.functor == null)
        ]
        [ true true ];
    test-foreign-values = check (n.mapAttrs (_: ty: (at ty [ { tag = "silk"; } ]).tag) foreign) (
      n.mapAttrs (_: _: "silk") foreign
    );
  };
in
{
  flake.tests = matrix // {
    inherit unique;
  };
}
