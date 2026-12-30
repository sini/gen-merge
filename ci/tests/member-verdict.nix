{
  genMerge,
  nixpkgsLib,
  modulesShLib,
  ...
}:
let
  g = genMerge.types;
  m = nixpkgsLib;
  s = m.types;
  b = builtins;
  cell = expr: expected: { inherit expr expected; };
  read =
    v:
    let
      r = b.tryEval (b.deepSeq v v);
    in
    if r.success then r.value else "refused";
  run = genMerge.evalModuleTree { };
  stock = modules: m.evalModules { inherit modules; };
  seam = modules: modulesShLib.evalModules { inherit modules; };
  any = s.attrsOf s.anything;
  noNine = x: if x.n or 0 == 9 then "nine" else null;
  door = type: verify: g.defineType (type // { inherit verify; });
  limit = m.mkOption {
    type = s.int;
    default = 5;
  };
  decl = {
    options.limit = limit;
    freeformType = door any noNine;
  };
  inner = g.submodule decl;
  opt = type: m.mkOption { inherit type; };
  at =
    ev: type: v:
    (ev [
      { options.o = opt type; }
      { config.o = v; }
    ]).config.o;
  project = type: f: door type (x: if f x == 5 then null else "outer");
  choose =
    type: f: v:
    read (at stock (s.either (project type f) any) v);
  bad = {
    n = 9;
    m = 4;
  };
  good = {
    n = 3;
    m = 4;
  };
  child = type: g.submodule { options.p = opt type; };
  record = run [
    decl
    bad
  ];
  override =
    fn:
    let
      d = door any (_: null);
    in
    d
    // {
      merge = d.merge // {
        __functor =
          _: loc: ds:
          fn (d.merge loc ds);
      };
    };
  using =
    type: v:
    read
      (run [
        { freeformType = type; }
        v
      ]).config;
  sub = s.submodule { options.a = opt s.int; };
  different = sub // {
    substSubModules = _: different;
    merge = {
      __functor = _: _: _: { via = "called"; };
      v2 = _: {
        headError = null;
        value = {
          via = "v2";
        };
        valueMeta = { };
      };
    };
  };
  nullable = s.nullOr (s.submodule { });
  coerced = s.coercedTo s.int (_: { }) nullable;
  checked = s.addCheck nullable (_: true);
  freeformCase =
    container: child:
    let
      test =
        ev: ty:
        let
          value = vs: (ev ([ { freeformType = container ty; } ] ++ map (k: { inherit k; }) vs)).config.k;
          partial = ev [
            { freeformType = container ty; }
            {
              k = null;
              other = { };
            }
            { k = { }; }
          ];
        in
        [
          (read (value [
            null
            { }
          ]))
          (read (value [
            { }
            null
          ]))
          (read (value [ null ]))
          (read (value [ { } ]))
          (read partial.config.other)
        ];
      expected = [
        "refused"
        "refused"
        null
        { }
        { }
      ];
    in
    cell (
      [ (test stock child) ]
      ++ map (ev: test ev (g.mkOptionType child)) [
        stock
        seam
        run
      ]
    ) (b.genList (_: expected) 4);

in
{
  flake.tests.member-verdict = {
    test-checked-option-uses-v2 =
      cell
        (map (ev: (at ev different { }).via) [
          stock
          seam
          run
        ])
        [
          "v2"
          "v2"
          "v2"
        ];
    test-reject-before-v2 =
      cell
        (map (ev: read (at ev (s.addCheck sub (v: v != { a = 9; })) { a = 9; })) [
          seam
          run
        ])
        [
          "refused"
          "refused"
        ];
    test-freeform-coerced-null-conflict = freeformCase s.attrsOf coerced;
    test-freeform-lazy-coerced-null-conflict = freeformCase s.lazyAttrsOf coerced;
    test-freeform-checked-null-conflict = freeformCase s.attrsOf checked;
    test-freeform-lazy-checked-null-conflict = freeformCase s.lazyAttrsOf checked;
    test-project-depth =
      cell
        [
          (choose inner (x: x.limit) bad)
          (choose (child inner) (x: x.p.limit) { p = bad; })
          (choose (child (child inner)) (x: x.p.p.limit) { p.p = bad; })
          (choose (child (s.attrsOf inner)) (x: x.p.a.limit) { p.a = bad; })
          (choose (child (s.listOf inner)) (x: (b.head x.p).limit) { p = [ bad ]; })
          (choose (child inner) (x: if x.p ? limit then 5 else 0) { p = bad; })
          (choose inner (x: x.limit) good)
        ]
        [
          bad
          { p = bad; }
          { p.p = bad; }
          { p.a = bad; }
          { p = [ bad ]; }
          { p = bad; }
          (good // { limit = 5; })
        ];
    test-foreign-intermediate =
      cell
        [
          (choose (child (s.submodule { options.q = opt inner; })) (x: x.p.q.limit) { p.q = bad; })
          (choose (child (s.uniq inner)) (x: x.p.limit) { p = bad; })
          (choose (child (s.coercedTo s.int (_: { }) inner)) (x: x.p.limit) { p = bad; })
          (choose (g.mkOptionType inner) (x: x.limit) bad)
          (read (b.attrNames (at stock inner bad)))
        ]
        [
          { p.q = bad; }
          { p = bad; }
          { p = bad; }
          bad
          "refused"
        ];
    test-rebuilt-projection =
      cell
        (map (type: read (at run (s.either (project type (x: x.limit)) any) bad)) [
          (g.mkOptionType (s.nullOr inner))
          (s.addCheck (g.nullOr inner) (_: true))
        ])
        [
          bad
          bad
        ];
    test-unvisited-member =
      cell
        (at stock (s.either (project (g.submodule {
          options = {
            inherit limit;
            p = opt inner;
          };
        }) (x: x.limit)) any) { p = bad; }).limit
        5;
    test-real-definition-name =
      cell
        (run [
          { options."<definition>" = opt inner; }
          { config."<definition>" = bad; }
        ]).config."<definition>".limit
        5;
    test-rejected-metadata =
      cell
        [
          (b.attrNames record.config)
          record.config.limit
          (b.attrNames (removeAttrs record.options [ "_module" ]))
          (read record.optionDefs.realized.unmatched)
          (read record.optionDefs.topDefs)
          (read record.optionDefs.realized)
          (read record.freeformConfig.n)
          (read record.warmDecision.uncheckedConfig.m)
          (read record.config.m)
          (read record.config.n)
          (read record.config)
        ]
        [
          [
            "limit"
            "m"
            "n"
          ]
          5
          [ "limit" ]
          "refused"
          "refused"
          "refused"
          "refused"
          "refused"
          "refused"
          "refused"
          "refused"
        ];
    test-judgement =
      cell
        [ (genMerge.verifyValue inner bad) (genMerge.verifyValue inner good) ]
        [ "`<value>': nine" null ];
    test-unread =
      cell
        (b.attrNames
          (run [
            {
              freeformType = door (s.lazyAttrsOf s.anything) noNine;
              options.limit = limit;
            }
            {
              n = 3;
              m = throw "cold";
            }
          ]).config
        )
        [
          "limit"
          "m"
          "n"
        ];
    test-neighbour =
      cell
        (
          let
            r = run [
              { freeformType = door any (x: if x.n.a == 9 then "nine" else null); }
              {
                n.a = 9;
                n.b = 1;
                m = 4;
              }
            ];
          in
          [
            (read (b.attrNames r.config.n))
            (read (r.config.n ? b))
            (read r.config.m)
          ]
        )
        [
          "refused"
          "refused"
          "refused"
        ];
    test-stacked =
      cell
        (
          let
            r = run [
              { freeformType = door (door any noNine) (_: null); }
              bad
            ];
          in
          [
            (b.attrNames r.config)
            (read r.config.m)
          ]
        )
        [
          [
            "m"
            "n"
          ]
          "refused"
        ];
    test-author-merge =
      cell
        [
          (using (override (x: x // { z = 1; })) { n = 3; })
          (using (override (b.mapAttrs (_: v: v * 2))) { n = 3; })
          (using (override (x: if x.n == 9 then throw "author" else x)) bad)
        ]
        [
          {
            n = 3;
            z = 1;
          }
          { n = 6; }
          "refused"
        ];
    test-no-survivors =
      cell
        (
          let
            d = {
              freeformType = door any (_: "empty");
            };
          in
          [
            (read (run [ d ]).config)
            (read
              (run [
                d
                { n = m.mkIf false 1; }
              ]).config
            )
          ]
        )
        [
          { }
          "refused"
        ];
    test-sibling =
      cell
        (run [
          ({ config, ... }: {
            options.limit = limit;
            freeformType = door any (x: if x.n < config.limit then null else "too large");
          })
          good
        ]).config.n
        3;
  };
}
