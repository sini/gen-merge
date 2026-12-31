# The checks a freeform fold owes (`interface.rebuildClosed.guard.completed`): an owed copy's `verify` in a stock
# container, and a container's own `verify` where its fold states no pair carrying it. Every obligation is laid on
# the value the selected raw callable built, at the declared position, and read only there.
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
  seam = modules: modulesShLib.evalModules { inherit modules; };

  no = bad: v: if v == bad then "rejected by the copy" else null;
  copy = g.int // {
    verify = v: if v == 7 then "rejected by the copy" else g.int.verify v;
  };
  # a copy whose `verify` aborts: nothing may ask it for a value nobody reads
  loud = g.int // {
    verify = _: throw "asked";
  };

  free = type: v: [
    { freeformType = type; }
    v
  ];
  both = type: v: [
    (read (run (free type v)).config)
    (read (seam (free type v)).config)
  ];
  one = type: v: read (run (free type v)).config;

  limit = m.mkOption {
    type = s.int;
    default = 5;
  };
  noNine = x: if x.n.a or 0 == 9 then "nine" else null;
  bad = {
    n.a = 9;
    m.a = 4;
  };
  good = {
    n.a = 3;
    m.a = 4;
  };
  observe =
    type: v:
    let
      c =
        (run [
          {
            freeformType = type;
            options.l = limit;
          }
          v
        ]).config;
    in
    [
      (read c.n.a)
      (read c.m.a)
      (read c.l)
      (read (b.attrNames c))
    ];
  refusedAll = [
    "refused"
    "refused"
    5
    [
      "l"
      "m"
      "n"
    ]
  ];
  served = [
    3
    4
    5
    [
      "l"
      "m"
      "n"
    ]
  ];

  # a replaced `merge` returns keys and values the author never wrote
  replaced = v: s.attrsOf copy // { merge = _: _: v; };
  doubled = s.attrsOf copy // {
    merge = _: defs: b.mapAttrs (_: x: x * 2) (b.foldl' (a: d: a // d.value) { } defs);
  };
  # a replaced `__functor` of the merge itself
  sevenFor = s.attrsOf copy // {
    merge = (s.attrsOf copy).merge // {
      __functor =
        _: _: defs:
        b.mapAttrs (_: _: 7) (b.foldl' (a: d: a // d.value) { } defs);
    };
  };
  cont = g.defineType (g.attrsOf g.anything // { verify = noNine; });
  mko = g.mkOptionType (s.attrsOf s.anything // { verify = noNine; });
  mkg = g.mkOptionType (g.attrsOf g.anything // { verify = noNine; });
  outer = type: verify: g.defineType (type // { inherit verify; });
  # the copy `n` stock maps down, and a value `v` there
  deep = n: if n == 0 then copy else s.attrsOf (deep (n - 1));
  deepv = n: v: if n == 0 then v else { a = deepv (n - 1) v; };
  at = n: v: one (deep n) { k = deepv (n - 1) v; };

  # a `verify` rewritten by `//` over a door's return, whose merge still carries the one before
  ok = _: null;
  noSeven = x: if x.k or 0 == 7 then "rewritten" else null;
  stockAny = s.attrsOf s.anything;
  genAny = g.attrsOf g.anything;
  rewritten = door: base: {
    after = door (base // { verify = ok; }) // {
      verify = noSeven;
    };
    twice = door (base // { verify = ok; }) // { verify = ok; } // { verify = noSeven; };
    redoor = door (door (base // { verify = ok; }) // { verify = noSeven; });
    same = door (base // { verify = noSeven; }) // {
      verify = noSeven;
    };
  };
  rewrites = f: [
    (f (rewritten g.defineType stockAny))
    (f (rewritten g.defineType genAny))
    (f (rewritten g.mkOptionType stockAny))
    (f (rewritten g.mkOptionType genAny))
  ];
  every =
    v:
    b.listToAttrs (
      map
        (name: {
          inherit name;
          value = v;
        })
        [
          "after"
          "redoor"
          "same"
          "twice"
        ]
    );
  copySeven = x: if x == 7 then "rewritten" else null;
  leaf = door: door (g.int // { verify = ok; }) // { verify = copySeven; };

  # freeform types gen threads: the fold is taken from the threaded record, the `verify` from the declared one
  int0 = {
    options.k = genMerge.mkOption {
      type = g.int;
      default = 0;
    };
  };
  part = g.submodule int0;
  deepBad = x: if x.q.k or 0 == 7 then "deep" else null;
  threaded = [
    (g.attrsOf part)
    (g.attrsOf (g.nullOr part))
    (g.attrsOf (g.either part g.str))
    (g.attrsOf (g.submodule { freeformType = g.attrsOf g.int; }))
  ];
  threadedDoors = [
    (c: c // { verify = deepBad; })
    (c: g.defineType (c // { verify = deepBad; }))
    (c: g.mkOptionType (c // { verify = deepBad; }))
    (c: g.defineType (c // { verify = ok; }) // { verify = deepBad; })
    (c: g.defineType (c // { verify = deepBad; }) // { verify = deepBad; })
  ];
  threadedAt = v: map (c: map (d: one (d c) v) threadedDoors) threaded;
  everyThreaded = v: map (_: map (_: v) threadedDoors) threaded;
  rootBad = x: if x.k or 0 == 7 then "root" else null;
  atRoot =
    v:
    map (d: one (d (part // { verify = rootBad; })) v) [
      (t: t)
      g.defineType
      g.mkOptionType
    ];
  below =
    v:
    read
      (run [
        {
          options.o = m.mkOption {
            type = g.submodule { freeformType = g.defineType (g.attrsOf part // { verify = deepBad; }); };
          };
        }
        { o = v; }
      ]).config.o;
in
{
  flake.tests.freeform-owed = {
    # an element's `verify` below a stock container
    test-attrsOf-copy = cell (both (s.attrsOf copy) { k = 7; }) [
      "refused"
      "refused"
    ];
    test-attrsOf-copy-served = cell (both (s.attrsOf copy) { k = 1; }) [
      { k = 1; }
      { k = 1; }
    ];
    test-lazyAttrsOf-copy = cell (one (s.lazyAttrsOf copy) { k = 7; }) "refused";
    test-listOf-copy = cell (one (s.attrsOf (s.listOf copy)) {
      k = [
        1
        7
      ];
    }) "refused";
    test-listOf-copy-served =
      cell
        (one (s.attrsOf (s.listOf copy)) {
          k = [
            1
            2
          ];
        })
        {
          k = [
            1
            2
          ];
        };
    test-nullOr-copy = cell (one (s.attrsOf (s.nullOr copy)) { k = 7; }) "refused";
    test-nullOr-copy-null = cell (one (s.attrsOf (s.nullOr copy)) { k = null; }) { k = null; };
    # past `importedTypeWalkFuel` the fold homes the type instead (`canNest`'s exhaustion), which judges the copy too
    test-depth-across-the-walk-fuel =
      cell
        (map (n: at n 7) [
          31
          32
          33
          34
        ])
        [
          "refused"
          "refused"
          "refused"
          "refused"
        ];
    # a rewritten `verify` is asked at the whole value and at an element, at both doors, over a stock and a gen container
    test-rewritten-verify = cell (rewrites (b.mapAttrs (_: t: one t { k = 7; }))) (
      rewrites (_: every "refused")
    );
    test-rewritten-verify-served = cell (rewrites (b.mapAttrs (_: t: one t { k = 1; }))) (
      rewrites (_: every { k = 1; })
    );
    test-rewritten-element-verify = cell (rewrites (
      b.mapAttrs (_: t: one (s.attrsOf t) { q.k = 7; })
    )) (rewrites (_: every "refused"));
    test-rewritten-element-verify-served = cell (rewrites (
      b.mapAttrs (_: t: one (s.attrsOf t) { q.k = 1; })
    )) (rewrites (_: every { q.k = 1; }));
    test-rewritten-leaf-verify =
      cell
        (map (door: one (s.attrsOf (leaf door)) { q = 7; }) [
          g.defineType
          g.mkOptionType
        ])
        [
          "refused"
          "refused"
        ];
    # a rewrite that accepts more is read as the declared option reads it: the door's own `verify` stays laid in a stock
    # container's merge, and a gen container's fold never held it
    test-rewritten-to-accept-more =
      cell
        (map (base: one (g.defineType (base // { verify = noSeven; }) // { verify = ok; }) { k = 7; }) [
          stockAny
          genAny
        ])
        [
          "refused"
          { k = 7; }
        ];
    test-threaded-verify = cell (threadedAt { q.k = 7; }) (everyThreaded "refused");
    test-threaded-verify-served = cell (threadedAt { q.k = 1; }) (everyThreaded {
      q.k = 1;
    });
    test-threaded-verify-below-a-submodule =
      cell
        (map below [
          { q.k = 7; }
          { q.k = 1; }
        ])
        [
          "refused"
          { q.k = 1; }
        ];
    test-root-submodule-verify = cell (atRoot { k = 7; }) [
      "refused"
      "refused"
      "refused"
    ];
    test-root-submodule-verify-served = cell (atRoot { k = 1; }) (
      map (_: { k = 1; }) [
        1
        2
        3
      ]
    );
    test-threaded-emptied-definition-is-judged = cell (one
      (g.defineType (g.attrsOf part // { verify = x: if x == { } then "empty" else null; }))
      {
        q = genMerge.mkIf false { };
      }
    ) "refused";
    test-threaded-names-ask-nothing = cell (read (
      b.attrNames (run (free (g.attrsOf part // { verify = _: throw "asked"; }) { q.k = 1; })).config
    )) [ "q" ];
    test-threaded-declared-sibling-unread = cell (read
      (run [
        {
          freeformType = g.attrsOf part // {
            verify = _: throw "asked";
          };
          options.l = limit;
        }
        { q.k = 1; }
      ]).config.l
    ) 5;
    # an unmodified container is judged the same whether or not the record around it states a `verify`
    test-inner-rejection-under-accepting-outer = cell (one (outer (s.attrsOf copy) (_: null)) {
      k = 7;
    }) "refused";
    test-outer-rejection-over-valid-child = cell (one (outer (s.attrsOf copy) (
      x: if x ? k then "outer" else null
    )) { k = 1; }) "refused";

    # names, siblings and unread entries stay readable
    test-names-ask-nothing = cell (read (b.attrNames (run (free (s.attrsOf loud) { k = 1; })).config)) [
      "k"
    ];
    test-sibling-unread = cell (read
      (run (
        free (s.attrsOf copy) {
          k = 7;
          j = 1;
        }
      )).config.j
    ) 1;
    test-list-length-asks-nothing = cell (read (
      b.length
        (run (
          free (s.attrsOf (s.listOf loud)) {
            k = [
              1
              2
            ];
          }
        )).config.k
    )) 2;
    test-declared-sibling-unread = cell (read
      (run [
        {
          freeformType = s.attrsOf loud;
          options.l = limit;
        }
        { k = 1; }
      ]).config.l
    ) 5;

    # the selected callable is the fold: a replacement is judged at what it returns, and nothing is rebuilt
    test-replaced-merge-adds-keys =
      cell
        (one (replaced {
          k = 41;
          more = 42;
        }) { k = 1; })
        {
          k = 41;
          more = 42;
        };
    test-replaced-merge-written-owed =
      cell
        (one (replaced {
          k = 41;
          more = 42;
        }) { k = 7; })
        {
          k = 41;
          more = 42;
        };
    test-replaced-merge-unread-throw = cell (read
      (run (
        free (replaced {
          k = 41;
          more = throw "asked";
        }) { k = 1; }
      )).config.k
    ) 41;
    test-replaced-merge-read-throw = cell (one (replaced { more = throw "asked"; }) {
      k = 1;
    }) "refused";
    test-replaced-merge-doubles = cell (one doubled { k = 1; }) { k = 2; };
    test-replaced-merge-omits = cell (one (replaced { }) { k = 7; }) { };
    test-replaced-merge-throws = cell (one (s.attrsOf copy // { merge = _: _: throw "merge"; }) {
      k = 1;
    }) "refused";
    test-replaced-functor-returns-the-rejected = cell (one sevenFor { k = 1; }) "refused";
    # a container's own `verify`, on the whole value, at both doors
    test-gen-container-verify = cell (observe cont bad) refusedAll;
    test-gen-container-verify-served = cell (observe cont good) served;
    test-mkOptionType-verify = cell (observe mko bad) refusedAll;
    test-mkOptionType-verify-served = cell (observe mko good) served;
    test-mkOptionType-gen-verify = cell (observe mkg bad) refusedAll;
    # a leaf's `verify` is its own domain, which a freeform site never asks (ADR-0039 open), as nixpkgs never does
    test-leaf-domain-unasked = cell (one (g.defineType (g.str // { verify = _: "leaf"; })) { q = 1; }) {
      q = 1;
    };
    # an emptied definition set is still a value to judge; no definition at all asks nothing
    test-emptied-definition-is-judged = cell (one (g.defineType (
      g.attrsOf g.int // { verify = no { }; }
    )) { k = genMerge.mkIf false 1; }) "refused";
    test-no-definition-asks-nothing = cell (read
      (run [
        {
          freeformType = g.defineType (g.attrsOf g.int // { verify = _: throw "asked"; });
          options.l = limit;
        }
      ]).config
    ) { l = 5; };
  };
}
