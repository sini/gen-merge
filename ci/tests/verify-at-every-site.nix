# WHAT AN ELEMENT'S OWN `verify` REJECTS IS REFUSED AT A DECLARED OPTION AND AT A FREEFORM SITE ALIKE.
#
# A freeform site keeps the type's own callable, and so does a declared stock type stating a `verify`: the judgement is
# laid on the value that callable built (`lib/interface.nix` `rebuildClosed.guard`). Each shape has the rejected value and
# a good twin. RED at gen-merge 6ac9fe4d: every `rejects-*` cell and every `container-*` cell without `-served` reads the rejected value as served.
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
  read =
    v:
    let
      r = b.tryEval (b.deepSeq v v);
    in
    if r.success then r.value else "refused";
  run = modules: (genMerge.evalModuleTree { } modules).config;
  option = type: m.mkOption { inherit type; };

  c = g.int // {
    verify = v: if v == 7 then "seven" else null;
  };
  # nothing may ask this one for a value nobody reads
  asked = g.int // {
    verify = _: abort "asked";
  };
  accept = _: null;
  sub = s.submodule {
    options = {
      k = option c;
      j = m.mkOption {
        type = s.int;
        default = 3;
      };
    };
  };
  subWith = k: { inherit k; } // { j = 3; };

  # a function's result is read by calling it
  called = v: if b.isAttrs v && v ? k.__functor then v // { k = v.k 0; } else v;
  sites = {
    declared =
      t: v:
      read (
        called
          (run [
            { options.o = genMerge.mkOption { type = t; }; }
            { o = v; }
          ]).o
      );
    freeform =
      t: v:
      read (
        called (run [
          { freeformType = t; }
          v
        ])
      );
    entry =
      t: v:
      read (
        called
          (modulesShLib.evalModules {
            modules = [
              { freeformType = t; }
              v
            ];
          }).config
      );
    inside =
      t: v:
      read (
        called
          (run [
            { options.o = genMerge.mkOption { type = g.submodule { freeformType = t; }; }; }
            { o = v; }
          ]).o
      );
  };
  everywhere = f: b.mapAttrs (_: f) sites;

  # type, rejected definition, good definition, the good one's value
  shapes = {
    submodule = [
      (s.attrsOf sub)
      { q.k = 7; }
      { q.k = 1; }
      { q = subWith 1; }
    ];
    submodule-as-root = [
      sub
      { k = 7; }
      { k = 1; }
      (subWith 1)
    ];
    submodule-in-list = [
      (s.attrsOf (s.listOf sub))
      { q = [ { k = 7; } ]; }
      { q = [ { k = 1; } ]; }
      { q = [ (subWith 1) ]; }
    ];
    submodule-in-union = [
      (s.attrsOf (s.either sub s.str))
      { q.k = 7; }
      { q.k = 1; }
      { q = subWith 1; }
    ];
    submodule-coerced = [
      (s.attrsOf (s.coercedTo s.int (k: { inherit k; }) sub))
      { q = 7; }
      { q = 1; }
      { q = subWith 1; }
    ];
    submodule-renamed = [
      (s.attrsOf (sub // { name = "mine"; }))
      { q.k = 7; }
      { q.k = 1; }
      { q = subWith 1; }
    ];
    submodule-verify = [
      (s.submodule { options.k = option s.int; } // { verify = v: if v.k == 7 then "seven" else null; })
      { k = 7; }
      { k = 1; }
      { k = 1; }
    ];
    either = [
      (s.attrsOf (s.either c s.str))
      { k = 7; }
      { k = 1; }
      { k = 1; }
    ];
    oneOf = [
      (s.attrsOf (
        s.oneOf [
          s.bool
          c
          s.str
        ]
      ))
      { k = 7; }
      { k = 1; }
      { k = 1; }
    ];
    either-of-maps = [
      (s.either (s.attrsOf c) s.int)
      { k = 7; }
      { k = 1; }
      { k = 1; }
    ];
    uniq = [
      (s.attrsOf (s.uniq c))
      { k = 7; }
      { k = 1; }
      { k = 1; }
    ];
    uniq-as-root = [
      (s.uniq (s.attrsOf c))
      { k = 7; }
      { k = 1; }
      { k = 1; }
    ];
    coercedTo = [
      (s.attrsOf (s.coercedTo s.str b.stringLength c))
      { k = "sevenxx"; }
      { k = "x"; }
      { k = 1; }
    ];
    coercion-side = [
      (s.attrsOf (
        s.coercedTo (g.str // { verify = v: if v == "bad" then "bad" else null; }) b.stringLength s.int
      ))
      { k = "bad"; }
      { k = "x"; }
      { k = 1; }
    ];
    attrTag = [
      (s.attrsOf (s.attrTag { t = option c; }))
      { q.t = 7; }
      { q.t = 1; }
      { q.t = 1; }
    ];
    functionTo = [
      (s.attrsOf (s.functionTo c))
      { k = _: 7; }
      { k = _: 1; }
      { k = 1; }
    ];
    nullOr-union = [
      (s.attrsOf (s.nullOr (s.either c s.str)))
      { k = 7; }
      { k = null; }
      { k = null; }
    ];
    renamed = [
      (s.attrsOf c // { name = "settings"; })
      { k = 7; }
      { k = 1; }
      { k = 1; }
    ];
    renamed-element = [
      (s.attrsOf (s.listOf c // { name = "lines"; }))
      { k = [ 7 ]; }
      { k = [ 1 ]; }
      { k = [ 1 ]; }
    ];
    addCheck = [
      (s.attrsOf (s.addCheck (s.either c s.str) (_: true)))
      { k = 7; }
      { k = 1; }
      { k = 1; }
    ];
  };
  values = b.listToAttrs (
    b.concatMap (
      n:
      let
        t = b.elemAt shapes.${n} 0;
      in
      [
        {
          name = "test-rejects-${n}";
          value = {
            expr = everywhere (f: f t (b.elemAt shapes.${n} 1));
            expected = everywhere (_: "refused");
          };
        }
        {
          name = "test-serves-${n}";
          value = {
            expr = everywhere (f: f t (b.elemAt shapes.${n} 2));
            expected = everywhere (_: b.elemAt shapes.${n} 3);
          };
        }
      ]
    ) (b.attrNames shapes)
  );

  # a container's accepting `verify`, raw and through each door, stated before it, after it and twice
  doors = t: {
    raw = t // {
      verify = accept;
    };
    define = g.defineType (t // { verify = accept; });
    define-after = g.defineType t // {
      verify = accept;
    };
    define-twice = g.defineType (g.defineType (t // { verify = accept; }) // { verify = _: null; });
    make = g.mkOptionType (t // { verify = accept; });
    make-after = g.mkOptionType t // {
      verify = accept;
    };
    make-twice = g.mkOptionType (g.mkOptionType (t // { verify = accept; }) // { verify = _: null; });
  };
  containers = {
    inherit (shapes)
      submodule
      submodule-as-root
      submodule-in-union
      either-of-maps
      either
      uniq-as-root
      coercedTo
      attrTag
      functionTo
      ;
    map = [
      (s.attrsOf c)
      { k = 7; }
      { k = 1; }
      { k = 1; }
    ];
    list = [
      (s.attrsOf (s.listOf c))
      { k = [ 7 ]; }
      { k = [ 1 ]; }
      { k = [ 1 ]; }
    ];
  };
  containerCells = b.listToAttrs (
    b.concatMap (
      n:
      let
        ts = doors (b.elemAt containers.${n} 0);
        at = i: b.mapAttrs (_: t: everywhere (f: f t (b.elemAt containers.${n} i))) ts;
        all = v: b.mapAttrs (_: _: everywhere (_: v)) ts;
      in
      [
        {
          name = "test-container-${n}";
          value = {
            expr = at 1;
            expected = all "refused";
          };
        }
        {
          name = "test-container-${n}-served";
          value = {
            expr = at 2;
            expected = all (b.elemAt containers.${n} 3);
          };
        }
      ]
    ) (b.attrNames containers)
  );
  # the same types as an element: of a stock map, of a gen map, and at an option of a stock submodule
  positions = {
    stock = t: v: sites.declared (s.attrsOf t) { q = v; };
    gen = t: v: sites.declared (g.attrsOf t) { q = v; };
    option = t: v: sites.declared (s.submodule { options.q = option t; }) { q = v; };
    freeform = t: v: sites.freeform (s.attrsOf t) { q = v; };
  };
  below = v: b.mapAttrs (_: f: b.mapAttrs (_: t: f t v) (doors (s.attrsOf c))) positions;
  belowAll = v: b.mapAttrs (_: _: b.mapAttrs (_: _: v) (doors (s.attrsOf c))) positions;

  # the two sites that keep a callable
  kept = {
    freeform =
      t: v:
      run [
        { freeformType = t; }
        v
      ];
    declared =
      t: v:
      (run [
        {
          options.o = genMerge.mkOption {
            type = t // {
              verify = accept;
            };
          };
        }
        { o = v; }
      ]).o;
  };
  both = f: b.mapAttrs (_: f) kept;
  union = s.either c s.str;
  members = [
    (s.uniq c)
    (s.nullOr c)
  ];
  replaced = v: s.attrsOf union // { merge = _: _: v; };
  range = g.int // {
    verify = v: if v > 100 then "too big" else null;
  };
  typed.verify = v: if b.isInt v then null else "not an integer";
  # an author's type whose `merge` turns a string into its length
  parsed = m.mkOptionType {
    name = "parsed";
    check = b.isString;
    merge = _: defs: b.stringLength (b.head defs).value;
  };
  # type, a definition of the second member, its value, a definition the first member rejects
  chosen = [
    [
      (s.either (s.attrsOf range) (
        s.coercedTo s.str (n: { name = n; }) (s.submodule { options.name = option s.str; })
      ))
      "x"
      { name = "x"; }
      { a = 101; }
    ]
    [
      (s.either (s.attrsOf range) (s.coercedTo s.str (n: { name = n; }) (s.attrsOf s.str)))
      "x"
      { name = "x"; }
      { a = 101; }
    ]
    [
      (s.either (s.listOf range) (s.coercedTo s.str (n: [ n ]) (s.listOf s.str)))
      "x"
      [ "x" ]
      [ 101 ]
    ]
    [
      (s.either (s.attrsOf c) (s.functionTo s.int))
      (_: 7)
      7
      { a = 7; }
    ]
    [
      (s.either (s.attrsOf range) (s.functionTo (s.attrsOf range)))
      (_: { k = 1; })
      { k = 1; }
      (_: { k = 101; })
    ]
    [
      (s.either c parsed)
      "1234567"
      7
      7
    ]
    [
      (s.either s.bool (s.either parsed c))
      "1234567"
      7
      7
    ]
    [
      (s.functionTo (s.either c s.str))
      (_: "x")
      "x"
      (_: 7)
    ]
    [
      (s.attrListOf (s.either (s.listOf range) (s.coercedTo s.str (n: [ n ]) (s.listOf s.str))))
      [ { a = "x"; } ]
      [ { a = [ "x" ]; } ]
      [ { a = [ 101 ]; } ]
    ]
  ];
  # type, a rejected definition, a good one, its value
  V = s.attrsOf c // {
    verify = accept;
  };
  wrapped = [
    [
      (s.attrsOf (s.uniq V))
      { k.a = 7; }
      { k.a = 1; }
      { k.a = 1; }
    ]
    [
      (s.attrsOf (s.uniq (g.defineType V)))
      { k.a = 7; }
      { k.a = 1; }
      { k.a = 1; }
    ]
    [
      (s.attrsOf (s.coercedTo s.str (n: { a = b.stringLength n; }) V))
      { k = "sevenxx"; }
      { k = "x"; }
      { k.a = 1; }
    ]
    [
      (s.attrsOf (s.functionTo V))
      { k = _: { a = 7; }; }
      { k = _: { a = 1; }; }
      { k.a = 1; }
    ]
    [
      (s.attrsOf (s.attrTag { t = option V; }))
      { k.t.a = 7; }
      { k.t.a = 1; }
      { k.t.a = 1; }
    ]
    [
      (s.attrsOf (s.uniq (s.coercedTo s.str b.stringLength c)))
      { k = "sevenxx"; }
      { k = "x"; }
      { k = 1; }
    ]
  ];
in
{
  flake.tests.verify-at-every-site =
    values
    // containerCells
    // {
      test-below-a-container = {
        expr = below { k = 7; };
        expected = belowAll "refused";
      };
      test-below-a-container-served = {
        expr = below { k = 1; };
        expected = belowAll { q.k = 1; };
      };
      # a container's own rejection still stands beside its element's
      test-container-rejects-too = {
        expr = b.mapAttrs (
          _: f: f (s.attrsOf c // { verify = v: if v ? bad then "bad" else null; }) { bad = 1; }
        ) sites;
        expected = everywhere (_: "refused");
      };
      # a union passes on to a later member that takes the value
      test-union-passes-on = {
        expr = everywhere (f: f (s.attrsOf (s.either c s.int)) { k = 7; });
        expected = everywhere (_: {
          k = 7;
        });
      };
      # a member rejecting at its own position, stating a v2 answer (`nullOr`) and stating none (`uniq`)
      test-union-passes-on-below-a-verify = {
        expr = map (
          e: b.mapAttrs (_: t: everywhere (f: f (s.attrsOf (s.either t s.int)) { k = 7; })) (doors e)
        ) members;
        expected = map (
          e:
          b.mapAttrs (
            _: _:
            everywhere (_: {
              k = 7;
            })
          ) (doors e)
        ) members;
      };
      test-union-with-no-taker-below-a-verify = {
        expr = map (
          e: b.mapAttrs (_: t: everywhere (f: f (s.attrsOf (s.either t s.str)) { k = 7; })) (doors e)
        ) members;
        expected = map (e: b.mapAttrs (_: _: everywhere (_: "refused")) (doors e)) members;
      };
      test-gen-union-passes-on-below-a-verify = {
        expr = map (
          e: b.mapAttrs (_: t: everywhere (f: f (g.attrsOf (g.either t g.int)) { k = 7; })) (doors e)
        ) members;
        expected = map (
          e:
          b.mapAttrs (
            _: _:
            everywhere (_: {
              k = 7;
            })
          ) (doors e)
        ) members;
      };

      # ★ THE MEMBER IS THE ONE THE DEFINITIONS CHOSE. Each second member turns its definition into a value of the first's
      # form, and the first member's `verify` aborts on a value of another type: it is never asked.
      test-union-member-by-definition = {
        expr = map (x: both (f: read (called (f (s.attrsOf (b.elemAt x 0)) { k = b.elemAt x 1; })))) chosen;
        expected = map (
          x:
          both (_: {
            k = b.elemAt x 2;
          })
        ) chosen;
      };
      test-union-member-by-definition-rejects = {
        expr = map (x: both (f: read (called (f (s.attrsOf (b.elemAt x 0)) { k = b.elemAt x 3; })))) chosen;
        expected = map (_: both (_: "refused")) chosen;
      };
      # below a coercion that ran the definitions are not known: a value is refused only where no member can have made it
      test-union-below-a-coercion = {
        expr = map (t: both (f: read (f (s.attrsOf (s.coercedTo s.bool (_: "1234567") t)) { k = true; }))) [
          (s.either c parsed)
          (s.either parsed c)
        ];
        expected =
          map
            (
              _:
              both (_: {
                k = 7;
              })
            )
            [
              1
              2
            ];
      };
      test-union-below-a-coercion-rejects = {
        expr = both (
          f: read (f (s.attrsOf (s.coercedTo s.bool (_: 7) (s.either c (s.uniq c)))) { k = true; })
        );
        expected = both (_: "refused");
      };
      # a `verify` refines its own type: a value of another type that an author's `merge` returns is not a declared
      # element's to judge, nor a union member's. The freeform plane asks an element of every value (README)
      test-verify-is-asked-of-its-own-type = {
        expr = [
          (read (kept.declared (s.attrsOf range // { merge = _: _: { k = "x"; }; }) { k = 1; }))
          (read (
            kept.freeform (s.attrsOf (s.either range s.str) // { merge = _: _: { k = "x"; }; }) { k = 1; }
          ))
          (read (
            kept.freeform (
              s.attrsOf (g.int // { inherit (typed) verify; }) // { merge = _: _: { k = "x"; }; }
            ) { k = 1; }
          ))
        ];
        expected = [
          { k = "x"; }
          { k = "x"; }
          "refused"
        ];
      };

      # a container's accepting `verify` below a type a declared option rebuilds or keeps
      test-container-below-a-wrapper = {
        expr = map (x: everywhere (f: f (b.elemAt x 0) (b.elemAt x 1))) wrapped;
        expected = map (_: everywhere (_: "refused")) wrapped;
      };
      test-container-below-a-wrapper-served = {
        expr = map (x: everywhere (f: f (b.elemAt x 0) (b.elemAt x 2))) wrapped;
        expected = map (x: everywhere (_: b.elemAt x 3)) wrapped;
      };

      # names, neighbours, lengths and uncalled functions ask nothing
      test-names-ask-nothing = {
        expr = both (f: read (b.attrNames (f (s.attrsOf (s.either asked s.str)) { k = 1; })));
        expected = both (_: [ "k" ]);
      };
      test-neighbour-unread = {
        expr = both (
          f:
          read
            (f (s.attrsOf union) {
              k = 7;
              r = 1;
            }).r
        );
        expected = both (_: 1);
      };
      test-submodule-neighbour-unread = {
        expr = both (f: read (f (s.attrsOf sub) { q.k = 7; }).q.j);
        expected = both (_: 3);
      };
      test-list-length-asks-nothing = {
        expr = both (
          f:
          read (
            b.length
              (f (s.attrsOf (s.listOf (s.uniq asked))) {
                k = [
                  1
                  2
                ];
              }).k
          )
        );
        expected = both (_: 2);
      };
      test-uncalled-function-asks-nothing = {
        expr = both (f: read (b.isAttrs (f (s.attrsOf (s.functionTo asked)) { k = _: 7; }).k));
        expected = both (_: true);
      };
      # an option's type may depend on its submodule's name: the question is each instance's, not the type's
      test-options-differ-by-instance = {
        expr = both (
          f:
          let
            v =
              f
                (s.attrsOf (
                  s.submodule ({ name, ... }: { options.k = option (if name == "bad" then c else s.int); })
                ))
                {
                  bad.k = 7;
                  good.k = 7;
                };
          in
          [
            (read v.bad.k)
            (read v.good.k)
          ]
        );
        expected = both (_: [
          "refused"
          7
        ]);
      };

      # the author's callable is the fold, and is judged at what it returns
      test-replaced-merge-is-the-fold = {
        expr = both (
          f:
          read (
            f (replaced {
              k = 41;
              more = "a";
            }) { k = 7; }
          )
        );
        expected = both (_: {
          k = 41;
          more = "a";
        });
      };
      test-replaced-merge-returns-the-rejected = {
        expr = both (f: read (f (replaced { k = 7; }) { k = 1; }));
        expected = both (_: "refused");
      };
      test-replaced-element-merge = {
        expr = both (f: read (f (s.attrsOf (s.uniq c // { merge = _: _: 9; })) { k = 7; }));
        expected = both (_: {
          k = 9;
        });
      };
      test-replaced-v2-of-a-submodule-map = {
        expr = both (
          f:
          read (
            f (
              s.attrsOf sub
              // {
                merge = (s.attrsOf sub).merge // {
                  v2 =
                    a:
                    let
                      r = (s.attrsOf sub).merge.v2 a;
                    in
                    r // { value = b.mapAttrs (_: x: x // { k = 9; }) r.value; };
                };
              }
            ) { q.k = 1; }
          )
        );
        expected = both (_: {
          q = subWith 9;
        });
      };
      # properties are discharged before a coercion side is asked
      test-overridden-definition-is-not-asked = {
        expr = read (run [
          { freeformType = b.elemAt shapes.coercion-side 0; }
          { k = "bad"; }
          { k = m.mkForce "good"; }
        ]);
        expected.k = 4;
      };

      # KNOWN LIMITS (README): the fold's value names no evaluation, or no position, to judge
      test-limits-are-served = {
        expr = [
          (sites.freeform (s.attrsOf (s.uniq sub)) { q.k = 7; })
          (sites.freeform (s.attrsOf (s.attrTag { t = option sub; })) { q.t.k = 7; })
          (sites.freeform (s.attrsOf (s.functionTo sub)) { k = _: { k = 7; }; })
          (sites.freeform (s.attrsOf sub // { merge = loc: defs: (s.attrsOf sub).merge loc defs; }) {
            q.k = 7;
          })
          (sites.freeform (s.attrsOf (s.coercedTo s.bool (_: 7) union)) { k = true; })
        ];
        expected = [
          { q = subWith 7; }
          { q.t = subWith 7; }
          { k = subWith 7; }
          { q = subWith 7; }
          { k = 7; }
        ];
      };
      # what the README says to write there instead
      test-addCheck-in-the-limits = {
        expr =
          let
            checked = s.addCheck s.int (v: v != 7);
            sub = s.submodule { options.k = option checked; };
            box = m.mkOptionType {
              name = "box";
              check = b.isAttrs;
              merge = loc: defs: (s.attrsOf checked).merge loc defs;
              nestedTypes.elemType = checked;
            };
            two = t: f: [
              (sites.freeform t (f 7))
              (sites.freeform t (f 1))
            ];
          in
          [
            (two (s.attrsOf (s.uniq sub)) (k: {
              q.k = k;
            }))
            (two (s.attrsOf (s.attrTag { t = option sub; })) (k: {
              q.t.k = k;
            }))
            (two (s.attrsOf (s.functionTo sub)) (k: {
              k = _: { inherit k; };
            }))
            (two (s.attrsOf sub // { merge = loc: defs: (s.attrsOf sub).merge loc defs; }) (k: {
              q.k = k;
            }))
            (two box (k: {
              inherit k;
            }))
          ];
        expected = [
          [
            "refused"
            { q.k = 1; }
          ]
          [
            "refused"
            { q.t.k = 1; }
          ]
          [
            "refused"
            { k.k = 1; }
          ]
          [
            "refused"
            { q.k = 1; }
          ]
          [
            "refused"
            { k = 1; }
          ]
        ];
      };
      # the two unions whose freeform value differs from the declared one (README)
      test-union-differences = {
        expr =
          map
            (x: [
              (sites.declared (s.attrsOf (b.elemAt x 0)) { k = b.elemAt x 1; })
              (sites.freeform (s.attrsOf (b.elemAt x 0)) { k = b.elemAt x 1; })
            ])
            [
              [
                (s.either c (s.coercedTo s.int (x: x + 1) s.int))
                7
              ]
              [
                (s.either (s.coercedTo s.str (_: 7) c) s.str)
                "x"
              ]
            ];
        expected = [
          [
            { k = 8; }
            { k = 7; }
          ]
          [
            { k = "x"; }
            "refused"
          ]
        ];
      };
      # a stock union as the freeform type itself hands on a definition no member takes: a member's `verify` still refuses it
      test-union-as-root = {
        expr =
          map
            (t: [
              (sites.freeform t { k = 7; })
              (sites.freeform t { k = 1; })
            ])
            (
              let
                d = g.defineType (s.attrsOf s.int // { verify = v: if v.k or 0 == 7 then "seven" else null; });
              in
              [
                (s.either d s.str)
                (s.either (s.nullOr d) s.str)
                (s.either (g.either d g.str) s.str)
                (s.nullOr (s.either d s.str))
              ]
            );
        expected =
          map
            (_: [
              "refused"
              { k = 1; }
            ])
            [
              1
              2
              3
              4
            ];
      };
      test-attrListOf = {
        expr = map (v: sites.freeform (s.attrsOf (s.attrListOf c)) { k = [ { a = v; } ]; }) [
          7
          1
        ];
        expected = [
          "refused"
          { k = [ { a = 1; } ]; }
        ];
      };
      test-hand-written-container-is-served = {
        expr = sites.freeform (m.mkOptionType {
          name = "box";
          check = b.isAttrs;
          merge = loc: defs: (s.attrsOf c).merge loc defs;
          nestedTypes.elemType = c;
        }) { k = 7; };
        expected.k = 7;
      };
    };
}
