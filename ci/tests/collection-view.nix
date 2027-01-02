# A COLLECTION ITS ENTRIES CAN READ (`types.collectionOf`, lib/types.nix): `args` is handed the merged collection (`raw`)
# and the collection after `finish` (`finished`), and answers the arguments each entry receives. Every cell runs on
# this library's evaluation and on nixpkgs', or beside a plain `attrsOf` declared the same way.
#
# RED, the change that turns each of these cells:
#   test-a-provider-answering-no-set: laying two providers together before each answer is judged (`joinedOpts`, lib/types.nix)
#     ends in the evaluator's own error, which takes this suite down.
#   test-no-check-is-lost-that-a-plain-container-keeps: rebuilding an entry's container without what its levels state
#     (`handed`, lib/types.nix: `carriedAtDepth`) serves `npNull.verify` where `attrsOf` refuses.
#   test-joins-at-the-walks-limit-keep-the-form-or-refuse: `collections.held` (lib/interface.nix) answering `true` past
#     its fuel, or a join that rebuilds a plain container, gives `LOST`.
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  inherit (genMerge) mkOption;
  t = genMerge.types;
  n = nixpkgsLib.types;
  L = nixpkgsLib;
  engines = {
    gen = ms: (genMerge.evalModuleTree { } ms).config;
    nixpkgs = ms: (L.evalModules { modules = ms; }).config;
  };
  both = f: builtins.mapAttrs (_: f) engines;
  same = v: {
    gen = v;
    nixpkgs = v;
  };
  read =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  int =
    default:
    mkOption {
      type = t.int;
      inherit default;
    };
  any =
    default:
    mkOption {
      type = n.raw;
      inherit default;
    };
  opt = type: { options.rows = mkOption { inherit type; }; };
  rows = {
    config.rows = {
      db.n = 9;
      c = { };
    };
  };
  plus = k: builtins.mapAttrs (_: e: e // { n = e.n + k; });
  siblings = own: { siblings = own; };
  plainEntry = t.submodule { options.n = int 0; };
  other = name: t.submodule { options.${name} = int 7; };
  stock = name: n.submodule { options.${name} = L.mkOption { default = 7; }; };
  reader = t.submodule (
    { siblings, ... }:
    {
      options.n = int 0;
      options.raw = int siblings.raw.db.n;
      options.finished = int siblings.finished.db.n;
    }
  );
  form = t.collectionOf {
    args = siblings;
    finish = plus 100;
  } reader;
  c = r: { inherit (r.c) n raw finished; } // (if r.c ? w then { inherit (r.c) w; } else { });
  seen = {
    n = 100;
    raw = 9;
    finished = 109;
  };
  joined = seen // {
    w = 7;
  };
  declared = ev: ts: (ev ([ rows ] ++ map opt ts)).rows;

  # the ways an author states a check over a type
  checks = bad: ty: {
    addCheck = n.addCheck ty bad;
    check = ty // {
      check = bad;
    };
    pair = ty // {
      check = bad;
      _checkWitness = bad;
    };
    verify = ty // {
      verify = v: if bad v then null else "refused";
    };
  };
  around = {
    bare = x: x;
    npNull = n.nullOr;
    npNull2 = x: n.nullOr (n.nullOr x);
    genNull = t.nullOr;
    genNpNull = x: t.nullOr (n.nullOr x);
    npUnique = n.unique { message = "once"; };
  };
  # every way of stating a check, at every place, in a container built by `f`
  checked =
    f: judge: ev:
    L.concatMapAttrs (
      w: wrap:
      L.concatMapAttrs (
        k: _:
        let
          entry = wrap (checks (v: judge (!(v ? n))) plainEntry).${k};
          otherEntry = wrap (checks (v: judge (!(v ? n))) (other "w")).${k};
          whole = (checks (v: judge (!(v ? db))) (f (wrap plainEntry))).${k};
          at = ts: read (declared ev ts).db.n;
        in
        {
          "${w}.${k}" = {
            alone = at [ (f entry) ];
            first = at [
              (f entry)
              (t.attrsOf (wrap (other "w")))
            ];
            last = at [
              (t.attrsOf (wrap (other "w")))
              (f entry)
            ];
            partner = at [
              (f (wrap plainEntry))
              (t.attrsOf otherEntry)
            ];
            whole = at [ whole ];
            under = at [ (n.nullOr (f entry)) ];
            freeform =
              read
                (ev [
                  {
                    config._module.freeformType = f entry;
                  }
                  { config = rows.config.rows; }
                ]).db.n;
            default =
              read
                (ev [
                  {
                    options.rows = mkOption {
                      type = f entry;
                      default = rows.config.rows;
                    };
                  }
                ]).rows.db.n;
          };
        }
      ) (checks (_: true) plainEntry)
    ) around;
  coll = t.collectionOf {
    args = siblings;
    finish = r: r;
  };

  # `k` containers around one declaration and `k` around the other
  deep =
    k: f: x:
    if k == 0 then x else f (deep (k - 1) f x);
  deepRead =
    ev: k: fs: ts:
    let
      r =
        (ev (
          [
            {
              config.rows = deep k (a: { inherit a; }) {
                db.n = 9;
                c = { };
              };
            }
          ]
          ++ L.imap0 (i: ty: opt (deep k (builtins.elemAt fs i) ty)) ts
        )).rows;
      x = deep k (v: v.a) r;
      got = builtins.tryEval (builtins.deepSeq x.c.n x);
    in
    if !got.success then
      "REFUSED"
    else if x ? fin && x.c.seen == 9 && x.c.w == 7 then
      "whole"
    else
      "LOST";
  deepForm =
    t.collectionOf
      {
        args = siblings;
        finish = r: r // { fin = true; };
      }
      (
        t.submodule (
          { siblings, ... }:
          {
            options.n = int 0;
            options.seen = any siblings.raw.db.n;
          }
        )
      );
in
{
  flake.tests.collection-view = {
    test-an-entry-reads-the-collection-and-the-finished-one = {
      expr = both (ev: c (declared ev [ form ]));
      expected = same seen;
    };
    # `finished` is the collection before the option's own `apply`: an entry never sees what `apply` makes
    test-an-entry-never-sees-the-options-apply = {
      expr = both (
        ev:
        c
          (ev [
            rows
            {
              options.rows = mkOption {
                type = form;
                apply = plus 1000;
              };
            }
          ]).rows
      );
      expected = same (seen // { n = 1100; });
    };
    test-a-collection-in-a-collection-hands-its-own = {
      expr = both (
        ev:
        builtins.mapAttrs (_: p: p.c.raw)
          (ev [
            {
              options.rows = mkOption { type = t.collectionOf { args = own: { outer = own; }; } form; };
              config.rows = {
                one = {
                  db.n = 1;
                  c = { };
                };
                two = {
                  db.n = 2;
                  c = { };
                };
              };
            }
          ]).rows
      );
      expected = same {
        one = 1;
        two = 2;
      };
    };
    test-an-empty-collection-is-finished = {
      expr = both (
        ev:
        (ev [
          {
            options.rows = mkOption {
              type = t.collectionOf {
                args = siblings;
                finish = r: r // { added = 1; };
              } reader;
            };
          }
        ]).rows
      );
      expected = same { added = 1; };
    };

    # two declarations: both arguments and the one `finish` are kept, whichever comes first
    test-a-join-with-a-plain-container-keeps-the-form = {
      expr = both (ev: {
        first = c (
          declared ev [
            form
            (t.attrsOf (other "w"))
          ]
        );
        last = c (
          declared ev [
            (t.attrsOf (other "w"))
            form
          ]
        );
        stockFirst = c (
          declared ev [
            (n.attrsOf (stock "w"))
            form
          ]
        );
      });
      expected = same {
        first = joined;
        last = joined;
        stockFirst = joined;
      };
    };
    # nixpkgs' evaluation joins by the last declaration, and nixpkgs' own container has no place for `finish`: refused
    test-a-stock-container-declared-last = {
      expr = both (
        ev:
        let
          r = read (
            c (
              declared ev [
                form
                (n.attrsOf (stock "w"))
              ]
            )
          );
        in
        r
      );
      expected = {
        gen = joined;
        nixpkgs = "REFUSED";
      };
    };
    test-two-collections-give-both-arguments = {
      expr = both (
        ev:
        map
          (
            ts:
            let
              r = (declared ev ts).c;
            in
            [
              r.raw
              r.b
            ]
          )
          (
            let
              second = t.collectionOf { args = own: { others = own; }; } (
                t.submodule (
                  { others, ... }:
                  {
                    options.b = int others.raw.db.n;
                  }
                )
              );
            in
            [
              [
                form
                second
              ]
              [
                second
                form
              ]
            ]
          )
      );
      expected = same [
        [
          9
          9
        ]
        [
          9
          9
        ]
      ];
    };
    test-two-finishes-and-one-name-twice-are-refused = {
      expr = both (
        ev:
        map (ts: read (declared ev ts).c.n) [
          [
            form
            (t.collectionOf {
              args = _: { };
              finish = r: r;
            } (other "w"))
          ]
          [
            form
            (t.collectionOf { args = _: { siblings = 1; }; } (other "w"))
          ]
          [
            (t.collectionOf { args = _: { siblings = 1; }; } (other "w"))
            form
          ]
        ]
      );
      expected = same [
        "REFUSED"
        "REFUSED"
        "REFUSED"
      ];
    };

    # each provider's answer is judged before two are laid together, whichever is declared first
    test-a-provider-answering-no-set = {
      expr = both (
        ev:
        map
          (
            bad:
            let
              b = t.collectionOf { args = _: bad; } (other "w");
            in
            map (ts: read (declared ev ts).db.n) [
              [ b ]
              [
                form
                b
              ]
              [
                b
                form
              ]
              [
                b
                form
                (t.collectionOf { args = _: { z = 1; }; } (other "z"))
              ]
              [
                (n.nullOr b)
                (n.nullOr form)
              ]
            ]
          )
          [
            3
            null
            "s"
            [ ]
            (x: x)
          ]
      );
      expected = same (builtins.genList (_: builtins.genList (_: "REFUSED") 5) 5);
    };
    # control: an argument's own value stays unread until an entry reads it
    test-an-unread-argument-is-not-forced = {
      expr = both (
        ev:
        map (ts: (declared ev ts).c.raw) (
          let
            b = t.collectionOf { args = _: { z = throw "read"; }; } (other "w");
          in
          [
            [
              form
              b
            ]
            [
              b
              form
            ]
          ]
        )
      );
      expected = same [
        9
        9
      ];
    };
    test-malformed-collections-are-refused = {
      expr =
        let
          at = given: read (declared engines.gen [ (t.collectionOf given plainEntry) ]).c.n;
          args = args: at { inherit args; };
        in
        {
          supplied =
            map
              (
                a:
                args (_: {
                  ${a} = 1;
                })
              )
              [
                "config"
                "options"
                "lib"
                "name"
                "specialArgs"
                "_class"
                "_prefix"
              ];
          noArgs = at { };
          unknown = at {
            args = siblings;
            finsh = r: r;
          };
          argsNoFunction = args { };
          finishNoFunction = at {
            args = siblings;
            finish = 3;
          };
          entryNoSubmodule =
            read
              (declared engines.gen [
                (t.collectionOf { args = siblings; } t.int)
              ]).c;
          finishedUnstated =
            read
              (declared engines.gen [
                (t.collectionOf { args = own: { siblings = own; }; } reader)
              ]).c.finished;
          patterns = {
            onlyRaw = args ({ raw }: { s = raw; });
            third = args (
              {
                raw,
                finished,
                x,
              }:
              {
                s = x;
              }
            );
            both = args ({ raw, finished }: { s = raw; });
            optional = args (
              {
                raw ? 1,
                finished ? 2,
                x ? 3,
              }:
              {
                s = x;
              }
            );
            ellipsis = args ({ raw, ... }: { s = raw; });
          };
        };
      expected = {
        supplied = builtins.genList (_: "REFUSED") 7;
        noArgs = "REFUSED";
        unknown = "REFUSED";
        argsNoFunction = "REFUSED";
        finishNoFunction = "REFUSED";
        entryNoSubmodule = "REFUSED";
        finishedUnstated = "REFUSED";
        patterns = {
          onlyRaw = "REFUSED";
          third = "REFUSED";
          both = 0;
          optional = 0;
          ellipsis = 0;
        };
      };
    };

    # A check an author states on an entry, on a container of one, on another declaration or on the whole is kept
    # wherever a plain `attrsOf` keeps it: the two sets of readings are one.
    test-no-check-is-lost-that-a-plain-container-keeps = {
      expr = both (ev: checked coll (x: x) ev);
      expected = both (ev: checked t.attrsOf (x: x) ev);
    };
    # control: with checks that admit, every one of those programs is served, by both containers
    test-the-programs-above-are-served-by-an-admitting-check = {
      expr = both (
        ev:
        L.unique (
          builtins.concatMap builtins.attrValues (
            builtins.attrValues (checked coll (_: true) ev)
            ++ builtins.attrValues (checked t.attrsOf (_: true) ev)
          )
        )
      );
      expected = same [ 9 ];
    };
    # and the check is refused in every one of them in this library's evaluation. Not asked of `pair`, a check stated with its
    # own witness: on Lix the join of two plain `attrsOf` loses it, an open fault of that join and not of the collection, which
    # the cell above holds to the plain container's answer.
    test-the-programs-above-are-refused-here = {
      expr = L.unique (
        builtins.concatMap builtins.attrValues (
          builtins.attrValues (
            L.filterAttrs (k: _: !(L.hasSuffix ".pair" k)) (checked t.attrsOf (x: x) engines.gen)
          )
        )
      );
      expected = [ "REFUSED" ];
    };

    # 30 containers deep a pair still joins, as two plain containers do, and one deeper it is refused, as they are
    # (`importedTypeWalkFuel`): never served without `finish` or the arguments
    test-joins-at-the-walks-limit-keep-the-form-or-refuse = {
      expr = L.genAttrs [ "30" "31" ] (
        k:
        map
          (
            fs:
            map (deepRead engines.gen (builtins.fromJSON k) fs) [
              [
                deepForm
                (n.attrsOf (stock "w"))
              ]
              [
                (n.attrsOf (stock "w"))
                deepForm
              ]
            ]
          )
          [
            [
              n.attrsOf
              n.attrsOf
            ]
            [
              t.attrsOf
              t.attrsOf
            ]
            [
              t.attrsOf
              n.attrsOf
            ]
            [
              n.attrsOf
              t.attrsOf
            ]
          ]
      );
      expected = {
        "30" = builtins.genList (_: [
          "whole"
          "whole"
        ]) 4;
        "31" = builtins.genList (_: [
          "REFUSED"
          "REFUSED"
        ]) 4;
      };
    };
  };
}
