# A UNION'S CHOICE TRAVELS (`lib/types.nix`): a union holding a union is handed the choice made below it and folds the
# member it ends at. Each cell reads a chain where handing the wrong thing up would serve another value, skip what a
# record states for itself, or ask a member nothing asked. The cost is on the process plane (`union-choice`).
#   copies      a member union that was refined (`addCheck`, `verify`) or whose membership, judgement or fold was
#               rewritten by `//` is asked, and folded, as it states, however many unions hold it
#   later       a member that admits a definition and refuses it whole leaves it to a later member, across layers
#   unread      a member after the selected one, or a definition's own content, is not asked
#   order       several definitions are asked one by one before a member is asked of them whole
{
  genMerge,
  evalRequest,
  nixpkgsLib,
  ...
}:
let
  t = genMerge.types;
  np = nixpkgsLib;
  read =
    type: values:
    (evalRequest {
      modules = [
        { options.o = genMerge.mkOption { inherit type; }; }
      ]
      ++ map (o: { inherit o; }) values;
    }).config.o;
  stock =
    type: values:
    (np.evalModules {
      modules = [ { options.o = np.mkOption { inherit type; }; } ] ++ map (o: { config.o = o; }) values;
    }).config.o;
  answer =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  # `type`, held by three more unions, on either side
  held = type: t.either (t.either (t.either type t.bool) t.path) t.float;
  heldRight = type: t.either t.float (t.either t.path (t.either t.bool type));
  inner = t.either t.int t.str;
  both = type: values: [
    (answer (read (held type) values))
    (answer (read (heldRight type) values))
    (answer (stock (held type) values))
  ];
  thrice = v: [
    v
    v
    v
  ];
  leaf =
    name: check: headError:
    np.types.mkOptionType {
      inherit name;
      check = {
        __functor = _: check;
        isV2MergeCoherent = true;
      };
      merge = {
        __functor =
          self: loc: defs:
          (self.v2 { inherit loc defs; }).value;
        v2 =
          { defs, ... }:
          {
            headError = headError defs;
            value = name;
            valueMeta = { };
          };
      };
    };
  whole = leaf "whole" builtins.isInt (_: {
    message = "refuses them whole";
  });
  takes = leaf "takes" builtins.isInt (_: null);
  asked = leaf "asked" (_: throw "asked") (_: throw "judged");
  # defined `"s"` then `1`, folded `1` then `"s"`
  values = [
    "s"
    1
  ];
  noText = v: if builtins.isString v then throw "asked" else false;
  # a member admitting integers whose judgement is `error`, and a union that holds it before one taking anything
  aborts =
    error:
    let
      member = leaf "aborts" builtins.isInt (_: error);
      refusesAll = leaf "refuses" (_: true) (_: {
        message = "refuses them whole";
      });
      any = leaf "any" (_: true) (_: null);
      types =
        l:
        let
          first = m: [
            (l.oneOf [
              m
              l.str
              any
            ])
            (l.oneOf [
              refusesAll
              m
              any
            ])
            (l.either (l.nullOr (l.either refusesAll m)) any)
          ];
        in
        {
          bare = first member;
          nested = first (l.nullOr member);
        };
      # native and stock answers over each type, one definition or two
      over =
        kind: definitions:
        map (
          v:
          builtins.genList (
            i:
            map answer [
              (read (builtins.elemAt (types t).${kind} i) v)
              (stock (builtins.elemAt (types np.types).${kind} i) v)
            ]
          ) 3
        ) definitions;
    in
    {
      bareOne = over "bare" [ [ 1 ] ];
      bareTwo = over "bare" [ values ];
      nested = over "nested" [
        [ 1 ]
        values
      ];
    };
  every = v: builtins.all (builtins.all (builtins.all (x: x == v)));
  any = leaf "any" (_: true) (_: null);
  judging = leaf "judging" builtins.isInt (_: throw "judged");
  refold = slots: inner // { mergeDefs = inner.mergeDefs // slots; };
in
{
  flake.tests.union-choice = {
    test-copy-refined-by-addCheck = {
      expr = map (both (np.types.addCheck inner (v: v != 1))) [
        [ 1 ]
        [ 2 ]
      ];
      expected = [
        (thrice "refused")
        (thrice 2)
      ];
    };
    test-copy-refined-by-verify = {
      expr = map (both (inner // { verify = v: if v == 1 then "no ones" else null; })) [
        [ 1 ]
        [ 2 ]
      ];
      expected = [
        (thrice "refused")
        (thrice 2)
      ];
    };
    test-copy-with-its-own-membership = {
      expr = map (v: answer (read (held (inner // { admits = x: x == 2; })) [ v ])) [
        1
        2
      ];
      expected = [
        "refused"
        2
      ];
    };
    test-copy-with-its-own-judgement = {
      expr = both (refold { headJudge = _: _: "never"; }) [ 1 ];
      expected = thrice "refused";
    };
    test-copy-with-its-own-fold = {
      expr = both (refold {
        __functor =
          _: _: _:
          "folded";
        threaded =
          _: _: _:
          "folded";
      }) [ 1 ];
      expected = thrice "folded";
    };
    # a door completes the record it is handed, an edited fold with it, so the door's word is no proof of whose fold it is
    test-copy-with-its-own-judgement-or-fold-through-a-door = {
      expr =
        map
          (door: [
            (answer (
              read (held (
                door (refold {
                  headJudge = _: _: "never";
                })
              )) [ 1 ]
            ))
            (answer (
              read (held (
                door (refold {
                  __functor =
                    _: _: _:
                    "folded";
                  threaded =
                    _: _: _:
                    "folded";
                })
              )) [ 1 ]
            ))
          ])
          [
            t.defineType
            (genMerge.deriveType { } "derived")
          ];
      expected = [
        [
          "refused"
          "folded"
        ]
        [
          "refused"
          "folded"
        ]
      ];
    };
    # a check is read of a value the copy's members admit, and of no other
    test-unread-check-of-a-copy-that-admits-nothing = {
      expr = [
        (read (t.either (t.either (t.either t.path (
          inner // { check = throw "unread"; }
        )) t.bool) t.float) [ true ])
        (read (t.either (t.either t.bool (inner // { check = throw "unread"; })) t.float) [ 1.5 ])
      ];
      expected = [
        true
        1.5
      ];
    };
    # `whole` admits the definition and refuses it: the member after it takes it, one union or three further out
    test-later-member-takes-what-one-refuses-whole = {
      expr = map (type: answer (read type [ 1 ])) [
        (t.oneOf [
          whole
          takes
          t.str
        ])
        (t.oneOf [
          whole
          t.str
          t.bool
          takes
        ])
        (held (t.either t.str (t.either whole takes)))
        (held whole)
      ];
      expected = [
        "takes"
        "takes"
        "takes"
        "refused"
      ];
    };
    test-unread-later-members = {
      expr = [
        (read (t.oneOf [
          t.int
          asked
          asked
          asked
        ]) [ 1 ])
        (read (t.either (t.either t.str (t.either t.int asked)) asked) [ 1 ])
        (read
          (t.oneOf [
            t.int
            asked
            asked
          ])
          [
            1
            1
          ]
        )
      ];
      expected = [
        1
        1
        1
      ];
    };
    test-unread-content-of-the-selected-member = {
      expr =
        (read (held (t.lazyAttrsOf t.int)) [
          {
            a = 1;
            b = throw "unread";
          }
        ]).a;
      expected = 1;
    };
    # the second definition fits no member of the inner union, so the member that throws on the first is never asked it
    test-order-each-definition-before-the-set = {
      expr = answer (
        read (t.oneOf [
          t.int
          (leaf "text" (v: if builtins.isInt v then throw "asked" else false) (_: null))
          (leaf "any" (_: true) (_: null))
        ]) values
      );
      expected = "any";
    };
    # a refusal nobody reads is not worded: the inner union refuses the set and the member after it takes it, so a
    # check that would throw while the inner refusal lists its rejects is not asked, as in nixpkgs
    test-unread-refusal-is-not-worded =
      let
        type =
          l:
          l.oneOf [
            (leaf "whole" (_: true) (_: {
              message = "refuses them whole";
            }))
            (leaf "text" noText (
              defs: if builtins.all (d: noText d.value) defs then null else { message = "no text"; }
            ))
            (leaf "any" (_: true) (_: null))
          ];
      in
      {
        expr = [
          (answer (read (type t) values))
          (answer (stock (type np.types) values))
        ];
        expected = [
          "any"
          "any"
        ];
      };
    # WHETHER a member refuses and HOW it says so are two questions. A judgement that aborts refuses, as in nixpkgs, one
    # definition or two, also where the member that states it beside its fold (`nullOr`) admits only one of them. (Two
    # definitions over the bare member are served where nixpkgs aborts: gen asks a bare member that admits them not all
    # nothing more.)
    test-abort-in-the-judgement-refuses = {
      expr = builtins.mapAttrs (_: every "refused") {
        inherit (aborts (throw "judgement")) bareOne nested;
      };
      expected = {
        bareOne = true;
        nested = true;
      };
    };
    # A refusal that would only word itself by aborting is passed over, as in nixpkgs.
    test-abort-in-the-wording-is-not-read = {
      expr = builtins.mapAttrs (_: every "any") (aborts {
        message = throw "wording";
      });
      expected = {
        bareOne = true;
        bareTwo = true;
        nested = true;
      };
    };
    # membership is asked of every definition before any judgement: a copy that admits one definition of two is not judged,
    # nor is the first member of a union the engine re-homes
    test-unread-judgement-of-a-member-that-admits-less = {
      expr =
        let
          e = np.types.either;
          tree = t.submodule { options.x = genMerge.mkOption { type = t.int; }; };
          native = t.either (t.either (t.either (t.either (refold {
            headJudge = throw "unread";
          }) t.bool) t.path) any) t.float;
          rehomed = e (np.types.addCheck (e (e judging judging) tree) (_: false)) any;
        in
        [
          (read native [
            { }
            1
          ])
          (read rehomed [
            1
            1
          ])
        ];
      expected = [
        "any"
        "any"
      ];
    };
    # a copy that answers for itself is not looked past: a slot below it that nothing reads is not forced
    test-unread-slot-below-a-copy-that-judges-for-itself = {
      expr =
        let
          below = t.either (refold { headJudge = throw "unread"; }) t.bool;
          copy = below // {
            mergeDefs = below.mergeDefs // {
              headJudge = _: _: null;
              __functor =
                _: _: _:
                "folded";
              threaded =
                _: _: _:
                "folded";
            };
          };
        in
        read (held copy) [ 1 ];
      expected = "folded";
    };
    test-null-beside-a-value = {
      expr = both (t.nullOr t.int) [
        null
        1
      ];
      expected = thrice "refused";
    };
    # the key walk ends at the same member: a nested tree selected below three unions
    test-nested-tree-selected-below = {
      expr =
        let
          tree = t.submodule { options.x = genMerge.mkOption { type = t.int; }; };
        in
        [
          (read (held (t.attrsOf tree)) [
            { a.x = 1; }
            { b.x = 2; }
          ])
          (read (t.attrsOf (heldRight tree)) [ { k.x = 1; } ])
        ];
      expected = [
        {
          a.x = 1;
          b.x = 2;
        }
        { k.x = 1; }
      ];
    };
  };
}
