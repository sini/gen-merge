# AN AUTHOR'S CHECK BETWEEN UNIONS (`lib/types.nix`): nixpkgs' `addCheck` over a union adds to that union's own check, so
# a union holding the copy asks the copy's members, then what the author added, and folds the member the walk ended at.
# Each cell reads a chain where asking the wrong thing, or nothing, would serve another value, skip a check or ask a
# predicate nothing asked. Every row is gen's answer beside nixpkgs'. The cost is on the process plane (`checked-union`).
#   added       what the author added decides, at every depth, on either side, however often it was added
#   order       it is asked of a value its base admits and of no other, before any member is judged
#   unread      a member or a check past the selected one is not asked
#   stated      a check a copy states in place of its record's own is enforced, marked coherent or not
#   text        a refusal names every leaf below the checks, and the copy whose added check rejects
{ genMerge, nixpkgsLib, ... }:
let
  g = genMerge.types;
  s = nixpkgsLib.types;
  ck = s.addCheck;
  yes = _: true;
  notOne = v: v != 1;
  answer =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  run = modules: (genMerge.evalModuleTree { } modules).config;
  stock = modules: (nixpkgsLib.evalModules { inherit modules; }).config;
  # `type`, over gen's constructors and nixpkgs', defined `values`: gen's engine, nixpkgs' over gen's type, all nixpkgs
  reads =
    type: values:
    let
      at = t: mk: [ { options.o = mk { type = type t; }; } ] ++ map (o: { config.o = o; }) values;
    in
    map answer [
      (run (at g genMerge.mkOption)).o
      (stock (at g genMerge.mkOption)).o
      (stock (at s nixpkgsLib.mkOption)).o
    ];
  thrice = v: [
    v
    v
    v
  ];
  # `n` unions, each holding the one below under `check`, beside `str`, on the left or the right
  chain =
    check: n: below: t:
    builtins.foldl' (x: _: t.either (ck x check) t.str) (below t) (builtins.genList (i: i) n);
  chainRight =
    check: n: below: t:
    builtins.foldl' (x: _: t.either t.str (ck x check)) (below t) (builtins.genList (i: i) n);
  base = t: t.either t.int t.bool;
  leaf =
    name: check: headError:
    s.mkOptionType {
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
  any = leaf "any" yes (_: null);
  whole = leaf "whole" builtins.isInt (_: {
    message = "refuses them whole";
  });
  judging = leaf "judging" builtins.isInt (_: throw "judged");
  text =
    type: values:
    type.mergeDefs.headJudge [ "o" ] (
      map (value: {
        file = "f";
        inherit value;
      }) values
    );
in
{
  flake.tests.checked-union = {
    test-added-check-that-holds = {
      expr =
        map (type: reads type [ 1 ]) [
          (chain yes 5 base)
          (chainRight yes 5 base)
          (t: ck (chain yes 3 base t) yes)
          (t: t.either (ck (ck (base t) yes) yes) t.str)
        ]
        ++ [ (reads (chain yes 3 base) [ "s" ]) ];
      expected = [
        (thrice 1)
        (thrice 1)
        (thrice 1)
        (thrice 1)
        (thrice "s")
      ];
    };
    # the check that rejects is the innermost, the outermost, one between, the first or the second of two
    test-added-check-that-rejects = {
      expr = map (type: reads (t: t.either (type t) any) [ 1 ]) [
        (t: chain yes 4 (t: t.either (ck (base t) notOne) t.str) t)
        (t: t.either (ck (chain yes 4 base t) notOne) t.str)
        (t: chain yes 2 (t: t.either (ck (chain yes 2 base t) notOne) t.str) t)
        (t: chainRight yes 2 (t: t.either t.str (ck (chainRight yes 2 base t) notOne)) t)
        (t: t.either (ck (ck (base t) notOne) yes) t.str)
        (t: t.either (ck (ck (base t) yes) notOne) t.str)
      ];
      expected = builtins.genList (_: thrice "any") 6;
    };
    test-added-check-over-a-nullable-a-coercion-a-submodule-and-a-container = {
      expr =
        let
          tree =
            t:
            t.submodule {
              options.x = (if t ? partialAttrsOf then genMerge else nixpkgsLib).mkOption { type = t.int; };
            };
        in
        [
          (reads (chain yes 3 (t: t.nullOr t.int)) [ null ])
          (reads (t: t.either (ck (t.nullOr (base t)) (v: v != null)) any) [ null ])
          (reads (t: t.nullOr (chain notOne 2 base t)) [ 1 ])
          (reads (chain yes 2 (t: t.either (s.coercedTo s.int toString s.str) t.bool)) [ 1 ])
          (reads (chain (v: v != { x = 1; }) 2 tree) [ { x = 1; } ])
          (reads (chain yes 2 tree) [
            (nixpkgsLib.mkDefault { x = 1; })
            { x = 2; }
          ])
          (reads (t: t.attrsOf (chain notOne 2 base t)) [ { a = 2; } ])
          (reads (chain yes 2 (t: t.attrsOf (t.either (ck (base t) notOne) t.str))) [ { a = 1; } ])
        ];
      expected = [
        (thrice null)
        (thrice "any")
        (thrice "refused")
        (thrice "1")
        (thrice "refused")
        (thrice { x = 2; })
        (thrice { a = 2; })
        (thrice "refused")
      ];
    };
    test-added-check-over-several-definitions = {
      expr = map (values: reads (t: t.either (chain notOne 3 base t) any) values) [
        [
          2
          2
        ]
        [
          1
          2
        ]
        [
          (nixpkgsLib.mkForce 2)
          1
        ]
        [
          (nixpkgsLib.mkDefault 1)
          2
        ]
        [
          (nixpkgsLib.mkIf false 1)
          2
        ]
        [
          2
          "s"
        ]
      ];
      expected = [
        (thrice 2)
        (thrice "any")
        (thrice 2)
        (thrice 2)
        (thrice 2)
        (thrice "any")
      ];
    };
    test-added-check-that-reads-a-sibling = {
      expr =
        let
          limited =
            mk: t: evaluate:
            map
              (
                o:
                answer
                  (evaluate [
                    (
                      { config, ... }:
                      {
                        options.max = mk {
                          type = t.int;
                          default = 3;
                        };
                        options.o = mk { type = t.either (t.either (ck (base t) (v: v <= config.max)) t.str) t.bool; };
                      }
                    )
                    { inherit o; }
                  ]).o
              )
              [
                3
                4
              ];
        in
        [
          (limited genMerge.mkOption g run)
          (limited nixpkgsLib.mkOption s stock)
        ];
      expected = [
        [
          3
          "refused"
        ]
        [
          3
          "refused"
        ]
      ];
    };
    # a check that throws refuses; one whose base rejects the value, or whose own first addition does, is not asked
    test-order-the-base-then-what-was-added = {
      expr =
        let
          no = v: if builtins.isInt v then throw "asked" else true;
        in
        [
          (reads (t: t.either (t.either (ck (base t) no) t.str) any) [ 1 ])
          (reads (t: t.either (t.either (ck (t.either t.str t.bool) no) t.path) any) [ 1 ])
          (reads (t: t.either (t.either (ck (ck (base t) notOne) no) t.str) any) [ 1 ])
        ];
      expected = [
        (thrice "refused")
        (thrice "any")
        (thrice "any")
      ];
    };
    # the member below is judged only once every check above it holds; gen asks the check first, nixpkgs the judgement
    test-order-what-was-added-then-the-judgement = {
      expr =
        map (check: reads (t: t.either (t.either (ck (t.either judging t.bool) check) t.str) any) [ 1 ])
          [
            yes
            notOne
          ];
      expected = [
        (thrice "refused")
        [
          "any"
          "any"
          "refused"
        ]
      ];
    };
    test-unread-past-the-selected-member = {
      expr =
        let
          asked = _: throw "asked";
        in
        reads (
          t: t.either (t.either (ck (base t) yes) (ck (t.either t.int t.str) asked)) (ck (base t) asked)
        ) [ 1 ];
      expected = thrice 1;
    };
    # a member that admits the value and refuses it whole, below the checks, leaves it to a later one
    test-later-member-takes-what-one-below-the-checks-refuses = {
      expr = map (type: reads type [ 1 ]) [
        (t: t.either (chain yes 3 (_: whole) t) t.int)
        (t: chain yes 2 (t: t.either whole t.int) t)
        (chain yes 2 (_: whole))
      ];
      expected = [
        (thrice 1)
        (thrice 1)
        (thrice "refused")
      ];
    };
    # a check stated in place of the record's own, alone or under an added one: no merge states it, so nixpkgs' coherent
    # mark drops it, and gen asks it
    test-stated-check-in-place-of-the-record-s-own = {
      expr =
        let
          coherent =
            check: u:
            u
            // {
              check = {
                __functor = _: check;
                isV2MergeCoherent = true;
              };
            };
          inGen =
            type:
            answer
              (run [
                { options.o = genMerge.mkOption { type = g.either (g.either type g.str) any; }; }
                { o = 1; }
              ]).o;
        in
        map inGen [
          (coherent notOne (base g))
          (ck (coherent notOne (base g)) yes)
          (coherent notOne (g.either (base g) g.str))
          (ck (g.defineType (ck (g.either (base g) g.str) notOne)) yes)
          (coherent yes (base g))
          (base g // { check = notOne; })
        ];
      expected = [
        "any"
        "any"
        "any"
        "any"
        1
        "any"
      ];
    };
    test-published-check-asks-what-was-added = {
      expr =
        let
          type = t: t.either (chain notOne 2 base t) t.path;
        in
        map
          (v: [
            ((type g).check v)
            ((type s).check v)
          ])
          [
            1
            2
            "s"
            1.5
          ];
      expected = [
        [
          false
          false
        ]
        [
          true
          true
        ]
        [
          true
          true
        ]
        [
          false
          false
        ]
      ];
    };
    test-text-names-the-leaves-and-the-copy-that-rejects = {
      expr = [
        (text (chain yes 2 base g) [ 1.5 ])
        (text (chain yes 2 (t: t.either (ck (base t) notOne) t.path) g) [ 1 ])
        (text (chain yes 1 base g) [
          1
          "s"
        ])
        (text (chain yes 3 base g) [ 1 ])
      ];
      expected = [
        "`int' rejects f; `bool' rejects f; `string' rejects f; `string' rejects f"
        "`either' rejects f; `path' rejects f; `string' rejects f; `string' rejects f"
        "`int' rejects f; `bool' rejects f, f; `string' rejects f"
        null
      ];
    };
  };
}
