{ genMerge, nixpkgsLib, ... }:
let
  g = genMerge.types;
  t = nixpkgsLib.types;
  inherit (nixpkgsLib)
    mkOption
    mkDefault
    mkForce
    mkIf
    ;
  inherit (builtins)
    attrNames
    deepSeq
    mapAttrs
    tryEval
    ;

  intExceptSeven = g.int // {
    verify = n: if n == 7 then "seven" else null;
  };
  whole = t.attrsOf t.int // {
    verify = set: if (set.q or 0) == 7 then "seven" else null;
  };
  stock = freeformType: t.submodule { inherit freeformType; };
  evaluate =
    type: definitions:
    genMerge.evalModuleTree { } (
      [ { options.o = mkOption { inherit type; }; } ] ++ map (o: { inherit o; }) definitions
    );
  option = type: definitions: (evaluate type definitions).config.o;
  free = type: option (stock type);
  read =
    value:
    let
      result = tryEval (deepSeq value value);
    in
    if result.success then result.value else "refused";
  pair =
    f:
    map (n: read (f n)) [
      7
      1
    ];

  shapes = {
    attrsOf = n: (free (t.attrsOf intExceptSeven) [ { q = n; } ]).q;
    lazyAttrsOf = n: (free (t.lazyAttrsOf intExceptSeven) [ { q = n; } ]).q;
    listOf = n: builtins.head (free (t.attrsOf (t.listOf intExceptSeven)) [ { q = [ n ]; } ]).q;
    nonEmptyListOf =
      n: builtins.head (free (t.attrsOf (t.nonEmptyListOf intExceptSeven)) [ { q = [ n ]; } ]).q;
    nullOr = n: (free (t.attrsOf (t.nullOr intExceptSeven)) [ { q = n; } ]).q;
    nestedAttrsOf = n: (free (t.attrsOf (t.attrsOf intExceptSeven)) [ { q.k = n; } ]).q.k;
    uniq = n: (free (t.attrsOf (t.uniq intExceptSeven)) [ { q = n; } ]).q;
    coercedTo =
      n:
      (free (t.attrsOf (t.coercedTo t.str builtins.stringLength intExceptSeven)) [
        { q = if n == 7 then "aaaaaaa" else "a"; }
      ]).q;
    functionTo = n: (free (t.attrsOf (t.functionTo intExceptSeven)) [ { q = _: n; } ]).q null;
    attrTag =
      n: (free (t.attrsOf (t.attrTag { k = mkOption { type = intExceptSeven; }; })) [ { q.k = n; } ]).q.k;
    attrListOf =
      n: (builtins.head (free (t.attrsOf (t.attrListOf intExceptSeven)) [ { q = [ { k = n; } ]; } ]).q).k;
    addCheck = n: (free (t.addCheck (t.attrsOf intExceptSeven) (_: true)) [ { q = n; } ]).q;
  };

  attrs = t.attrsOf intExceptSeven;
  refinedStock = stock attrs;
  wholeAt = type: n: (free type [ { q = n; } ]).q;
  wholeWrapper = wrap: pair (wholeAt (wrap whole));
  sub = type: t.submodule { options.k = mkOption { inherit type; }; };
  elementUnion = type: n: (free (t.attrsOf (t.either type t.str)) [ { q = n; } ]).q;
  mapUnion = type: n: (free (t.either (t.attrsOf type) t.int) [ { q = n; } ]).q;
  elementSubmodule = type: n: (free (t.attrsOf (sub type)) [ { q.k = n; } ]).q.k;
  limit = f: {
    copy = pair (f intExceptSeven);
    defined = pair (f (g.defineType intExceptSeven));
  };

  unreadType =
    type:
    (option (t.submodule {
      freeformType = attrs;
      options.x = mkOption { inherit type; };
    }) [ { q = 1; } ]).q;
  recursiveNeighbour =
    grouped:
    let
      o =
        (genMerge.evalModuleTree { } [
          ({ config, ... }: {
            options.o = mkOption {
              type = t.submodule {
                freeformType = if grouped then t.attrsOf attrs else attrs;
                options =
                  nixpkgsLib.setAttrByPath
                    (
                      if grouped then
                        [
                          "g"
                          "x"
                        ]
                      else
                        [ "x" ]
                    )
                    (mkOption {
                      type = if (if grouped then config.o.g.q else config.o.q) > 3 then t.int else t.str;
                    });
              };
            };
            config.o =
              if grouped then
                {
                  g = {
                    q = 5;
                    x = 2;
                  };
                }
              else
                {
                  q = 5;
                  x = 2;
                };
          })
        ]).config.o;
    in
    if grouped then o.g.x else o.x;
  grouped = t.submodule {
    freeformType = t.attrsOf attrs;
    options.g.x = mkOption {
      type = intExceptSeven;
      default = 1;
    };
  };
  emptyGroup = t.submodule {
    freeformType = t.attrsOf (
      t.attrsOf t.anything
      // {
        verify = v: if v ? h then "empty group in freeform" else null;
      }
    );
    options.g.h.x = mkOption {
      type = t.int;
      default = 1;
    };
  };
  wholeSibling =
    (genMerge.evalModuleTree { } [
      ({ config, ... }: {
        options.o = mkOption {
          type = stock (
            t.lazyAttrsOf t.int
            // {
              verify = v: if v.a == 7 then "seven" else null;
            }
          );
        };
        config.o = {
          a = config.o.b + 1;
          b = 1;
        };
      })
    ]).config.o.a;
  recursiveMap = t.attrsOf recursiveMap;
  recursiveNullableMap = t.nullOr (t.attrsOf recursiveNullableMap);
  recursiveMapOfLists = t.attrsOf (t.listOf recursiveMapOfLists);
  recursiveTagMap =
    leaf:
    let
      type = t.attrsOf (
        t.attrTag {
          leaf = mkOption { type = leaf; };
          node = mkOption { inherit type; };
        }
      );
    in
    type;
  recursiveCoercion = t.attrsOf (t.coercedTo t.int (_: { }) recursiveCoercion);
  rightRecursiveUnion = t.either t.int (t.nullOr rightRecursiveUnion);
  nullableRecursiveUnion = t.nullOr (t.either t.int nullableRecursiveUnion);
  recursiveCoercedUnion = t.either t.int (
    t.coercedTo t.str builtins.stringLength recursiveCoercedUnion
  );
  recursiveWrappedUnion = t.either (t.uniq t.int) (t.nullOr recursiveWrappedUnion);
  leftRecursiveWrappedUnion = t.either (t.nullOr leftRecursiveWrappedUnion) (t.uniq t.int);

in
{
  flake.tests.freeform-in-a-stock-submodule = {
    test-the-element-verify-is-asked-after-the-stock-merge = {
      expr = mapAttrs (_: pair) shapes;
      expected = mapAttrs (_: _: [
        "refused"
        1
      ]) shapes;
    };
    test-nixpkgs-does-not-ask-the-verify = {
      expr =
        map
          (
            q:
            (nixpkgsLib.evalModules {
              modules = [
                {
                  options.o = mkOption { type = refinedStock; };
                  config.o = { inherit q; };
                }
              ];
            }).config.o.q
          )
          [
            7
            1
          ];
      expected = [
        7
        1
      ];
    };
    test-the-winning-definition-is-judged = {
      expr = {
        conditional = pair (q: (option refinedStock [ { q = mkIf true q; } ]).q);
        defaults = pair (q: (option refinedStock [ { q = mkDefault q; } ]).q);
        overrides = pair (
          q:
          (option refinedStock [
            { q = mkForce q; }
            { q = 7; }
          ]).q
        );
        ignoredDefault =
          (option refinedStock [
            { q = mkDefault 7; }
            { q = 1; }
          ]).q;
        ignoredConditional =
          (option refinedStock [
            { q = mkIf false 7; }
            { q = 1; }
          ]).q;
      };
      expected = {
        conditional = [
          "refused"
          1
        ];
        defaults = [
          "refused"
          1
        ];
        overrides = [
          "refused"
          1
        ];
        ignoredDefault = 1;
        ignoredConditional = 1;
      };
    };
    test-separate-reads-and-option-groups = {
      expr = {
        names = attrNames (option refinedStock [ { q = 7; } ]);
        undeclared = pair (n: (option grouped [ { g.q = n; } ]).g.q);
        declared = pair (n: (option grouped [ { g.x = n; } ]).g.x);
        empty = (option emptyGroup [ { g.q = 1; } ]).g.q;
        topNeighbour = unreadType ({ }.missing);
        throwingType = unreadType (throw "unread type");
        groupedNeighbour =
          (option (t.submodule {
            freeformType = t.attrsOf attrs;
            options.g.x = mkOption { type = { }.missing; };
          }) [ { g.q = 1; } ]).g.q;
        conflictingTypes =
          (option (t.submoduleWith {
            modules = [
              {
                freeformType = attrs;
                options.x = mkOption { type = t.int; };
              }
              { options.x = mkOption { type = t.str; }; }
            ];
          }) [ { q = 1; } ]).q;
        recursive = recursiveNeighbour false;
        recursiveGroup = recursiveNeighbour true;
        badFreeSibling =
          (free (t.lazyAttrsOf intExceptSeven) [
            {
              q = 1;
              bad = { }.missing;
            }
          ]).q;
      };
      expected = {
        names = [ "q" ];
        undeclared = [
          "refused"
          1
        ];
        declared = [
          "refused"
          1
        ];
        empty = 1;
        topNeighbour = 1;
        throwingType = 1;
        groupedNeighbour = 1;
        conflictingTypes = 1;
        recursive = 2;
        recursiveGroup = 2;
        badFreeSibling = 1;
      };
    };
    test-the-whole-set-verify-is-left-to-defineType = {
      expr = {
        plain = pair (wholeAt whole);
        unique = wholeWrapper t.uniq;
        nullable = wholeWrapper t.nullOr;
        union = wholeWrapper (wrapped: t.either wrapped wrapped);
        defined = pair (wholeAt (g.defineType whole));
        multiple =
          (free whole [
            { q = 7; }
            { other = 1; }
          ]).other;
        conditional = (free whole [ (mkIf true { q = 7; }) ]).q;
        sibling = wholeSibling;
        group =
          (option (t.submodule {
            freeformType = whole;
            options.g.x = mkOption {
              type = t.int;
              default = 1;
            };
          }) [ { q = 7; } ]).q;
        abortingNeighbour =
          (option (t.submodule {
            freeformType = whole;
            options.x = mkOption { type = { }.missing; };
          }) [ { q = 1; } ]).q;
        retainsElements = pair (wholeAt (attrs // { verify = _: "whole set"; }));
      };
      expected = {
        plain = [
          7
          1
        ];
        unique = [
          7
          1
        ];
        nullable = [
          7
          1
        ];
        union = [
          7
          1
        ];
        defined = [
          "refused"
          1
        ];
        multiple = 1;
        conditional = 7;
        sibling = 2;
        group = 7;
        abortingNeighbour = 1;
        retainsElements = [
          "refused"
          1
        ];
      };
    };
    test-a-recursive-freeform-map-follows-its-value = {
      expr = free recursiveMap [ { a.b.c = { }; } ];
      expected.a.b.c = { };
    };
    test-a-recursive-freeform-map-follows-its-value-inside-a-group = {
      expr = option (t.submodule {
        freeformType = recursiveMap;
        options.g.x = mkOption {
          type = t.int;
          default = 1;
        };
      }) [ { g.z.y = { }; } ];
      expected.g = {
        x = 1;
        z.y = { };
      };
    };
    test-a-nullable-recursive-freeform-map-ends-at-null = {
      expr = free recursiveNullableMap [ { a.b = null; } ];
      expected.a.b = null;
    };
    test-a-recursive-freeform-map-of-lists-ends-at-an-empty-set = {
      expr = free recursiveMapOfLists [ { a = [ { } ]; } ];
      expected.a = [ { } ];
    };
    test-a-recursive-freeform-tag-map-follows-the-tag-in-the-value = {
      expr = free (recursiveTagMap t.int) [ { x.node.y.leaf = 1; } ];
      expected.x.node.y.leaf = 1;
    };
    test-a-recursive-freeform-tag-map-refuses-a-rejected-leaf = {
      expr = pair (n: (free (recursiveTagMap intExceptSeven) [ { x.node.y.leaf = n; } ]).x.node.y.leaf);
      expected = [
        "refused"
        1
      ];
    };
    test-a-recursive-freeform-map-follows-the-coerced-value = {
      expr = free recursiveCoercion [ { a.b = 1; } ];
      expected.a.b = { };
    };
    test-a-recursive-freeform-union-reaches-a-plain-member = {
      expr = free (t.attrsOf rightRecursiveUnion) [ { q = 1; } ];
      expected.q = 1;
    };
    test-a-nullable-recursive-freeform-union-reaches-a-plain-member = {
      expr = free (t.attrsOf nullableRecursiveUnion) [ { q = 1; } ];
      expected.q = 1;
    };
    test-a-recursive-freeform-union-keeps-a-coerced-value = {
      expr = free (t.attrsOf recursiveCoercedUnion) [ { q = "abc"; } ];
      expected.q = 3;
    };
    test-a-recursive-freeform-union-can-have-two-wrapped-members = {
      expr = {
        right = (free (t.attrsOf recursiveWrappedUnion) [ { q = 1; } ]).q;
        left = (free (t.attrsOf leftRecursiveWrappedUnion) [ { q = null; } ]).q;
        siblingVerify =
          (free (t.attrsOf (recursiveWrappedUnion // { verify = _: null; })) [ { q = 1; } ]).q;
      };
      expected = {
        right = 1;
        left = null;
        siblingVerify = 1;
      };
    };
    test-an-unresolved-recursive-union-does-not-guess-a-member = {
      expr =
        let
          recursive = t.either intExceptSeven (t.nullOr recursive);
          length = nixpkgsLib.mkOptionType {
            name = "length";
            check = builtins.isString;
            merge = _: defs: builtins.stringLength (builtins.head defs).value;
          };
        in
        {
          recursive = pair (wholeAt (t.attrsOf recursive));
          length = (free (t.attrsOf (t.either intExceptSeven length)) [ { q = "aaaaaaa"; } ]).q;
        };
      expected = {
        recursive = [
          7
          1
        ];
        length = 7;
      };
    };
    test-union-refusal-needs-a-finite-proof-from-each-member = {
      expr =
        let
          plain = t.nullOr plain;
          verified = t.nullOr verified // {
            verify = _: "unread wrapper";
          };
          length = t.coercedTo t.str builtins.stringLength intExceptSeven;
          standalone = t.nullOr t.int // {
            verify = n: if n == 7 then "seven" else null;
          };
        in
        {
          plain = pair (wholeAt (t.attrsOf (t.either (t.uniq t.int) plain)));
          verified = pair (wholeAt (t.attrsOf (t.either intExceptSeven verified)));
          finite = pair (wholeAt (t.attrsOf (t.either intExceptSeven (t.uniq length))));
          repeated = pair (
            wholeAt (t.attrsOf (t.either intExceptSeven (t.nullOr (t.nullOr intExceptSeven))))
          );
          standalone = pair (wholeAt (t.attrsOf standalone));
        };
      expected = {
        plain = [
          7
          1
        ];
        verified = [
          7
          1
        ];
        finite = [
          "refused"
          1
        ];
        repeated = [
          7
          1
        ];
        standalone = [
          "refused"
          1
        ];
      };
    };
    test-stock-wrappers-do-not-cut-off-a-deep-element-verdict = {
      expr =
        let
          wrapped = builtins.foldl' (type: _: t.nullOr (t.uniq type)) attrs (builtins.genList (_: null) 18);
        in
        pair (wholeAt wrapped);
      expected = [
        "refused"
        1
      ];
    };
    test-deep-json-shaped-values-and-a-gen-type-knot-are-served = {
      expr =
        let
          json = t.nullOr (
            t.oneOf [
              t.bool
              t.int
              t.float
              t.str
              t.path
              (t.attrsOf json)
              (t.listOf json)
            ]
          );
          leaf = builtins.foldl' (v: _: { k = [ v ]; }) "leaf" (builtins.genList (_: null) 64);
          knot = g.submodule {
            freeformType = g.attrsOf intExceptSeven;
            options.next = mkOption {
              type = t.nullOr knot;
              default = null;
            };
          };
          run =
            eval: type: value:
            (eval [
              { options.o = mkOption { type = stock type; }; }
              { o = value; }
            ]).config.o;
          readBoth = eval: {
            json = (run eval json { q = leaf; }).q;
            knot = (run eval (t.attrsOf knot) { q.next.number = 1; }).q.next.number;
          };
        in
        {
          gen = readBoth (modules: genMerge.evalModuleTree { } modules);
          stock = readBoth (modules: nixpkgsLib.evalModules { inherit modules; });
        };
      expected =
        let
          leaf = builtins.foldl' (v: _: { k = [ v ]; }) "leaf" (builtins.genList (_: null) 64);
        in
        {
          gen = {
            json = leaf;
            knot = 1;
          };
          stock = {
            json = leaf;
            knot = 1;
          };
        };
    };
    test-the-element-refinement-needs-evidence = {
      expr = {
        unionElement = limit elementUnion;
        unionFreeform = limit mapUnion;
        nestedSubmodule = limit elementSubmodule;
        wrongDefineType = pair (wholeAt (g.defineType (t.attrsOf (t.either intExceptSeven t.str))));
        otherMember =
          (free (t.attrsOf (t.either intExceptSeven (t.coercedTo t.str builtins.stringLength t.int))) [
            { q = "aaaaaaa"; }
          ]).q;
      };
      expected = {
        unionElement = {
          copy = [
            7
            1
          ];
          defined = [
            "refused"
            1
          ];
        };
        unionFreeform = {
          copy = [
            7
            1
          ];
          defined = [
            "refused"
            1
          ];
        };
        nestedSubmodule = {
          copy = [
            7
            1
          ];
          defined = [
            "refused"
            1
          ];
        };
        wrongDefineType = [
          7
          1
        ];
        otherMember = 7;
      };
    };
    test-the-guard-serves-the-settled-value-through-each-reader = {
      expr = {
        repaired =
          (free (t.attrsOf (
            intExceptSeven
            // {
              merge =
                loc: definitions:
                let
                  n = intExceptSeven.merge loc definitions;
                in
                if n == 7 then 0 else n;
            }
          )) [ { q = 7; } ]).q;
        definitions = pair (n: (evaluate refinedStock [ { q = n; } ]).options.o.value.q);
        metadata = pair (
          n:
          (evaluate (t.attrsOf (t.submodule { })) [
            {
              k._module.freeformType = attrs;
              k.q = n;
            }
          ]).options.o.valueMeta.attrs.k.configuration.config.q
        );
        stockList = pair (n: (builtins.head (option (t.listOf refinedStock) [ [ { q = n; } ] ])).q);
        genMap = pair (n: (option (g.attrsOf refinedStock) [ { k.q = n; } ]).k.q);
        declared = pair (n: (option (sub refinedStock) [ { k.q = n; } ]).k.q);
        alternative = pair (n: (option (t.either refinedStock t.str) [ { q = n; } ]).q);
        nullable = pair (n: (option (t.nullOr refinedStock) [ { q = n; } ]).q);
        coerced = pair (n: (option (t.coercedTo t.int (q: { inherit q; }) refinedStock) [ n ]).q);
        configured = pair (
          n:
          (option (t.submodule { }) [
            {
              _module.freeformType = attrs;
              q = n;
            }
          ]).q
        );
        topFree = pair (
          n:
          (genMerge.evalModuleTree { } [
            {
              freeformType = t.attrsOf refinedStock;
              config.k.q = n;
            }
          ]).config.k.q
        );
      };
      expected = {
        repaired = 0;
        definitions = [
          "refused"
          1
        ];
        metadata = [
          "refused"
          1
        ];
        stockList = [
          "refused"
          1
        ];
        genMap = [
          "refused"
          1
        ];
        declared = [
          "refused"
          1
        ];
        alternative = [
          "refused"
          1
        ];
        nullable = [
          "refused"
          1
        ];
        coerced = [
          "refused"
          1
        ];
        configured = [
          "refused"
          1
        ];
        topFree = [
          "refused"
          1
        ];
      };
    };
  };
}
