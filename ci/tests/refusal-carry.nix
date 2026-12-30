# A leaf's refusal is decided by `verify` and, on a `nullOr` chain an option binds on the threaded path (every chain
# deeper than the import walk's fuel), carried unthrown up the chain to the option's step, which throws it there, as
# nixpkgs' `mergeDefinitions` throws the `headError` its `nullOr` hands up. Every other fold a refusal can reach (the
# called path, each container's element fold, the published `mergeDefs` door, a type's own `mergeDefs` and protocol
# `merge`, a caller's fold through `mkOptionType`, the `defineType` and `mkOptionType` doors, a submodule's option,
# the freeform plane, `partialAttrsOf`, a definition under a property) throws where it judges, so no served value
# holds the refusal value. Each cell refuses where nixpkgs' twin refuses, and its serve twin serves.
#
# The reach control (`test-no-constructor-serves-the-refusal-value`) applies every constructor gen-merge's side
# of `types` publishes to a leaf and to a chain at both fold paths (3 folds, called; 40, threaded), holding a
# refusing datum of each shape, and reads that nothing served holds the refusal value. A fold that carried the
# refusal through would serve it.
{
  genMerge,
  genTypes,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  nt = nixpkgsLib.types;
  try = e: (builtins.tryEval (builtins.deepSeq e e)).value;
  gen =
    ty: defs:
    (gm.evalModuleTree { } (
      [ { options.x = gm.mkOption { type = ty; }; } ] ++ map (v: { x = v; }) defs
    )).config.x;
  np =
    ty: defs:
    (nixpkgsLib.evalModules {
      modules = [
        { options.x = nixpkgsLib.mkOption { type = ty; }; }
      ]
      ++ map (v: { config.x = v; }) defs;
    }).config.x;
  # `nullOr^n int`; a chain longer than the import walk's fuel (32) is folded threaded at the option
  nest = n: if n == 0 then genTypes.int else t.nullOr (nest (n - 1));
  npNest = n: if n == 0 then nt.int else nt.nullOr (npNest (n - 1));
  def = v: [
    {
      file = "f";
      value = v;
    }
  ];
  # a caller's container through the published door, its fold calling its element's protocol `merge`
  boxOf = gm.mkOptionType {
    name = "boxOf";
    check = builtins.isList;
    merge =
      loc: defs: builtins.concatMap (d: map (x: (t.nullOr genTypes.int).merge loc (def x)) d.value) defs;
  };
  sub = n: t.submodule { options.y = gm.mkOption { type = nest n; }; };
  evenLeaf = genTypes.typedef' "even" (
    v: if builtins.isInt v && v / 2 * 2 == v then null else "must be even"
  );
  # a caller's `verify` composing a vocabulary leaf's: it returns that leaf's reason as it is
  intLeaf = genTypes.typedef' "intish" (v: genTypes.int.verify v);
  sevenless = nest 3 // {
    verify = v: if v == 7 then "seven" else null;
  };
  holdsCarry =
    v:
    if builtins.isAttrs v then
      v ? __genHeadError || builtins.any holdsCarry (builtins.attrValues v)
    else if builtins.isList v then
      builtins.any holdsCarry v
    else
      false;
  served =
    e:
    let
      r = builtins.tryEval (builtins.deepSeq e e);
    in
    if r.success then r.value else null;
  # every constructor gen-merge's side of `types` publishes, each as it takes an element type; the guard cell
  # below reads that this classification covers that side's functions, so a constructor added later reds it
  # until it is classified here. Applied blind, `oneOf` and the vocabulary's parametric leaves abort
  # uncatchably on a type argument, so the forms are written per constructor.
  forms = {
    listOf = c: t.listOf c;
    attrsOf = c: t.attrsOf c;
    lazyAttrsOf = c: t.lazyAttrsOf c;
    nullOr = c: t.nullOr c;
    uniq = c: t.uniq c;
    either = c: t.either c genTypes.str;
    oneOf =
      c:
      t.oneOf [
        c
        genTypes.str
      ];
    postFold = c: t.postFold (v: v) c;
    defineType = c: t.defineType c;
    mkOptionType = c: gm.mkOptionType c;
    submodule = c: t.submodule { options.y = gm.mkOption { type = c; }; };
  };
  # functions on that side that take no element type
  notElementConstructors = [
    "mkOption"
    "mkType"
  ];
  genMergeSide = builtins.filter (k: builtins.isFunction t.${k} && !(genTypes ? ${k})) (
    builtins.attrNames t
  );
  datums = [
    "s"
    [ "s" ]
    { a = "s"; }
    { y = "s"; }
    { a.b = "s"; }
  ];
  reach = builtins.concatMap (
    k:
    builtins.concatMap
      (
        n:
        map (d: {
          ctor = k;
          inherit n;
          carry = holdsCarry (served (gen (forms.${k} (nest n)) [ d ]));
        }) datums
      )
      [
        0
        3
        40
      ]
  ) (builtins.attrNames forms);
in
{
  flake.tests.refusal-carry = {
    # The refusal sites: each refuses, as nixpkgs' twin does
    test-every-refusal-site-refuses = {
      expr = {
        option-called = try (gen (nest 3) [ "s" ]);
        option-threaded = try (gen (nest 40) [ "s" ]);
        option-under-mkDefault = try (gen (nest 40) [ (gm.mkDefault "s") ]);
        listOf = try (gen (t.listOf genTypes.int) [ [ "s" ] ]);
        attrsOf = try (gen (t.attrsOf genTypes.int) [ { a = "s"; } ]);
        lazyAttrsOf = try (gen (t.lazyAttrsOf genTypes.int) [ { a = "s"; } ]).a;
        listOf-called-chain = try (gen (t.listOf (nest 3)) [ [ "s" ] ]);
        listOf-threaded-chain = try (gen (t.listOf (nest 40)) [ [ "s" ] ]);
        listOf-under-mkBefore = try (gen (t.listOf (nest 40)) [ (gm.mkBefore [ "s" ]) ]);
        attrsOf-called-chain = try (gen (t.attrsOf (nest 3)) [ { a = "s"; } ]);
        attrsOf-threaded-chain = try (gen (t.attrsOf (nest 40)) [ { a = "s"; } ]);
        lazyAttrsOf-called-chain = try (gen (t.lazyAttrsOf (nest 3)) [ { a = "s"; } ]).a;
        lazyAttrsOf-threaded-chain = try (gen (t.lazyAttrsOf (nest 40)) [ { a = "s"; } ]).a;
        either-container = try (gen (t.either (t.listOf (nest 3)) genTypes.str) [ [ "s" ] ]);
        mergeDefs-door = try (gm.mergeDefs [ "x" ] (t.nullOr genTypes.int) (def "s"));
        mergeDefs-door-leaf = try (gm.mergeDefs [ "x" ] genTypes.int (def "s"));
        mergeDefs-door-threaded-chain = try (gm.mergeDefs [ "x" ] (nest 40) (def "s"));
        type-own-fold = try ((t.nullOr genTypes.int).mergeDefs [ "x" ] (def "s"));
        type-own-fold-chain = try ((nest 40).mergeDefs [ "x" ] (def "s"));
        type-protocol-merge = try ((t.nullOr genTypes.int).merge [ "x" ] (def "s"));
        caller-fold-through-mkOptionType = try (gen boxOf [ [ "s" ] ]);
        mkOptionType-door = try (gen (gm.mkOptionType (nest 3)) [ "s" ]);
        defineType-door = try (gen (t.defineType (nest 3)) [ "s" ]);
        submodule-option = try (gen (sub 3) [ { y = "s"; } ]).y;
        submodule-option-threaded-chain = try (gen (sub 40) [ { y = "s"; } ]).y;
        attrsOf-submodule = try (gen (t.attrsOf (sub 3)) [ { a.y = "s"; } ]).a.y;
        freeform =
          try
            (gm.evalModuleTree { } [
              { freeformType = t.attrsOf (nest 3); }
              { q = "s"; }
            ]).config.q;
        freeform-threaded-chain =
          try
            (gm.evalModuleTree { } [
              { freeformType = t.attrsOf (nest 40); }
              { q = "s"; }
            ]).config.q;
        partialAttrsOf = try (gen (gm.partialAttrsOf (nest 3)) [ { a = "s"; } ]);
      };
      expected = {
        option-called = false;
        option-threaded = false;
        option-under-mkDefault = false;
        listOf = false;
        attrsOf = false;
        lazyAttrsOf = false;
        listOf-called-chain = false;
        listOf-threaded-chain = false;
        listOf-under-mkBefore = false;
        attrsOf-called-chain = false;
        attrsOf-threaded-chain = false;
        lazyAttrsOf-called-chain = false;
        lazyAttrsOf-threaded-chain = false;
        either-container = false;
        mergeDefs-door = false;
        mergeDefs-door-leaf = false;
        mergeDefs-door-threaded-chain = false;
        type-own-fold = false;
        type-own-fold-chain = false;
        type-protocol-merge = false;
        caller-fold-through-mkOptionType = false;
        mkOptionType-door = false;
        defineType-door = false;
        submodule-option = false;
        submodule-option-threaded-chain = false;
        attrsOf-submodule = false;
        freeform = false;
        freeform-threaded-chain = false;
        partialAttrsOf = false;
      };
    };
    # nixpkgs refuses the same shapes, read in the same run
    test-nixpkgs-refuses-the-same-shapes = {
      expr = {
        option-called = try (np (npNest 3) [ "s" ]);
        option-threaded = try (np (npNest 40) [ "s" ]);
        listOf = try (np (nt.listOf nt.int) [ [ "s" ] ]);
        attrsOf = try (np (nt.attrsOf nt.int) [ { a = "s"; } ]);
        lazyAttrsOf = try (np (nt.lazyAttrsOf nt.int) [ { a = "s"; } ]).a;
        listOf-chain = try (np (nt.listOf (npNest 40)) [ [ "s" ] ]);
      };
      expected = {
        option-called = false;
        option-threaded = false;
        listOf = false;
        attrsOf = false;
        lazyAttrsOf = false;
        listOf-chain = false;
      };
    };
    # The serve twins of the refusal sites, and nulls through the chain
    test-the-serve-twins-serve = {
      expr = {
        option-called = try (gen (nest 3) [ 5 ]);
        option-threaded = try (gen (nest 40) [ 5 ]);
        option-threaded-null = try (gen (nest 40) [ null ]);
        listOf-threaded-chain = try (
          gen (t.listOf (nest 40)) [
            [
              5
              null
            ]
          ]
        );
        lazyAttrsOf-threaded-chain = try (gen (t.lazyAttrsOf (nest 40)) [ { a = 5; } ]).a;
        mergeDefs-door = try (gm.mergeDefs [ "x" ] (t.nullOr genTypes.int) (def 5));
        type-own-fold = try ((t.nullOr genTypes.int).mergeDefs [ "x" ] (def 5));
        type-protocol-merge = try ((t.nullOr genTypes.int).merge [ "x" ] (def 5));
        caller-fold-through-mkOptionType = try (gen boxOf [ [ 5 ] ]);
        submodule-option-threaded-chain = try (gen (sub 40) [ { y = 5; } ]).y;
      };
      expected = {
        option-called = 5;
        option-threaded = 5;
        option-threaded-null = null;
        listOf-threaded-chain = [
          5
          null
        ];
        lazyAttrsOf-threaded-chain = 5;
        mergeDefs-door = 5;
        type-own-fold = 5;
        type-protocol-merge = 5;
        caller-fold-through-mkOptionType = [ 5 ];
        submodule-option-threaded-chain = 5;
      };
    };
    # `verify`'s two forms: a vocabulary leaf's lazy reason and a caller's string, each read at both fold paths,
    # and a `//` copy of a carrying chain restating `verify`, which judges the fold's value itself
    test-both-verify-forms-refuse-and-serve = {
      expr = {
        string-called = try (gen (t.nullOr evenLeaf) [ 3 ]);
        string-served = try (gen (t.nullOr evenLeaf) [ 4 ]);
        composed-called = try (gen (t.nullOr intLeaf) [ "s" ]);
        composed-served = try (gen (t.nullOr intLeaf) [ 6 ]);
        copy-own-verify = try (gen sevenless [ 7 ]);
        copy-leaf-verify = try (gen sevenless [ "s" ]);
        copy-served = try (gen sevenless [ 6 ]);
      };
      expected = {
        string-called = false;
        string-served = 4;
        composed-called = false;
        composed-served = 6;
        copy-own-verify = false;
        copy-leaf-verify = false;
        copy-served = 6;
      };
    };
    # The reach control: no published element constructor, over a carrying chain at either fold path, serves a
    # value holding the refusal value, whatever it serves or refuses
    test-no-constructor-serves-the-refusal-value = {
      expr = builtins.filter (r: r.carry) reach;
      expected = [ ];
    };
    # The census the reach control reads covers every function gen-merge's side of `types` publishes
    test-the-reach-control-covers-every-constructor = {
      expr = builtins.sort builtins.lessThan genMergeSide;
      expected = builtins.sort builtins.lessThan (builtins.attrNames forms ++ notElementConstructors);
    };
    # and it reads served values: a served chain is read, and its value holds no refusal value
    test-the-reach-control-reads-served-values = {
      expr = builtins.length (builtins.filter (r: r.ctor == "listOf") reach);
      expected = 15;
    };
  };
}
