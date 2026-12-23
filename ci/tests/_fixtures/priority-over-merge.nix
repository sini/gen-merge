# The rows `../priority-over-merge.nix` reads under four arms and `../../tests-error/priority-over-merge.nix` reads
# for its refusal messages: the gate's rows and the 17 archived rows, over a constructor pack `l` and an
# evaluation `ev : modules -> result`. `try` is how a row is read: `tryEval` to a value or `"REFUSED"` on the
# value plane, the identity on the error plane. `_`-prefixed, so import-tree skips it.
{ try, np }:
let
  pq = {
    p = 1;
    q = 2;
  };

  # ── the gate's rows (c01–c26, d2–d4): one option `x`, a wrapper over a config-level merge ──
  gateRows =
    l: ev:
    let
      inherit (l)
        mkMerge
        mkForce
        mkDefault
        mkIf
        mkOverride
        mkAfter
        mkOption
        ;
      T = l.types;
      x = v: { x = [ v ]; };
      ab = mkMerge [
        (x "a")
        (x "b")
      ];
      abc = mkMerge [
        (x "a")
        (mkMerge [
          (x "b")
          (x "c")
        ])
      ];
      lst = mkOption {
        type = T.listOf T.str;
        default = [ ];
      };
      anyO = {
        options.x = mkOption { type = T.anything; };
      };
      cfgx = mods: try (ev mods).config.x;
      go =
        cfg: rest:
        cfgx (
          [
            { options.x = lst; }
            { config = cfg; }
          ]
          ++ rest
        );
      pqm = mkMerge [
        { x.p = 1; }
        { x.q = 2; }
      ];
      args =
        c:
        try
          (ev [
            { options.out = lst; }
            { config = c; }
            (
              { l, ... }:
              {
                config.out = [ l ];
              }
            )
          ]).config.out;
      argsLR =
        c:
        try
          (ev [
            { options.out = lst; }
            { config = c; }
            (
              { l, r, ... }:
              {
                config.out = [
                  l
                  r
                ];
              }
            )
          ]).config.out;
      argsAB = mkMerge [
        { _module.args.l = "l"; }
        { _module.args.r = "r"; }
      ];
    in
    {
      c01-force-anything = cfgx [
        anyO
        { config = mkForce pqm; }
      ];
      c02-default-anything = cfgx [
        anyO
        { config = mkDefault pqm; }
      ];
      c03-override-73-anything = cfgx [
        anyO
        { config = mkOverride 73 pqm; }
      ];
      c04-if-true-anything = cfgx [
        anyO
        { config = mkIf true pqm; }
      ];
      c05-explicit-leaf-anything = cfgx [
        anyO
        {
          config.x = mkForce (mkMerge [
            { p = 1; }
            { q = 2; }
          ]);
        }
      ];
      c06-list-force = go (mkForce ab) [ ];
      c07-list-73-over-bare = go (mkOverride 73 ab) [ (x "lose") ];
      c08-list-73-over-lazy-loser = go (mkOverride 73 ab) [ { x = mkDefault (throw "lost"); } ];
      c09-default-under-bare = go (mkDefault ab) [ (x "win") ];
      c10-nested-force = go (mkForce abc) [ ];
      c11-group-via-root =
        try
          (ev [
            { options.g.x = lst; }
            {
              config = mkForce (mkMerge [
                { g.x = [ "a" ]; }
                { g.x = [ "b" ]; }
              ]);
            }
          ]).config.g.x;
      c12-group-at-g =
        try
          (ev [
            { options.g.x = lst; }
            {
              config.g = mkForce (mkMerge [
                { x = [ "a" ]; }
                { x = [ "b" ]; }
              ]);
            }
          ]).config.g.x;
      c13-tie-70 = go (mkMerge [
        (mkOverride 70 ab)
        (mkOverride 70 (x "c"))
      ]) [ ];
      c14-force-beats-73 = go (mkMerge [
        (mkOverride 73 ab)
        (mkForce (x "c"))
      ]) [ ];
      c15-forced-pair-over-bare = go (mkMerge [
        (mkForce ab)
        (x "c")
      ]) [ ];
      c16-if-around-force = go (mkIf true (mkForce ab)) [ ];
      c17-force-around-if = go (mkForce (mkIf true ab)) [ ];
      c18-if-false-poisoned = go (mkIf false (
        mkForce (mkMerge [
          { x = throw "poison"; }
          (x "b")
        ])
      )) [ ];
      c19-order-inside-force = go (mkForce (mkMerge [
        { x = mkAfter [ "a" ]; }
        (x "b")
      ])) [ ];
      c20-attrs-of-list =
        try
          (ev [
            { options.a = mkOption { type = T.attrsOf (T.listOf T.str); }; }
            {
              config = mkForce (mkMerge [
                { a.k = [ "a" ]; }
                { a.k = [ "b" ]; }
              ]);
            }
          ]).config.a;
      c21-submodule-list =
        try
          (ev [
            {
              options.s = mkOption {
                type = T.submodule { options.x = lst; };
                default = { };
              };
            }
            {
              config = mkForce (mkMerge [
                { s.x = [ "a" ]; }
                { s.x = [ "b" ]; }
              ]);
            }
          ]).config.s.x;
      c22-module-args-force = argsLR (mkForce argsAB);
      c23-module-args-if = argsLR (mkIf true argsAB);
      c24-distinct-keys =
        try
          (ev [
            {
              options.x = lst;
              options.y = lst;
            }
            {
              config = mkForce (mkMerge [
                (x "a")
                { y = [ "b" ]; }
              ]);
            }
          ]).config;
      c25-pre-distributed = go {
        x = mkMerge [
          (mkForce [ "a" ])
          (mkForce [ "b" ])
        ];
      } [ ];
      c26-default-around-force = go (mkDefault (mkForce ab)) [ ];
      d2-module-arg-overlap-force = args (
        mkForce (mkMerge [
          { _module.args.l = "1"; }
          { _module.args.l = "2"; }
        ])
      );
      d3-module-arg-force-over-bare = args (mkMerge [
        (mkForce { _module.args.l = "f"; })
        { _module.args.l = "b"; }
      ]);
      d4-module-arg-forced-pair-over-bare = args (mkMerge [
        (mkForce (mkMerge [
          { _module.args.l = "f"; }
          { _module.args.m = "m"; }
        ]))
        { _module.args.l = "b"; }
      ]);
      # a branch wrapped in turn: nixpkgs maps the outer force onto the branch's own wrapper and discharges one
      # layer, so the value is a record carrying the inner wrapper's keys beside the other branch's
      e1-forced-branch-in-a-forced-merge-anything = cfgx [
        anyO
        {
          config = mkForce (mkMerge [
            (mkForce { x.p = 1; })
            { x.q = 2; }
          ]);
        }
      ];
      e2-conditioned-branch-in-a-forced-merge-anything = cfgx [
        anyO
        {
          config = mkForce (mkMerge [
            (mkIf true { x.p = 1; })
            { x.q = 2; }
          ]);
        }
      ];
      e3-named-merge-under-default-anything =
        let
          m = mkMerge [
            { x.p = 1; }
            { x.q = 2; }
          ];
        in
        cfgx [
          anyO
          { config = mkDefault m; }
        ];
      e4-forced-merge-in-an-imported-module-anything = cfgx [
        anyO
        {
          imports = [
            {
              config = mkForce (mkMerge [
                { x.p = 1; }
                { x.q = 2; }
              ]);
            }
          ];
        }
      ];
      # the basis rows the gate's set does not repeat
      basis-force-around-one-conditional-branch = go (mkForce (mkMerge [
        (mkIf true (x "a"))
        (x "b")
      ])) [ ];
      basis-force-around-if-false = go (mkForce (mkIf false ab)) [ ];
      basis-losing-default-with-throwing-branch = go (mkDefault (mkMerge [
        { x = throw "lost"; }
        (x "b")
      ])) [ (x "win") ];
      basis-forced-group-pair-over-bare-third =
        try
          (ev [
            { options.g.x = lst; }
            {
              config = mkMerge [
                (mkForce (mkMerge [
                  { g.x = [ "a" ]; }
                  { g.x = [ "b" ]; }
                ]))
                { g.x = [ "lose" ]; }
              ];
            }
          ]).config.g.x;
    };
  ab = [
    "a"
    "b"
  ];
  # ── the 17 archived rows: one wrapper over two branches defining `x`, at the root, a group or a submodule ──
  archivedRow =
    {
      t,
      a,
      b,
      w ? (l: l.mkForce),
      at ? "root",
    }:
    l: ev:
    let
      two = w l (
        l.mkMerge [
          { x = a l; }
          { x = b l; }
        ]
      );
      op = l.mkOption { type = t l; };
      mods =
        if at == "root" then
          [
            { options.x = op; }
            { config = two; }
          ]
        else if at == "group" then
          [
            { options.g.x = op; }
            { config.g = two; }
          ]
        else
          [
            {
              options.s = l.mkOption {
                type = l.types.submodule { options.x = op; };
              };
            }
            { config.s.config = two; }
          ];
      val =
        c:
        if at == "root" then
          c.x
        else if at == "group" then
          c.g.x
        else
          c.s.x;
    in
    try (val (ev mods).config);
  ls = l: l.types.listOf l.types.str;
  A = _: [ "a" ];
  B = _: [ "b" ];
  aa = _: { p = 1; };
  bb = _: { q = 2; };
  archived = {
    control-if = {
      row = {
        t = ls;
        a = A;
        b = B;
        w = l: l.mkIf true;
      };
      expected = ab;
    };
    control-no-share = {
      row = {
        t = ls;
        a = A;
        b = l: l.mkIf false [ "z" ];
        w = _: x: x;
      };
      expected = [ "a" ];
    };
    list-root = {
      row = {
        t = ls;
        a = A;
        b = B;
      };
      expected = ab;
    };
    list-default = {
      row = {
        t = ls;
        a = A;
        b = B;
        w = l: l.mkDefault;
      };
      expected = ab;
    };
    list-group = {
      row = {
        t = ls;
        a = A;
        b = B;
        at = "group";
      };
      expected = ab;
    };
    # `config.s.config = …` at a submodule value: the wrapper reaches the submodule's own `config` key unpushed
    list-sub = {
      row = {
        t = ls;
        a = A;
        b = B;
        at = "sub";
      };
      expected = "REFUSED";
    };
    attrs-of-int = {
      row = {
        t = l: l.types.attrsOf l.types.int;
        a = aa;
        b = bb;
      };
      expected = pq;
    };
    attrs = {
      row = {
        t = l: l.types.attrs;
        a = aa;
        b = bb;
      };
      expected = pq;
    };
    # a disabled branch's raw value: nixpkgs' `raw` takes exactly one definition, and two reach it
    raw = {
      row = {
        t = l: l.types.raw;
        a = _: 1;
        b = l: l.mkIf false 2;
      };
      expected = "REFUSED";
    };
    anything = {
      row = {
        t = l: l.types.anything;
        a = aa;
        b = bb;
      };
      expected = pq;
    };
    attrs-of-anything = {
      row = {
        t = l: l.types.attrsOf l.types.anything;
        a = aa;
        b = bb;
      };
      expected = pq;
    };
    lazy-attrs-of-raw = {
      row = {
        t = l: l.types.lazyAttrsOf l.types.raw;
        a = aa;
        b = bb;
      };
      expected = pq;
    };
    submodule = {
      row = {
        t = l: l.types.submodule { freeformType = l.types.attrsOf l.types.int; };
        a = aa;
        b = bb;
      };
      expected = pq;
    };
    str-one-off = {
      row = {
        t = l: l.types.str;
        a = _: "a";
        b = l: l.mkIf false "z";
      };
      expected = "REFUSED";
    };
    inner-force = {
      row = {
        t = ls;
        a = A;
        b = l: l.mkForce [ "b" ];
        w = l: l.mkDefault;
      };
      expected = "REFUSED";
    };
    stock-anything = {
      row = {
        t = _: np.types.anything;
        a = aa;
        b = bb;
      };
      expected = pq;
    };
    unspecified = {
      row = {
        t = l: l.types.unspecified;
        a = aa;
        b = bb;
      };
      expected = pq;
    };
  };

in
{
  inherit gateRows archivedRow archived;
}
