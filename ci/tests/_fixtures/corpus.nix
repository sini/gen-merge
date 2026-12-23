# Shared parity corpus (design spec §3) — the P-parameterized fixture set exercised by BOTH the
# evalModules-equivalence oracle (oracle.nix, run byte-for-byte on both engines) AND the
# portable-subset lint (lint.nix, asserted to accept every fixture). One source of truth so
# "the lint accepts the whole oracle corpus" is mechanically true, not a re-declared approximation.
#
# Each fixture :: P -> [ modules ], where P is the constructor pack
# `{ mkOption; types; mkMerge; mkIf; mkForce; mkDefault; mkOverride; }`. Path leaves resolve relative to THIS
# file's directory (`./plain-config.nix`), so both consumers reach the same ctor-free leaf.
# `_`-prefixed, so import-tree skips it (it is not a test module — mkCi's flakeModule.nix).
{
  typed-and-priority = P: [
    {
      options.a = P.mkOption {
        type = P.types.str;
        default = "da";
      };
    }
    {
      options.b = P.mkOption {
        type = P.types.int;
        default = 0;
      };
    }
    {
      a = P.mkForce "forced";
      b = 7;
    }
    { a = P.mkDefault "weak"; }
  ];
  freeform = P: [
    {
      freeformType = P.types.lazyAttrsOf P.types.str;
      options.known = P.mkOption {
        type = P.types.str;
        default = "k";
      };
    }
    {
      known = "K";
      extra1 = "e1";
    }
    { extra2 = "e2"; }
  ];
  # WIDE freeform coalescing — the same undeclared key `shared` defined across THREE modules at
  # different priorities (mkDefault < bare < mkForce), plus per-module-unique keys. Pins that the
  # per-module coalescing of unmatched defs preserves priority resolution through the freeform path
  # (mkForce wins `shared`) AND absorbs disjoint keys from every module.
  freeform-multi-priority = P: [
    { freeformType = P.types.lazyAttrsOf P.types.str; }
    {
      shared = P.mkDefault "weak";
      only1 = "a";
    }
    {
      shared = P.mkForce "forced";
      only2 = "b";
    }
    {
      shared = "plain";
      only3 = "c";
    }
  ];
  # LIST-typed freeform values across modules — the same undeclared key `xs` (a `listOf str`) defined
  # in three modules. nixpkgs concatenates freeform defs in reverse-module order (`[c b a]`); pins
  # that coalescing emits per-module defs in that same order so the concat is byte-identical (the
  # order-sensitive twin of `listof-reverse`, through the freeform absorption path).
  freeform-list-order = P: [
    { freeformType = P.types.lazyAttrsOf (P.types.listOf P.types.str); }
    { xs = [ "a" ]; }
    { xs = [ "b" ]; }
    { xs = [ "c" ]; }
  ];
  # NESTED freeform depth — undeclared keys absorbed UNDER a declared group (`grp` is declared via a
  # leaf `grp.declared`, so `grp.free*` are unmatched at depth 2). Pins that the unmatched-path
  # reshaping (`setAttrByPath` at depth > 1) survives per-module coalescing — each module's deep keys
  # fold into one nested subtree via `recursiveUpdate` WITHIN that module — and that declared wins
  # over freeform at the shared `grp` node. Two modules contribute overlapping nested freeform keys
  # (incl. an mkForce on `grp.freeA`), so per-key resolution ACROSS modules also rides the freeform
  # path.
  freeform-nested-depth = P: [
    {
      freeformType = P.types.lazyAttrsOf (P.types.lazyAttrsOf P.types.str);
      options.grp.declared = P.mkOption {
        type = P.types.str;
        default = "d";
      };
    }
    {
      grp.declared = "set";
      grp.freeA = "fa";
    }
    {
      grp.freeB = "fb";
      grp.freeA = P.mkForce "fa-forced";
    }
  ];
  submodule-name-selfref = P: [
    {
      options.entries = P.mkOption {
        default = { };
        type = P.types.attrsOf (
          P.types.submodule (
            { name, config, ... }:
            {
              config._module.args.self = config;
              options.n = P.mkOption {
                type = P.types.str;
                default = name;
              };
              options.label = P.mkOption {
                type = P.types.str;
                default = "L-" + config.n;
              };
            }
          )
        );
      };
    }
    {
      entries.foo = { };
      entries.bar = {
        n = "custom";
      };
    }
  ];
  listof-reverse = P: [
    {
      options.xs = P.mkOption {
        type = P.types.listOf P.types.str;
        default = [ ];
      };
    }
    {
      xs = [
        "a"
        "b"
      ];
    }
    { xs = [ "c" ]; }
  ];
  # A declared `default` that survives the priority filter beside priority-1500 definitions
  # (`mkOverride 1500` is `mkOptionDefault`) seeds the fold: nixpkgs' `evalOptionValue` puts it FIRST,
  # so `listOf` concatenation serves it first, and a submodule's nested tree, which reverses its
  # modules, serves it last. `subApply` states `apply`, so its nested tree is seeded from the option
  # group's own definitions, not the merge record's. A plain definition beside the same default drops
  # it (`plain`).
  default-seeds-the-fold = P: [
    {
      options.xs = P.mkOption {
        type = P.types.listOf P.types.str;
        default = [ "d" ];
      };
      options.sub = P.mkOption {
        type = P.types.submodule {
          options.ys = P.mkOption { type = P.types.listOf P.types.str; };
        };
        default.ys = [ "d" ];
      };
      options.subApply = P.mkOption {
        type = P.types.submodule {
          options.ys = P.mkOption { type = P.types.listOf P.types.str; };
        };
        default.ys = [ "d" ];
        apply = x: x;
      };
      options.plain = P.mkOption {
        type = P.types.listOf P.types.str;
        default = [ "d" ];
      };
      config.xs = P.mkOverride 1500 [ "a" ];
    }
    {
      xs = P.mkOverride 1500 [ "b" ];
      sub = P.mkOverride 1500 { ys = [ "b" ]; };
      subApply = P.mkOverride 1500 { ys = [ "b" ]; };
      plain = [ "p" ];
    }
  ];
  nested-submodule = P: [
    {
      options.outer = P.mkOption {
        default = { };
        type = P.types.submodule {
          options.inner = P.mkOption {
            default = { };
            type = P.types.submodule {
              options.v = P.mkOption {
                type = P.types.int;
                default = 1;
              };
            };
          };
        };
      };
    }
    { outer.inner.v = 42; }
  ];
  mkif-mkmerge = P: [
    {
      options.a = P.mkOption {
        type = P.types.str;
        default = "d";
      };
    }
    {
      config = P.mkMerge [
        (P.mkIf false { a = "no"; })
        (P.mkIf true { a = "yes"; })
      ];
    }
  ];
  # merge-aware combinators — byte-identical to nixpkgs `lib.types.{nullOr,either,oneOf}`.
  # emptyValue — the type supplies a value when NO definition survives, rather than the option being an
  # error. Both ARRIVALS are here on purpose, because they are guarded by different code: an option
  # never defined at all short-circuits in the realizer, while an option whose every definition was
  # discharged away (`mkIf false` as the sole def) reaches the rule inside the fold. A fixture covering
  # only the first leaves the second unexercised.
  #
  # The last two options are the controls, and they are what stops this fixture passing against an
  # engine that simply hands every option an empty value: a real definition must still merge, and a
  # `default` must still beat the empty value. Only empty-ABLE types appear — a leaf with no definition
  # is an error on BOTH engines, and the oracle's `==` has no `tryEval`, so such a fixture could not be
  # compared here at all.
  emptyvalue-containers = P: [
    {
      options.undefinedAttrs = P.mkOption { type = P.types.attrsOf P.types.str; };
      options.undefinedList = P.mkOption { type = P.types.listOf P.types.str; };
      options.undefinedNullable = P.mkOption { type = P.types.nullOr P.types.str; };
      options.undefinedSubmodule = P.mkOption { type = P.types.submodule { }; };
      options.dischargedAttrs = P.mkOption { type = P.types.attrsOf P.types.str; };
      options.dischargedList = P.mkOption { type = P.types.listOf P.types.str; };
      options.definedAttrs = P.mkOption { type = P.types.attrsOf P.types.str; };
      options.defaultedAttrs = P.mkOption {
        type = P.types.attrsOf P.types.str;
        default = {
          d = "fromDefault";
        };
      };
    }
    {
      dischargedAttrs = P.mkIf false { k = "v"; };
      dischargedList = P.mkIf false [ "x" ];
      definedAttrs.k = "v";
    }
  ];

  nullor-combinator = P: [
    {
      options.unset = P.mkOption {
        type = P.types.nullOr P.types.str;
        default = null;
      };
      options.set = P.mkOption {
        type = P.types.nullOr P.types.str;
        default = null;
      };
      options.nested = P.mkOption {
        type = P.types.nullOr (P.types.listOf P.types.int);
        default = null;
      };
    }
    {
      set = "v";
      nested = [
        1
        2
      ];
    }
  ];
  either-combinator = P: [
    {
      options.s = P.mkOption { type = P.types.either P.types.str P.types.int; };
      options.i = P.mkOption { type = P.types.either P.types.str P.types.int; };
    }
    {
      s = "left";
      i = 7;
    }
  ];
  oneof-combinator = P: [
    {
      options.v = P.mkOption {
        type = P.types.oneOf [
          P.types.str
          P.types.int
          P.types.bool
        ];
      };
    }
    { v = true; }
  ];
  # nested/structured option-declaration paths — `options.a.b.c = mkOption {…}` must build a
  # nested option TREE (nixpkgs `lib.evalModules` auto-nests), so `config.a.b.c` resolves and a
  # SECOND module's `options.a.b.d` merges by RECURSING beside the first (not `//`-clobbering `b`).
  # This is the prerequisite for composing den-shaped configs (`options.den.schema/hosts/classes`).
  nested-options = P: [
    {
      options.a.b.c = P.mkOption {
        type = P.types.int;
        default = 1;
      };
    }
    { config.a.b.c = 7; }
    {
      options.a.b.d = P.mkOption {
        type = P.types.str;
        default = "x";
      };
    }
  ];
  # path-leaf composition — a BARE path (`./plain-config.nix`) sitting directly in the module list
  # must be `import`ed and composed (nixpkgs `lib.evalModules` imports a path leaf; the enabler for a
  # consumer loading `(import-tree ./dir).files`, a bare path LIST). The path file is ctor-free
  # (engine-agnostic `{ config.value = 42; }`); an inline `P`-param module DECLARES `value` so nixpkgs'
  # undeclared-option check is satisfied. `config.value == 42` byte-identical both engines.
  path-leaf = P: [
    {
      options.value = P.mkOption {
        type = P.types.int;
        default = 0;
      };
    }
    ./plain-config.nix
  ];
  # path-INSIDE-`imports` — the same path reached through another module's `imports = [ ./p.nix ]`
  # (nixpkgs recurses into `imports`, importing each path). `collectModules` must `callM` it too.
  path-in-imports = P: [
    {
      options.value = P.mkOption {
        type = P.types.int;
        default = 0;
      };
      imports = [ ./plain-config.nix ];
    }
  ];
  # the real gen-aspects `aspectSubmodule` shape: keyed collection of submodules, each with a
  # self-referential `config._module.args.aspect = config`, structural options (name / includes as
  # listOf), AND a freeform of nested string keys — the integrated C2 surface, byte-identical.
  aspect-shaped = P: [
    {
      options.aspects = P.mkOption {
        default = { };
        type = P.types.attrsOf (
          P.types.submodule (
            {
              name,
              config,
              aspect,
              ...
            }:
            {
              config._module.args.aspect = config;
              freeformType = P.types.lazyAttrsOf P.types.str;
              options.name = P.mkOption {
                type = P.types.str;
                default = name;
              };
              options.includes = P.mkOption {
                type = P.types.listOf P.types.str;
                default = [ ];
              };
              # reads the self-ref module ARG `aspect` (= config), proving the fixpoint binding
              options.selfName = P.mkOption {
                type = P.types.str;
                default = aspect.name;
              };
            }
          )
        );
      };
    }
    {
      aspects.web = {
        includes = [ "base" ];
        extra = "x";
      };
      aspects.db.includes = [
        "base"
        "pg"
      ];
    }
  ];
  # A list element's `name` is nixpkgs `listOf`'s segment, `[definition n-entry m]`: two definitions
  # (the second holding a discharged entry before its survivor), so the names must be distinct and
  # each index taken before the drop.
  list-element-name = P: [
    {
      options.xs = P.mkOption {
        type = P.types.listOf (
          P.types.submodule (
            { name, ... }:
            {
              options.n = P.mkOption {
                type = P.types.str;
                default = name;
              };
              options.v = P.mkOption { type = P.types.int; };
            }
          )
        );
      };
    }
    { xs = [ { v = 1; } ]; }
    {
      xs = [
        (P.mkIf false { v = 2; })
        { v = 3; }
      ];
    }
  ];

  # A priority over a config-level `mkMerge` whose branches share a key is mapped onto each branch before
  # the join (nixpkgs' `pushDownContent`), so it is one definition per branch at that priority, never one
  # definition whose payload is the merge. Attr-valued, under force, default and 73, at each type the merge
  # serves: the value is the two branches merged, never the marker, and `attrsOf int` serves.
  priority-over-merge-attrs =
    P:
    let
      types = {
        anything = P.types.anything;
        attrs = P.types.attrs;
        attrsOfAnything = P.types.attrsOf P.types.anything;
        attrsOfInt = P.types.attrsOf P.types.int;
        lazyAttrsOfRaw = P.types.lazyAttrsOf P.types.raw;
        unspecified = P.types.unspecified;
      };
      every = v: builtins.mapAttrs (_: _: v) types;
      under = name: wrap: [
        { options.${name} = builtins.mapAttrs (_: type: P.mkOption { inherit type; }) types; }
        {
          config = wrap (
            P.mkMerge [
              { ${name} = every { p = 1; }; }
              { ${name} = every { q = 2; }; }
            ]
          );
        }
      ];
    in
    [
      { options.x = P.mkOption { type = P.types.anything; }; }
      {
        config = P.mkForce (
          P.mkMerge [
            { x.p = 1; }
            { x.q = 2; }
          ]
        );
      }
    ]
    ++ under "force" P.mkForce
    ++ under "default" P.mkDefault
    ++ under "o73" (P.mkOverride 73);
  # The same distribution at list-valued options, one option per shape, so each wrapper applies to its own
  # option only. The value is every surviving branch in branch order; a priority's losers lose to it, and a
  # wrapper outside the forced merge (`mkIf true`) composes outside it.
  priority-over-merge-lists =
    P:
    let
      lst = P.mkOption {
        type = P.types.listOf P.types.str;
        default = [ ];
      };
      two =
        k: a: b:
        P.mkMerge [
          { ${k} = [ a ]; }
          { ${k} = [ b ]; }
        ];
    in
    [
      {
        options = builtins.listToAttrs (
          map
            (name: {
              inherit name;
              value = lst;
            })
            [
              "forced"
              "defaulted"
              "o73"
              "weak"
              "nested"
              "tie70"
              "force73"
              "pairOverBare"
              "ifAroundForce"
              "ifOnly"
              "offPoisoned"
              "distinctA"
              "distinctB"
              "preDistributed"
            ]
        );
      }
      {
        options.g.x = lst;
        options.h.x = lst;
        options.k = P.mkOption { type = P.types.attrsOf (P.types.listOf P.types.str); };
        options.s = P.mkOption {
          type = P.types.submodule { options.x = lst; };
          default = { };
        };
      }
      { config = P.mkForce (two "forced" "a" "b"); }
      { config = P.mkDefault (two "defaulted" "a" "b"); }
      { config = P.mkOverride 73 (two "o73" "a" "b"); }
      { o73 = [ "lose" ]; }
      { config = P.mkDefault (two "weak" "a" "b"); }
      { weak = [ "win" ]; }
      {
        config = P.mkForce (
          P.mkMerge [
            { nested = [ "a" ]; }
            (two "nested" "b" "c")
          ]
        );
      }
      {
        config = P.mkMerge [
          (P.mkOverride 70 (two "tie70" "a" "b"))
          (P.mkOverride 70 { tie70 = [ "c" ]; })
        ];
      }
      {
        config = P.mkMerge [
          (P.mkOverride 73 (two "force73" "a" "b"))
          (P.mkForce { force73 = [ "c" ]; })
        ];
      }
      {
        config = P.mkMerge [
          (P.mkForce (two "pairOverBare" "a" "b"))
          { pairOverBare = [ "c" ]; }
        ];
      }
      { config = P.mkIf true (P.mkForce (two "ifAroundForce" "a" "b")); }
      { config = P.mkIf true (two "ifOnly" "a" "b"); }
      {
        config = P.mkIf false (
          P.mkForce (
            P.mkMerge [
              { offPoisoned = throw "poison"; }
              { offPoisoned = [ "b" ]; }
            ]
          )
        );
      }
      {
        config = P.mkForce (
          P.mkMerge [
            { distinctA = [ "a" ]; }
            { distinctB = [ "b" ]; }
          ]
        );
      }
      {
        preDistributed = P.mkMerge [
          (P.mkForce [ "a" ])
          (P.mkForce [ "b" ])
        ];
      }
      {
        config = P.mkForce (
          P.mkMerge [
            { g.x = [ "a" ]; }
            { g.x = [ "b" ]; }
          ]
        );
      }
      {
        config.h = P.mkForce (
          P.mkMerge [
            { x = [ "a" ]; }
            { x = [ "b" ]; }
          ]
        );
      }
      {
        config = P.mkForce (
          P.mkMerge [
            { k.e = [ "a" ]; }
            { k.e = [ "b" ]; }
          ]
        );
      }
      # a submodule's list is served in the order nixpkgs' submodule serves its definitions, `[ "b" "a" ]`
      {
        config = P.mkForce (
          P.mkMerge [
            { s.x = [ "a" ]; }
            { s.x = [ "b" ]; }
          ]
        );
      }
    ];
  # Module arguments set by the branches of a forced, or a conditioned, config-level merge are each served.
  priority-over-merge-module-args-forced = P: [
    { options.out = P.mkOption { type = P.types.listOf P.types.str; }; }
    {
      config = P.mkForce (
        P.mkMerge [
          { _module.args.l = "l"; }
          { _module.args.r = "r"; }
        ]
      );
    }
    (
      { l, r, ... }:
      {
        out = [
          l
          r
        ];
      }
    )
  ];
  priority-over-merge-module-args-conditioned = P: [
    { options.out = P.mkOption { type = P.types.listOf P.types.str; }; }
    {
      config = P.mkIf true (
        P.mkMerge [
          { _module.args.l = "l"; }
          { _module.args.r = "r"; }
        ]
      );
    }
    (
      { l, r, ... }:
      {
        out = [
          l
          r
        ];
      }
    )
  ];
}
