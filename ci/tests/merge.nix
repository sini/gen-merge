# The 7-item merge primitive (design spec §1) + the priority subset (§7). Pure — no nixpkgs.
{
  evalRequest,
  genMerge,
  genTypes,
  ...
}:
let
  H = import ./_fixtures/merge-helpers.nix { inherit evalRequest genMerge; };
  inherit (H)
    attrsOf
    cfg
    listOf
    mkDefault
    mkForce
    mkIf
    mkOption
    mkOptionType
    t
    ;
  inherit (genMerge) mkMerge;
  inherit (genMerge) submodule;
in
{
  flake.tests.merge = {
    # (1) typed options + defaults
    test-default-used-when-undefined = {
      expr = cfg {
        modules = [
          {
            options.x = mkOption {
              type = t.str;
              default = "d";
            };
          }
        ];
      };
      expected = {
        x = "d";
      };
    };
    test-def-overrides-default = {
      expr = cfg {
        modules = [
          {
            options.x = mkOption {
              type = t.str;
              default = "d";
            };
          }
          { x = "v"; }
        ];
      };
      expected = {
        x = "v";
      };
    };
    test-apply-runs = {
      expr = cfg {
        modules = [
          {
            options.x = mkOption {
              type = t.str;
              default = "d";
              apply = v: v + "!";
            };
          }
          { x = "v"; }
        ];
      };
      expected = {
        x = "v!";
      };
    };

    # priority subset (§7) — one min-priority-wins rule
    test-bare-beats-mkDefault = {
      expr = cfg {
        modules = [
          { options.x = mkOption { type = t.str; }; }
          { x = mkDefault "lo"; }
          { x = "hi"; }
        ];
      };
      expected = {
        x = "hi";
      };
    };
    test-mkForce-beats-bare = {
      expr = cfg {
        modules = [
          { options.x = mkOption { type = t.str; }; }
          { x = "bare"; }
          { x = mkForce "forced"; }
        ];
      };
      expected = {
        x = "forced";
      };
    };
    test-optionDefault-loses-to-mkDefault = {
      expr = cfg {
        modules = [
          {
            options.x = mkOption {
              type = t.str;
              default = "optdef";
            };
          }
          { x = mkDefault "mkdef"; }
        ];
      };
      expected = {
        x = "mkdef";
      };
    };

    # A LOSING option default must never be forced. nixpkgs `dischargeProperties` leaves an
    # mkOverride's content lazy (priority resolved by `filterOverrides`, wrapper stripped only on
    # winners) so a default that would throw when evaluated is dropped, not forced. Regression: den's
    # host `intoAttr` default `{…}.${config.class}` throws for `class == "droid"`, but a real def
    # overrides it — the losing default must not be evaluated. `listOf` exercises the concat path too.
    test-throwing-optionDefault-not-forced-when-overridden = {
      expr = cfg {
        modules = [
          {
            options.x = mkOption {
              type = t.listOf t.str;
              default = throw "LOSING_DEFAULT_FORCED";
            };
          }
          { x = [ "real" ]; }
        ];
      };
      expected = {
        x = [ "real" ];
      };
    };

    # combinators
    test-mkMerge = {
      expr = cfg {
        modules = [
          { options.x = mkOption { type = t.str; }; }
          { x = mkMerge [ "a" ]; }
        ];
      };
      expected = {
        x = "a";
      };
    };
    test-mkIf-false-drops = {
      expr = cfg {
        modules = [
          { options.x = mkOption { type = t.str; }; }
          { x = mkIf false "no"; }
          { x = "yes"; }
        ];
      };
      expected = {
        x = "yes";
      };
    };
    # nixpkgs' EMPTY-DEFINITION rule (modules.nix `mergeDefinitions`): with no surviving definition the
    # TYPE gets to supply a value before this is an error. A container nobody added to is legitimately
    # empty; a value nobody supplied is a mistake. `emptyValue` is what tells the two apart, and gen-merge
    # had it stubbed `{ }` on every type, so both arrived at the same throw.
    #
    # Two ways to arrive with nothing, and both reach the ONE `emptyValue` site in the fold: an option
    # never defined at all, and an option whose every definition was discharged away.
    #
    # `s = { }` is the fold of `submodule { }` over no definitions, which declares nothing; a submodule
    # that declares options is pinned in `empty-definitions.nix`.
    test-emptyValue-mkIf-false-sole-def = {
      expr = cfg {
        modules = [
          {
            options.a = mkOption { type = t.attrsOf t.str; };
            options.l = mkOption { type = t.listOf t.str; };
            options.n = mkOption { type = t.nullOr t.str; };
            options.s = mkOption { type = t.submodule { }; };
          }
          {
            a = mkIf false { k = "v"; };
            l = mkIf false [ "x" ];
            n = mkIf false "x";
            s = mkIf false { };
          }
        ];
      };
      expected = {
        a = { };
        l = [ ];
        n = null;
        s = { };
      };
    };
    test-emptyValue-undefined-option = {
      expr = cfg {
        modules = [
          {
            options.a = mkOption { type = t.attrsOf t.str; };
            options.l = mkOption { type = t.listOf t.str; };
            options.n = mkOption { type = t.nullOr t.str; };
          }
        ];
      };
      expected = {
        a = { };
        l = [ ];
        n = null;
      };
    };
    # THE ARMING CONTROLS. The empty value must not swallow a real definition, must not swallow a
    # DEFAULT, and must not extend to a type that declares none — a leaf, `raw`, `anything`,
    # `deferredModule` and `either` all still throw, exactly as nixpkgs does.
    test-emptyValue-does-not-shadow-a-definition = {
      expr = cfg {
        modules = [
          {
            options.a = mkOption { type = t.attrsOf t.str; };
            options.l = mkOption { type = t.listOf t.str; };
            options.n = mkOption { type = t.nullOr t.str; };
          }
          {
            a.k = "v";
            l = [ "x" ];
            n = "x";
          }
        ];
      };
      expected = {
        a = {
          k = "v";
        };
        l = [ "x" ];
        n = "x";
      };
    };
    test-emptyValue-does-not-shadow-a-default = {
      expr = cfg {
        modules = [
          {
            options.a = mkOption {
              type = t.attrsOf t.str;
              default = {
                d = "fromDefault";
              };
            };
          }
        ];
      };
      expected = {
        a = {
          d = "fromDefault";
        };
      };
    };
    # Each type is probed on BOTH arrivals, because they are guarded by DIFFERENT code: an option never
    # defined short-circuits in the realizer, while an option whose every definition was discharged away
    # reaches the empty-value site inside the fold. Probing only the first leaves the second uncovered —
    # measured, not assumed: an empty-value rule that hands EVERY type a value passes an undefined-only
    # version of this test and still resolves a `mkIf false`-only `raw`/`anything`/`deferredModule`/
    # `either` to `{ }`. A leaf is the wrong sentinel for that break, since its `verify` rejects the
    # bogus value and hides it; `raw` and friends carry no verify and are what actually catch it.
    test-emptyValue-absent-on-types-that-declare-none = {
      expr =
        let
          resolves = e: (builtins.tryEval (builtins.deepSeq e null)).success;
          probe = ty: {
            undefined = resolves (cfg {
              modules = [ { options.x = mkOption { type = ty; }; } ];
            });
            discharged = resolves (cfg {
              modules = [
                { options.x = mkOption { type = ty; }; }
                { x = mkIf false "whatever"; }
              ];
            });
          };
        in
        builtins.mapAttrs (_: probe) {
          leaf = t.str;
          raw = t.raw;
          anything = t.anything;
          deferredModule = t.deferredModule;
          either = t.either t.str t.int;
          # control on the same instrument: an empty-able type resolves on BOTH arrivals, so a
          # uniformly-throwing engine cannot satisfy this row either.
          attrsOf = t.attrsOf t.str;
          # ★★ `attrs` IS EMPTY-ABLE AND `leaf` ABOVE IS NOT, ASSERTED IN ONE CELL — which is the
          # whole of why `attrs` is a per-type construction rather than a widening of what a leaf may
          # answer. A protocol handing every leaf an empty value greens this row and flips `leaf`,
          # `raw`, `anything`, `deferredModule` and `either` in the same breath, replacing a
          # divergence with a wrong semantics. Here that failure cannot be silent: the two readings
          # are conjuncts of one expected value, so the arm is visible in the cell that motivates it.
          attrs = t.attrs;
        };
      expected = {
        leaf = {
          undefined = false;
          discharged = false;
        };
        raw = {
          undefined = false;
          discharged = false;
        };
        anything = {
          undefined = false;
          discharged = false;
        };
        deferredModule = {
          undefined = false;
          discharged = false;
        };
        either = {
          undefined = false;
          discharged = false;
        };
        attrsOf = {
          undefined = true;
          discharged = true;
        };
        attrs = {
          undefined = true;
          discharged = true;
        };
      };
    };
    # THE FOLD HALF of the same classification. An empty value without a fold is an incoherent type
    # — empty-able but not addable — so the two are asserted together: two definitions over DISJOINT
    # keys is not a conflict under any reading of `attrs`, and the engine refused it only because a
    # type with no fold of its own takes one definition and cannot combine two. The one-def and
    # defaulted arms sit here rather than in their own cells because they are what a fold that
    # over-reaches breaks first.
    test-attrs-folds-across-definitions = {
      expr = {
        disjoint = cfg {
          modules = [
            { options.x = mkOption { type = t.attrs; }; }
            {
              _file = "a.nix";
              x.a = 1;
            }
            {
              _file = "b.nix";
              x.b = 2;
            }
          ];
        };
        oneDef = cfg {
          modules = [
            { options.x = mkOption { type = t.attrs; }; }
            { x.a = 1; }
          ];
        };
        defaulted = cfg {
          modules = [
            {
              options.x = mkOption {
                type = t.attrs;
                default = {
                  d = 1;
                };
              };
            }
          ];
        };
      };
      expected = {
        disjoint = {
          x = {
            a = 1;
            b = 2;
          };
        };
        oneDef = {
          x = {
            a = 1;
          };
        };
        defaulted = {
          x = {
            d = 1;
          };
        };
      };
    };
    # THE AGREEMENT HALF OF THE SAME FOLD (owner sitting ruling 2026-10-05).
    # Definitions that set one key to EQUAL values lose nothing, so the key serves the value nixpkgs'
    # `//` fold serves; only a disagreement refuses (`ci/tests-error.nix` `attrs-container`). Equal is
    # `==` on each definer's own value slot (`slotsDiffer`), so one function bound once and written at
    # both sites agrees, as does one value holding a throwing attribute, which is decided at its slot
    # without being walked. `==` equates some values that are not identical, and those serve with a
    # drop exactly as nixpkgs' do: two derivations with one `outPath` are `==`, so the derivation
    # served is the one `//` keeps and the other definer's attributes besides `outPath` are dropped
    # (here its `v = 2`), as an int against an equal float serves whichever `//` keeps.
    test-attrs-serves-a-key-its-definitions-agree-on =
      let
        decl = {
          options.x = mkOption { type = t.attrs; };
        };
        x =
          defs:
          (cfg {
            modules = [ decl ] ++ map (d: { config.x = d; }) defs;
          }).x;
        f = n: n;
        shared = {
          p = 1;
          q = throw "never forced";
        };
      in
      {
        expr = {
          scalar = x [
            { a = 1; }
            { a = 1; }
          ];
          three = x [
            { a = 1; }
            {
              a = 1;
              b = 2;
            }
            { a = 1; }
          ];
          nested = x [
            { a.p.q = [ { s = 1; } ]; }
            { a.p.q = [ { s = 1; } ]; }
          ];
          sharedFunction =
            (x [
              { a = f; }
              { a = f; }
            ]).a
              5;
          sharedThrowingValue =
            (x [
              { a = shared; }
              { a = shared; }
            ]).a.p;
          derivationByOutPath =
            (x [
              {
                a = {
                  type = "derivation";
                  outPath = "/nix/store/x";
                  v = 1;
                };
              }
              {
                a = {
                  type = "derivation";
                  outPath = "/nix/store/x";
                  v = 2;
                };
              }
            ]).a.v;
        };
        expected = {
          scalar = {
            a = 1;
          };
          three = {
            a = 1;
            b = 2;
          };
          nested = {
            a.p.q = [ { s = 1; } ];
          };
          sharedFunction = 5;
          sharedThrowingValue = 1;
          derivationByOutPath = 1;
        };
      };
    # ★ DECIDED PER KEY, WHERE THE KEY IS READ. A disagreement at one key refuses that key and
    # nothing else: its sibling reads, the key set reads, and a key whose equal definitions read
    # ANOTHER key of the same option resolves. A fold deciding every shared key before returning
    # the set refuses the first three and recurses, uncatchably, on the fourth, where nixpkgs serves
    # all four.
    test-attrs-a-disagreement-refuses-only-the-key-it-is-at =
      let
        decl = {
          options.x = mkOption { type = t.attrs; };
        };
      in
      {
        expr = {
          sibling =
            (cfg {
              modules = [
                decl
                {
                  x = {
                    a = 1;
                    b = 0;
                  };
                }
                { x.a = 2; }
              ];
            }).x.b;
          keys =
            builtins.attrNames
              (cfg {
                modules = [
                  decl
                  {
                    x = {
                      a = 1;
                      b = 0;
                    };
                  }
                  { x.a = 2; }
                ];
              }).x;
          throwingSibling =
            (cfg {
              modules = [
                decl
                {
                  x = {
                    a = throw "a is never read";
                    b = 1;
                  };
                }
                { x.a = throw "a is never read"; }
              ];
            }).x.b;
          readsAnotherKey =
            (cfg {
              modules = [
                decl
                ({ config, ... }: { x.a = config.x.b; })
                ({ config, ... }: { x.a = config.x.b; })
                { x.b = 1; }
              ];
            }).x.a;
        };
        expected = {
          sibling = 0;
          keys = [
            "a"
            "b"
          ];
          throwingSibling = 1;
          readsAnotherKey = 1;
        };
      };
    test-mkIf-attrset-pushdown = {
      expr = cfg {
        modules = [
          {
            options.a = mkOption {
              type = t.str;
              default = "da";
            };
            options.b = mkOption {
              type = t.str;
              default = "db";
            };
          }
          {
            config = mkIf true {
              a = "A";
              b = "B";
            };
          }
        ];
      };
      expected = {
        a = "A";
        b = "B";
      };
    };

    # (5) imports — own bare def overrides an imported mkDefault
    test-imports-own-overrides = {
      expr = cfg {
        modules = [
          {
            options.x = mkOption { type = t.str; };
            imports = [ { x = mkDefault "imported"; } ];
            config.x = "own";
          }
        ];
      };
      expected = {
        x = "own";
      };
    };
    # equal-priority scalar defs conflict (byte-mode = nixpkgs mergeEqualOption)
    test-conflict-throws = {
      expr =
        (builtins.tryEval (
          builtins.deepSeq (cfg {
            modules = [
              { options.x = mkOption { type = t.str; }; }
              { x = "a"; }
              { x = "b"; }
            ];
          }) null
        )).success;
      expected = false;
    };

    # listOf — REVERSE module-order concat (byte-identical to nixpkgs; see oracle suite)
    test-listOf-reverse-order = {
      expr = cfg {
        modules = [
          {
            options.xs = mkOption {
              type = listOf t.str;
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
      };
      expected = {
        xs = [
          "c"
          "a"
          "b"
        ];
      };
    };

    # (2) freeform lazyAttrsOf — unknown keys routed
    test-freeform = {
      expr = cfg {
        modules = [
          {
            freeformType = t.lazyAttrsOf t.str;
            options.known = mkOption {
              type = t.str;
              default = "k";
            };
          }
          {
            unknown1 = "u1";
            unknown2 = "u2";
          }
        ];
      };
      expected = {
        known = "k";
        unknown1 = "u1";
        unknown2 = "u2";
      };
    };

    # (3)+(4) per-key name binding + self-referential config fixpoint
    test-name-and-selfref = {
      expr = cfg {
        modules = [
          {
            options.entries = mkOption {
              default = { };
              type = attrsOf (
                submodule (
                  { name, config, ... }:
                  {
                    config._module.args.self = config;
                    options.n = mkOption {
                      type = t.str;
                      default = name;
                    };
                    options.label = mkOption {
                      type = t.str;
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
      };
      expected = {
        entries = {
          foo = {
            n = "foo";
            label = "L-foo";
          };
          bar = {
            n = "custom";
            label = "L-custom";
          };
        };
      };
    };

    # (6) the (loc, defs) custom-merge escape hatch — defs in reverse module order
    test-custom-merge-hook = {
      expr = cfg {
        modules = [
          {
            options.c = mkOption {
              type = mkOptionType {
                name = "custom";
                merge = loc: defs: {
                  inherit loc;
                  vals = map (d: d.value) defs;
                };
              };
            };
          }
          { c = "one"; }
          { c = "two"; }
        ];
      };
      expected = {
        c = {
          loc = [ "c" ];
          vals = [
            "two"
            "one"
          ];
        };
      };
    };
  };
}
