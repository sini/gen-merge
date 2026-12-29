# Deferred containerNode instantiation (`arm-defer`, Route B):
# §3a gating oracle covering F1-F4 parity with base, mixed plain + doubly wrapped lists in both
# orders, mutant killers for all four wrong builds (`mutant-headonly`, `mutant-noprio`,
# `mutant-noempty`, `mutant-nocn`) plus broken-chain `child = ev.child`, throwing-accessor
# intended moves, P1 `interface.nix` `foldAt` parity move, and Q1/Q2/Q4 forcing/property/error cells.
{
  lib,
  genMerge,
  genTypes,
  genMemo,
  genScope,
  prelude,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  L = nixpkgsLib;
  n = L.types;
  libDir = ../../lib;
  core = import (libDir + "/modules.nix") {
    inherit prelude;
    priority = import (libDir + "/priority.nix") { inherit prelude; };
    memo = genMemo;
    scope = genScope;
    strategies = vocab;
    types = genTypes;
    leaves = gm.types;
  };
  vocab = import (libDir + "/types.nix") {
    inherit prelude core;
    types = genTypes;
  };
  obs =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x (builtins.toJSON x));
    in
    if r.success then "S " + r.value else "R";
  evalOpt =
    ty: ds:
    obs (
      (gm.evalModuleTree { } (
        [ { options.o = gm.mkOption { type = ty; }; } ] ++ map (d: { config.o = d; }) ds
      )).config.o
    );
  evalOptMod =
    ty: ds:
    obs (
      (gm.evalModuleTree { } (
        [ { options.o = gm.mkOption { type = ty; }; } ]
        ++ map (d: { config, ... }: { config.o = d config.o; }) ds
      )).config.o
    );
  evalFF =
    ty: ds:
    obs (
      removeAttrs
        (gm.evalModuleTree { } ([ { freeformType = ty; } ] ++ map (d: { config = d; }) ds)).config
        [ "_module" ]
    );
  sub = gm.types.submodule { options.x = gm.mkOption { type = gm.types.int; }; };
  isub = n.submodule { options.x = L.mkOption { type = n.int; }; };
  synthEv = {
    position = [ "k" ];
    under = true;
    containerNodes = true;
    child = _: {
      value = {
        fromChild = 1;
      };
      accessor = {
        position = [ ];
        containerNodes = true;
        child = _: throw "unexpected inner child";
      };
    };
  };
  throwEv = {
    position = [ "k" ];
    under = true;
    containerNodes = true;
    child = _: throw "THROW_ACC";
  };
  props = {
    ifTrue = L.mkIf true;
    ifFalse = L.mkIf false;
    merge = v: L.mkMerge [ v ];
    force = L.mkForce;
    order = L.mkBefore;
    defn =
      v:
      L.mkDefinition {
        file = "f";
        value = v;
      };
  };
in
{
  flake.tests.deferred-container-node = {
    # ── F1: doubly wrapped container falls back and marks `discharged = true` ──
    test-f1-container-doubly-wrapped-rows = {
      expr = {
        row1 = evalOpt n.toml [
          { a = L.mkBefore (L.mkForce { x = [ 1 ]; }); }
          {
            a = {
              x = [ 2 ];
            };
          }
        ];
        row2 = evalOpt n.toml [
          { a = L.mkForce (L.mkIf true { x.y = 1; }); }
          { a = L.mkForce { x.z = 2; }; }
        ];
        row3 = evalOpt n.toml [
          { a = L.mkBefore (L.mkForce [ 1 ]); }
          { a = [ 2 ]; }
        ];
      };
      expected = {
        row1 = "S {\"a\":{\"x\":[2]}}";
        row2 = "S {\"a\":{\"x\":{\"z\":2}}}";
        row3 = "R";
      };
    };

    # ── F2: doubly wrapped option root marks `discharged = true` at `threadedAsStep` ──
    test-f2-option-root-doubly-wrapped-rows = {
      expr = {
        row1 = evalOpt n.toml [
          (L.mkBefore (L.mkForce { c = true; }))
          { c = 3; }
        ];
        row2 = evalOpt n.toml [
          (L.mkBefore (L.mkForce { a = [ (L.mkForce 1) ]; }))
          { a = [ ]; }
        ];
      };
      expected = {
        row1 = "S {\"c\":3}";
        row2 = "S {\"a\":[]}";
      };
    };

    # ── F3: top-level freeform with order/definition around config marks `discharged = true` ──
    test-f3-freeform-config-wrappers = {
      expr = {
        afterConflict = evalFF n.toml [
          (L.mkAfter { b = false; })
          { b = 3; }
        ];
        afterList = evalFF n.toml [
          (L.mkAfter { b = [ 1 ]; })
          { b = [ 3 ]; }
        ];
        before = evalFF n.toml [
          (L.mkBefore { b = 1; })
          { b = 2; }
        ];
        order = evalFF n.toml [
          (L.mkOrder 200 { b = [ 1 ]; })
          { b = [ 2 ]; }
        ];
        defn = evalFF n.toml [
          (L.mkDefinition {
            file = "f";
            value = {
              b = 1;
            };
          })
          { c = 2; }
        ];
      };
      expected = {
        afterConflict = "S {\"b\":3}";
        afterList = "S {\"b\":[3]}";
        before = "S {\"b\":2}";
        order = "S {\"b\":[2]}";
        defn = "R";
      };
    };

    # ── F4: pre-existing keyWalk crash under doubled wrapper stays refused (no loud-to-silent move) ──
    test-f4-preexisting-keywalk-refusal-preserved = {
      expr = {
        tomlKey = evalOpt n.toml [ { a = L.mkBefore (L.mkForce { x = 1; }); } ];
        listElem = evalOpt n.toml [ { a = [ (L.mkBefore (L.mkForce { x = 1; })) ]; } ];
      };
      expected = {
        tomlKey = "R";
        listElem = "R";
      };
    };

    # ── Step-free discharge propagation (`threadedWith` single mark site: `nullOr` r/h bounds, `json`, `subRec`, `either`, `coercedTo`, `uniq`, `unique`, `addCheck`, `postFold`) ──
    test-step-free-discharged-mark-parity = {
      expr =
        let
          wrapH =
            h: v:
            if h == 0 then
              v
            else if h == 1 then
              L.mkForce v
            else if h == 2 then
              L.mkBefore (L.mkForce v)
            else if h == 3 then
              L.mkForce (L.mkBefore (L.mkForce v))
            else
              L.mkBefore (L.mkForce (L.mkBefore (L.mkForce v)));
          nullR =
            mkN: r: t:
            if r == 0 then t else mkN (nullR mkN (r - 1) t);
          subDef = gm.types.submodule {
            options.x = gm.mkOption {
              type = gm.types.int;
              default = 0;
            };
          };
          subRec =
            let
              v = gm.types.oneOf [
                gm.types.int
                (gm.types.listOf subDef)
                (gm.types.attrsOf v)
              ];
            in
            v;
          customNullOr = e: n.nullOr e // { merge = loc: defs: (n.nullOr e).merge loc defs; };
          doorNullOr = e: gm.mkOptionType (gm.types.nullOr e);
          copyNullOr = e: gm.types.nullOr e // { description = "copy"; };
          coercedLazy = n.coercedTo n.str (_: { p.q.x = 1; }) (gm.types.lazyAttrsOf n.toml);
        in
        {
          # Gate v1 F1 & F3 rows (both nixpkgs and gen `nullOr`)
          npLazyNullNullM12 = evalOpt (n.lazyAttrsOf (n.nullOr (n.nullOr n.toml))) [
            { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          npLazyNullNullM1 = evalOpt (n.lazyAttrsOf (n.nullOr (n.nullOr n.toml))) [
            { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
          ];
          npLazyNullNullForceIf = evalOpt (n.lazyAttrsOf (n.nullOr (n.nullOr n.toml))) [
            { k = L.mkForce (L.mkIf true { p.q.x = 1; }); }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          genLazyNullNullM12 = evalOpt (gm.types.lazyAttrsOf (gm.types.nullOr (gm.types.nullOr n.toml))) [
            { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          genLazyNullNullM1 = evalOpt (gm.types.lazyAttrsOf (gm.types.nullOr (gm.types.nullOr n.toml))) [
            { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
          ];
          genLazyNullNullForceIf = evalOpt (gm.types.lazyAttrsOf (gm.types.nullOr (gm.types.nullOr n.toml))) [
            { k = L.mkForce (L.mkIf true { p.q.x = 1; }); }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          # Gate map addendum: one written `nullOr` over `types.json` (`json` supplies the second)
          npLazyNullJsonM12 = evalOpt (n.lazyAttrsOf (n.nullOr n.json)) [
            { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          npLazyNullJsonM1 = evalOpt (n.lazyAttrsOf (n.nullOr n.json)) [
            { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
          ];
          # Gate map addendum: recursive union with Gen submodules in lists (served -> refused on f58cc5ca)
          genLazyNullNullSubRec = evalOpt (gm.types.lazyAttrsOf (gm.types.nullOr (gm.types.nullOr subRec))) [
            { k = L.mkBefore (L.mkForce { p.q = [ { x = 1; } ]; }); }
            {
              k = {
                p.r = [ { x = 2; } ];
              };
            }
          ];
          # r/h boundary cells on both sides of `2 <= h <= r` (TOML, JSON, Gen-sub-union)
          toml_r1_h1 = evalOpt (gm.types.lazyAttrsOf (nullR n.nullOr 1 n.toml)) [
            { k = wrapH 1 { p.q.x = 1; }; }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          toml_r1_h2 = evalOpt (gm.types.lazyAttrsOf (nullR n.nullOr 1 n.toml)) [
            { k = wrapH 2 { p.q.x = 1; }; }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          toml_r2_h1 = evalOpt (gm.types.lazyAttrsOf (nullR n.nullOr 2 n.toml)) [
            { k = wrapH 1 { p.q.x = 1; }; }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          toml_r2_h2 = evalOpt (gm.types.lazyAttrsOf (nullR n.nullOr 2 n.toml)) [
            { k = wrapH 2 { p.q.x = 1; }; }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          toml_r2_h3 = evalOpt (gm.types.lazyAttrsOf (nullR n.nullOr 2 n.toml)) [
            { k = wrapH 3 { p.q.x = 1; }; }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          toml_r3_h2 = evalOpt (gm.types.lazyAttrsOf (nullR n.nullOr 3 n.toml)) [
            { k = wrapH 2 { p.q.x = 1; }; }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          toml_r3_h3 = evalOpt (gm.types.lazyAttrsOf (nullR n.nullOr 3 n.toml)) [
            { k = wrapH 3 { p.q.x = 1; }; }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          toml_r3_h4 = evalOpt (gm.types.lazyAttrsOf (nullR n.nullOr 3 n.toml)) [
            { k = wrapH 4 { p.q.x = 1; }; }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          toml_r4_h4 = evalOpt (gm.types.lazyAttrsOf (nullR n.nullOr 4 n.toml)) [
            { k = wrapH 4 { p.q.x = 1; }; }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          json_r1_h2 = evalOpt (gm.types.lazyAttrsOf (nullR n.nullOr 1 n.json)) [
            { k = wrapH 2 { p.q.x = 1; }; }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          json_r2_h3 = evalOpt (gm.types.lazyAttrsOf (nullR n.nullOr 2 n.json)) [
            { k = wrapH 3 { p.q.x = 1; }; }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          subrec_r3_h3 = evalOpt (gm.types.lazyAttrsOf (nullR gm.types.nullOr 3 subRec)) [
            { k = wrapH 3 { p = [ { x = 1; } ]; }; }
            {
              k = {
                p = [ { x = 2; } ];
              };
            }
          ];
          # Alternate `nullOr` spellings, sites, and other step-free types
          customNullOrM12 = evalOpt (gm.types.lazyAttrsOf (customNullOr (customNullOr n.toml))) [
            { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          doorNullOrM12 = evalOpt (gm.types.lazyAttrsOf (doorNullOr (doorNullOr n.toml))) [
            { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          copyNullOrM12 = evalOpt (gm.types.lazyAttrsOf (copyNullOr (copyNullOr n.toml))) [
            { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          lazyAddCheckNullNull =
            evalOpt
              (gm.types.lazyAttrsOf (
                n.addCheck (gm.types.nullOr (n.addCheck (gm.types.nullOr n.toml) (_: true))) (_: true)
              ))
              [
                { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
                {
                  k = {
                    p.r.x = 2;
                  };
                }
              ];
          nestedLazyNullNull =
            evalOpt (gm.types.lazyAttrsOf (gm.types.lazyAttrsOf (gm.types.nullOr (gm.types.nullOr n.toml))))
              [
                { a.k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
                {
                  a.k = {
                    p.r.x = 2;
                  };
                }
              ];
          freeformNullNull = evalFF (gm.types.lazyAttrsOf (gm.types.nullOr (gm.types.nullOr n.toml))) [
            { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
            {
              k = {
                p.r.x = 2;
              };
            }
          ];
          applyNullNull = obs (
            (gm.evalModuleTree { } [
              {
                options.o = gm.mkOption {
                  type = gm.types.lazyAttrsOf (gm.types.nullOr (gm.types.nullOr n.toml));
                  apply = x: x;
                };
              }
              { config.o.k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
              {
                config.o.k = {
                  p.r.x = 2;
                };
              }
            ]).config.o
          );
          extendNullNull = obs (
            (
              (gm.evalModuleTree { } [
                {
                  options.o = gm.mkOption {
                    type = gm.types.lazyAttrsOf (gm.types.nullOr (gm.types.nullOr n.toml));
                  };
                  config.o.k = L.mkBefore (L.mkForce { p.q.x = 1; });
                }
              ]).extendModules
                {
                  modules = [
                    {
                      config.o.k = {
                        p.r.x = 2;
                      };
                    }
                  ];
                }
            ).config.o
          );
          rootNullNull = evalOpt (gm.types.nullOr (gm.types.nullOr n.toml)) [
            (L.mkBefore (L.mkForce { p.q.x = 1; }))
            { p.r.x = 2; }
          ];
          lazyEitherNull =
            evalOpt (gm.types.lazyAttrsOf (gm.types.either gm.types.int (gm.types.nullOr n.toml)))
              [
                { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
                {
                  k = {
                    p.r.x = 2;
                  };
                }
              ];
          lazyPostFoldNullNull =
            evalOpt (gm.types.lazyAttrsOf (gm.types.nullOr (gm.types.nullOr (gm.types.postFold (x: x) n.toml))))
              [
                { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
                {
                  k = {
                    p.r.x = 2;
                  };
                }
              ];
          coercedAccessorHop = evalOpt (gm.types.nullOr coercedLazy) [
            (L.mkBefore (L.mkForce { k.p.q.x = 1; }))
            { k.p.r.x = 2; }
          ];
        };
      expected = {
        npLazyNullNullM12 = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        npLazyNullNullM1 = "R";
        npLazyNullNullForceIf = "R";
        genLazyNullNullM12 = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        genLazyNullNullM1 = "R";
        genLazyNullNullForceIf = "R";
        npLazyNullJsonM12 = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        npLazyNullJsonM1 = "R";
        genLazyNullNullSubRec = "S {\"k\":{\"p\":{\"r\":[{\"x\":2}]}}}";
        toml_r1_h1 = "S {\"k\":{\"p\":{\"q\":{\"x\":1}}}}";
        toml_r1_h2 = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        toml_r2_h1 = "S {\"k\":{\"p\":{\"q\":{\"x\":1}}}}";
        toml_r2_h2 = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        toml_r2_h3 = "R";
        toml_r3_h2 = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        toml_r3_h3 = "R";
        toml_r3_h4 = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        toml_r4_h4 = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        json_r1_h2 = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        json_r2_h3 = "R";
        subrec_r3_h3 = "R";
        customNullOrM12 = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        doorNullOrM12 = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        copyNullOrM12 = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        lazyAddCheckNullNull = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        nestedLazyNullNull = "S {\"a\":{\"k\":{\"p\":{\"r\":{\"x\":2}}}}}";
        freeformNullNull = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        applyNullNull = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        extendNullNull = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        rootNullNull = "S {\"p\":{\"q\":{\"x\":1}}}";
        lazyEitherNull = "S {\"k\":{\"p\":{\"q\":{\"x\":1}}}}";
        lazyPostFoldNullNull = "S {\"k\":{\"p\":{\"q\":{\"x\":1}}}}";
        coercedAccessorHop = "R";
      };
    };

    # ── Closed-accessor & inspecting-consumer contract (no extra field on `ev`, no new arg on `ev.child`) ──
    test-closed-accessor-and-inspecting-consumer = {
      expr =
        let
          fsub = gm.types.submodule { freeformType = n.attrsOf n.anything; };
          u = gm.types.either (gm.types.attrsOf gm.types.anything) fsub;
          closedWrap =
            ty:
            ty
            // {
              mergeDefs = ty.mergeDefs // {
                threaded =
                  ev@{
                    position,
                    child,
                    containerNodes,
                  }:
                  ty.mergeDefs.threaded ev;
              };
            };
          inspectWrap =
            ty:
            ty
            // {
              mergeDefs = ty.mergeDefs // {
                threaded =
                  ev: loc: defs:
                  if
                    builtins.attrNames ev == [
                      "child"
                      "containerNodes"
                      "position"
                    ]
                  then
                    ty.mergeDefs.threaded ev loc defs
                  else
                    throw ("EXTRA_FIELDS:" + builtins.toJSON (builtins.attrNames ev));
              };
            };
        in
        {
          closedFreePlain = evalFF (closedWrap u) [ { x = 7; } ];
          closedFreeDefault = evalFF (closedWrap u) [ (L.mkDefault { x = 7; }) ];
          closedFreeForce = evalFF (closedWrap u) [ (L.mkForce { x = 7; }) ];
          closedOptBefore = evalOpt (closedWrap u) [ (L.mkBefore { x = 7; }) ];
          closedNullForce = evalOpt (gm.types.nullOr (closedWrap u)) [
            (L.mkBefore (L.mkForce { x = 7; }))
          ];
          # Hits `threadedWith`'s `mark` on `mergeDefsThreaded` directly (kills `mut-leak-ev-field`)
          closedEitherNullForce = evalOpt (gm.types.either gm.types.int (gm.types.nullOr (closedWrap u))) [
            (L.mkBefore (L.mkForce { x = 7; }))
          ];
          closedCnForce = evalOpt (gm.types.lazyAttrsOf (closedWrap (gm.types.attrsOf fsub))) [
            { k = L.mkForce { a.x = 7; }; }
          ];
          inspectFreePlain = evalFF (inspectWrap u) [ { x = 7; } ];
          inspectFreeDefault = evalFF (inspectWrap u) [ (L.mkDefault { x = 7; }) ];
          inspectNullForce = evalOpt (gm.types.nullOr (inspectWrap u)) [
            (L.mkBefore (L.mkForce { x = 7; }))
          ];
          inspectEitherNullForce = evalOpt (gm.types.either gm.types.int (gm.types.nullOr (inspectWrap u))) [
            (L.mkBefore (L.mkForce { x = 7; }))
          ];
          inspectCnForce = evalOpt (gm.types.lazyAttrsOf (inspectWrap (gm.types.attrsOf fsub))) [
            { k = L.mkForce { a.x = 7; }; }
          ];
        };
      expected = {
        closedFreePlain = "S {\"x\":7}";
        closedFreeDefault = "S {\"x\":7}";
        closedFreeForce = "S {\"x\":7}";
        closedOptBefore = "S {\"x\":7}";
        closedNullForce = "S {\"x\":7}";
        closedEitherNullForce = "S {\"x\":7}";
        closedCnForce = "S {\"k\":{\"a\":{\"x\":7}}}";
        inspectFreePlain = "S {\"x\":7}";
        inspectFreeDefault = "S {\"x\":7}";
        inspectNullForce = "S {\"x\":7}";
        inspectEitherNullForce = "S {\"x\":7}";
        inspectCnForce = "S {\"k\":{\"a\":{\"x\":7}}}";
      };
    };

    # ── Gate v1 F2: sole A->S self-reference cell (`x201` row 565) — value oracle + check oracle ──
    test-f2-row565-lazy-self-ref-value-and-check = {
      expr =
        let
          r = gm.evalModuleTree { } [
            { freeformType = n.json; }
            ({ config, ... }: { config.c = config.a or 1; })
            { config.b.b = true; }
            (
              { config, ... }:
              {
                config = {
                  a = {
                    c = {
                      b = L.mkMerge [ ];
                      a = L.mkIf (config ? a) {
                        a = 1;
                        b.c = 2;
                      };
                    };
                    b = "s";
                  };
                  c = L.mkDefault (L.mkMerge [ (throw "BOOM") ]);
                };
              }
            )
          ];
          val = removeAttrs r.config [ "_module" ];
        in
        {
          value = builtins.toJSON val;
          check = n.json.check val && r.config.c == r.config.a;
        };
      expected = {
        value = "{\"a\":{\"b\":\"s\",\"c\":{\"a\":{\"a\":1,\"b\":{\"c\":2}}}},\"b\":{\"b\":true},\"c\":{\"b\":\"s\",\"c\":{\"a\":{\"a\":1,\"b\":{\"c\":2}}}}}";
        check = true;
      };
    };

    # ── `partialAttrsOf` single-scan, `nullOr` veto, and error-order parity ──
    test-partial-attrs-of-parity = {
      expr = {
        plain = evalOpt (gm.partialAttrsOf gm.types.int) [
          { k = 1; }
          { k = 1; }
        ];
        override = evalOpt (gm.partialAttrsOf gm.types.int) [
          { k = L.mkDefault 1; }
          { k = 2; }
        ];
        emptyIf = evalOpt (gm.partialAttrsOf gm.types.int) [ { k = L.mkIf false 1; } ];
        nullNullToml = evalOpt (gm.partialAttrsOf (gm.types.nullOr (gm.types.nullOr n.toml))) [
          { k = L.mkBefore (L.mkForce { p.q.x = 1; }); }
          {
            k = {
              p.r.x = 2;
            };
          }
        ];
        lazyOfPartial = evalOpt (gm.types.lazyAttrsOf (gm.partialAttrsOf n.toml)) [
          { a.k.b = 1; }
        ];
      };
      expected = {
        plain = "S {\"k\":1}";
        override = "S {\"k\":2}";
        emptyIf = "S {\"k\":{\"_type\":\"if\",\"condition\":false,\"content\":{}}}";
        nullNullToml = "S {\"k\":{\"p\":{\"r\":{\"x\":2}}}}";
        lazyOfPartial = "S {\"a\":{\"k\":{\"b\":1}}}";
      };
    };

    # ── Mixed list (plain + doubly wrapped) in both orders — also drives `mutant-headonly` RED ──
    test-mixed-plain-and-doubly-wrapped-both-orders = {
      expr = {
        wrappedThenPlain = evalOpt n.toml [
          { a = L.mkBefore (L.mkForce { x = [ 1 ]; }); }
          {
            a = {
              x = [ 2 ];
            };
          }
        ];
        plainThenWrapped = evalOpt n.toml [
          {
            a = {
              x = [ 2 ];
            };
          }
          { a = L.mkBefore (L.mkForce { x = [ 1 ]; }); }
        ];
        listWrappedThenPlain = evalOpt n.toml [
          { a = L.mkBefore (L.mkForce [ 1 ]); }
          { a = [ 2 ]; }
        ];
        listPlainThenWrapped = evalOpt n.toml [
          { a = [ 2 ]; }
          { a = L.mkBefore (L.mkForce [ 1 ]); }
        ];
      };
      expected = {
        wrappedThenPlain = "S {\"a\":{\"x\":[2]}}";
        plainThenWrapped = "S {\"a\":{\"x\":[2]}}";
        listWrappedThenPlain = "R";
        listPlainThenWrapped = "R";
      };
    };

    # ── Mutant killers: `mutant-nocn`, `mutant-noprio`, `mutant-noempty`, `mutant-evchild` ──
    test-mutant-killers-nocn-noprio-noempty-evchild = {
      expr = {
        # Kills `mutant-nocn` (`containerNodes = false`)
        nocnNestedLazy = evalOpt (gm.types.lazyAttrsOf (gm.types.lazyAttrsOf (gm.types.attrsOf sub))) [
          { a.b.c.x = 17; }
        ];
        nocnUnionUnderLazy = evalOpt (gm.types.lazyAttrsOf (
          gm.types.attrsOf (
            gm.types.oneOf [
              gm.types.int
              (gm.types.attrsOf sub)
            ]
          )
        )) [ { a.b.c.x = 17; } ];
        # Kills `mutant-headonly` (checking `head rawDefs` instead of `all ... rawDefs`)
        headonlyDirect = obs (
          core.mergeDefsThreaded synthEv [ "o" "k" ] n.toml [
            {
              file = "a";
              value = {
                x = 1;
              };
            }
            {
              file = "b";
              value = L.mkForce { x = 2; };
            }
          ]
        );
        # Kills `mutant-noprio` (omitting `!(d ? priority)`)
        noprioDirect = obs (
          core.mergeDefsThreaded synthEv [ "o" "k" ] n.toml [
            {
              file = "a";
              value = {
                x = 1;
              };
              priority = 500;
            }
          ]
        );
        # Kills `mutant-noempty` (omitting `rawDefs != [ ]`)
        noemptyDirect = obs (core.mergeDefsThreaded synthEv [ "o" "k" ] n.toml [ ]);
        # Kills `mutant-evchild` (`child = ev.child`)
        evchildSubUnderLazy = evalOpt (gm.types.lazyAttrsOf (gm.types.attrsOf sub)) [ { a.b.x = 17; } ];
      };
      expected = {
        nocnNestedLazy = "S {\"a\":{\"b\":{\"c\":{\"x\":17}}}}";
        nocnUnionUnderLazy = "S {\"a\":{\"b\":{\"c\":{\"x\":17}}}}";
        headonlyDirect = "S {\"fromChild\":1}";
        noprioDirect = "S {\"fromChild\":1}";
        noemptyDirect = "S {\"fromChild\":1}";
        evchildSubUnderLazy = "S {\"a\":{\"b\":{\"x\":17}}}";
      };
    };

    # ── Intended move: synthetic throwing `ev.child` deferred on pure data, demanded on sub/prop ──
    test-throwing-accessor-intended-move = {
      expr = {
        pureData = obs (
          core.mergeDefsThreaded throwEv [ "o" "k" ] n.toml [
            {
              file = "a";
              value = {
                x = 1;
              };
            }
          ]
        );
        withProp = obs (
          core.mergeDefsThreaded throwEv [ "o" "k" ] n.toml [
            {
              file = "a";
              value = L.mkForce { x = 1; };
            }
          ]
        );
        withSub = obs (
          core.mergeDefsThreaded throwEv [ "o" "k" ] (gm.types.attrsOf sub) [
            {
              file = "a";
              value = {
                s.x = 1;
              };
            }
          ]
        );
      };
      expected = {
        pureData = "S {\"x\":1}";
        withProp = "R";
        withSub = "R";
      };
    };

    # ── P1: `interface.nix` `foldAt` lawful parity move (`t10.cells` row 2: R -> S =stock) ──
    test-p1-foldat-matches-stock = {
      expr =
        let
          mkF =
            e:
            L.mkOptionType {
              name = "F";
              check = builtins.isAttrs;
              merge = loc: defs: { z = e.merge (loc ++ [ "moved" ]) defs; };
              nestedTypes.elemType = e;
              inherit (e) getSubModules getSubOptions;
              substSubModules = m: mkF (e.substSubModules m);
            };
          tyG = mkF (gm.types.lazyAttrsOf (gm.types.attrsOf sub));
          tyS = mkF (n.lazyAttrsOf (n.attrsOf isub));
        in
        evalOpt tyG [ { k = { }; } ] == obs (
          (L.evalModules {
            modules = [
              { options.o = L.mkOption { type = tyS; }; }
              {
                config.o = {
                  k = { };
                };
              }
            ];
          }).config.o
        );
      expected = true;
    };

    # ── Q1/Q2/Q4: guard forcing, 5 property constructors, and error order ──
    test-q1-q2-q4-guard-properties-and-errors = {
      expr = {
        self1 = evalOptMod (n.lazyAttrsOf (n.lazyAttrsOf n.int)) [
          (c: {
            k = {
              x = 1;
              y = c.k.x + 1;
            };
          })
        ];
        self2 = evalOptMod (n.lazyAttrsOf (n.lazyAttrsOf n.int)) [
          (c: { k.x = 1; })
          (c: { k.y = c.k.x + 1; })
        ];
        selfSub =
          (gm.evalModuleTree { } [
            { options.o = gm.mkOption { type = n.lazyAttrsOf (n.attrsOf isub); }; }
            { config.o.k.a.x = 1; }
            ({ config, ... }: { config.o.k.b.x = config.o.k.a.x + 1; })
          ]).config.o.k.b.x;
        unreadThrow =
          (gm.evalModuleTree { } [
            { options.o = gm.mkOption { type = n.lazyAttrsOf (n.lazyAttrsOf n.int); }; }
            {
              config.o = {
                k.x = 1;
                j = throw "unread";
              };
            }
          ]).config.o.k.x;
        mkDefaultThrow = evalOpt (n.lazyAttrsOf (n.attrsOf n.int)) [
          { k = L.mkDefault (throw "u"); }
          { k.x = 1; }
        ];
        mkIfFalseThrow = evalOpt (n.lazyAttrsOf (n.attrsOf n.int)) [
          { k = L.mkIf false (throw "u"); }
          { k.x = 1; }
        ];
        twoF = evalOpt n.toml [
          { k = L.mkForce (L.mkIf false { x = 1; }); }
          { k = L.mkForce { x = 2; }; }
        ];
        twoBFScalar = evalOpt n.toml [ { a = L.mkBefore (L.mkForce 1); } ];
        badSiblingGoodRead =
          (gm.evalModuleTree { } [
            { options.o = gm.mkOption { type = n.lazyAttrsOf (n.attrsOf isub); }; }
            {
              config.o = {
                k.a.x = 1;
                k.b.x = "bad";
              };
            }
          ]).config.o.k.a.x;
        keyProps = lib.mapAttrs (
          _: wrap:
          evalOpt n.toml [
            {
              k = wrap { x = 1; };
              j = 1;
            }
          ]
        ) props;
      };
      expected = {
        self1 = "S {\"k\":{\"x\":1,\"y\":2}}";
        self2 = "S {\"k\":{\"x\":1,\"y\":2}}";
        selfSub = 2;
        unreadThrow = 1;
        mkDefaultThrow = "S {\"k\":{\"x\":1}}";
        mkIfFalseThrow = "S {\"k\":{\"x\":1}}";
        twoF = "S {\"k\":{\"x\":2}}";
        twoBFScalar = "S {\"a\":1}";
        badSiblingGoodRead = 1;
        keyProps = {
          ifTrue = "S {\"j\":1,\"k\":{\"x\":1}}";
          ifFalse = "S {\"j\":1}";
          merge = "S {\"j\":1,\"k\":{\"x\":1}}";
          force = "S {\"j\":1,\"k\":{\"x\":1}}";
          order = "S {\"j\":1,\"k\":{\"x\":1}}";
          defn = "S {\"j\":1,\"k\":{\"x\":1}}";
        };
      };
    };
  };
}
