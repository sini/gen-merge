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
