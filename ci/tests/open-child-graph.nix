{
  genMerge,
  genMergeCore,
  genScope,
  nixpkgsLib,
  ...
}:
let
  lib = nixpkgsLib;
  n = lib.types;
  t = genMerge.types;
  inherit (genMerge) mkOption mkIf;
  sub = t.submodule {
    options.x = mkOption {
      type = t.int;
      default = 9;
    };
  };
  run = modules: genMergeCore.evalModuleTreeExposed { inherit modules; };
  read = type: defs: run ([ { options.o = mkOption { inherit type; }; } ] ++ defs);
  count = r: builtins.length r._evaluation.allNodeIds;
  disabled = [ { config.o = mkIf false (throw "disabled"); } ];
  fn = n.functionTo sub;
  sample = {
    a.x = 3;
    b = { };
  };
  native = read (t.attrsOf sub) [ { config.o = sample; } ];
  ev = native._evaluation;
  id = genScope.mintNtaId {
    host = "module-tree";
    name = "nested";
    group = builtins.toJSON [ "o" ];
    key = builtins.toJSON [ "a" ];
  };
  compare =
    engine: types:
    let
      child = types.submodule {
        options.x = engine.mkOption {
          type = types.int;
          default = 9;
        };
      };
      transform =
        f: el:
        let
          base = n.attrsOf el;
        in
        base
        // {
          merge = loc: ds: f (base.merge loc ds);
          substSubModules = ms: transform f (el.substSubModules ms);
        };
      inputs = {
        a.x = 3;
        b = { };
        c.x = 3;
      };
      cases = {
        filtered = transform (lib.filterAttrs (_: v: v.x == 3)) child;
        ranked = transform (xs: builtins.sort (p: q: p.x > q.x) (builtins.attrValues xs)) child;
        peers = transform (
          xs:
          builtins.mapAttrs (
            _: v: v // { matches = builtins.length (builtins.filter (w: w.x == v.x) (builtins.attrValues xs)); }
          ) xs
        ) child;
        changed = transform (xs: xs // { d = xs.b; }) child;
      };
    in
    [
      {
        options = builtins.mapAttrs (_: type: engine.mkOption { inherit type; }) cases;
        config = builtins.mapAttrs (_: _: inputs) cases;
      }
    ];
in
{
  flake.tests.open-child-graph = {
    test-an-open-key-keeps-the-empty-record-selected-at-the-root = {
      expr =
        let
          leaf = t.listOf sub // {
            emptyValue.value = "written";
          };
          fn = n.functionTo leaf;
          key = t.attrsOf fn;
          get = type: (read type [ { config.o.k = _: mkIf false [ ]; } ]).config.o.k null;
        in
        [
          (get (t.either key t.int))
          (get (
            t.oneOf [
              t.int
              (t.lazyAttrsOf fn)
            ]
          ))
          (get key)
          (get (t.nullOr key))
        ];
      expected = [
        "written"
        "written"
        [ ]
        [ ]
      ];
    };
    test-only-a-demanded-empty-body-reads-the-written-empty-value = {
      expr =
        let
          leaf = t.listOf sub // {
            emptyValue.value = throw "empty body";
          };
          tree = read (t.either (t.lazyAttrsOf (n.functionTo leaf)) t.int) [
            { options.z = mkOption { type = throw "other type"; }; }
            {
              config.o = {
                bad = _: mkIf false [ ];
                good = _: [ { x = 4; } ];
                poison = throw "other key";
              };
            }
          ];
          keys = tree.config.o;
        in
        {
          names = builtins.attrNames keys;
          value = keys.good null;
          empty = (builtins.tryEval (keys.bad null)).success;
        };
      expected = {
        names = [
          "bad"
          "good"
          "poison"
        ];
        value = [ { x = 4; } ];
        empty = false;
      };
    };
    test-returned-function-folds-its-tree = {
      expr =
        let
          tree = (genMerge.evalModuleTree { } [ { options.a = mkOption { type = t.int; }; } ]).type;
        in
        (read (n.functionTo (t.either tree t.str)) [ { config.o = _: { a = 1; }; } ]).config.o null;
      expected = {
        a = 1;
      };
    };
    test-accepted-elements-survive-both-foreign-rebuilds = {
      expr =
        map
          (
            hidden:
            let
              inner =
                n.attrsOf (n.addCheck sub (v: (v.x or 0) != 7))
                // {
                  canNest = false;
                }
                // lib.optionalAttrs hidden { getSubModules = null; };
            in
            (read (n.attrsOf (n.uniq inner)) [ { config.o.g.k.x = 3; } ]).config.o.g.k.x
          )
          [
            false
            true
          ];
      expected = [
        3
        3
      ];
    };
    test-sibling-values = {
      expr = (run (compare genMerge t)).config;
      expected = (lib.evalModules { modules = compare lib n; }).config;
    };
    test-native = {
      expr = [
        (builtins.elem id ev.allNodeIds)
        (builtins.length (ev.node id).decls.seed)
        (ev.get id "result").config.x
      ];
      expected = [
        true
        1
        3
      ];
    };
    test-empty = {
      expr = [
        (count (read sub [ { } ]))
        (count (read fn [ ]))
        (count (read fn disabled))
      ];
      expected = [
        6
        2
        3
      ];
    };
    test-unselected = {
      expr = map (defs: count (read (t.either t.int fn) defs)) [
        [ { config.o = 5; } ]
        [
          { config.o = genMerge.mkDefault (throw "unused"); }
          { config.o = 5; }
        ]
      ];
      expected = [
        3
        4
      ];
    };
  }
  //
    lib.mapAttrs'
      (
        name: wrap:
        lib.nameValuePair "test-${name}" {
          expr = [
            (read (wrap sub) [ ]).config.o
            (read (t.lazyAttrsOf (wrap sub)) [ { config.o.p = mkIf false { }; } ]).config.o
            (read (wrap (t.attrsOf sub)) [ { config.o = sample; } ]).config.o
          ];
          expected = [
            { x = 9; }
            { p.x = 9; }
            {
              a.x = 3;
              b.x = 9;
            }
          ];
        }
      )
      {
        coerced = n.coercedTo n.int (x: {
          inherit x;
        });
        unique = n.uniq;
      };
}
