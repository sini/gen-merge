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
  inherit (genMerge)
    mkOption
    mkDefault
    mkForce
    mkIf
    ;
  sub = t.submodule {
    options.x = mkOption {
      type = t.int;
      default = 9;
    };
  };
  keyed =
    check: el:
    lib.mkOptionType {
      name = "keyed";
      inherit check;
      merge =
        loc: defs:
        builtins.mapAttrs (k: ds: el.merge (loc ++ [ k ]) ds) (
          builtins.zipAttrsWith (_: ds: ds) (
            map (
              d:
              builtins.mapAttrs (_: value: {
                inherit (d) file;
                inherit value;
              }) d.value
            ) defs
          )
        );
      getSubOptions = p: el.getSubOptions (p ++ [ "<name>" ]);
      inherit (el) getSubModules;
      substSubModules = ms: keyed check (el.substSubModules ms);
      nestedTypes.elemType = el;
    };
  open = keyed builtins.isAttrs sub;
  union = t.either t.int open;
  v = {
    a.x = 3;
    b = { };
  };
  row = type: values: key: { inherit type values key; };
  selected = type: row type [ v ] [ "a" ];
  choose = values: row union values [ "a" ];
  wrappers =
    lib.concatMapAttrs
      (name: wrap: {
        "${name}-defined" = selected (
          (if name == "coerced" then n.coercedTo n.str (_: { }) else wrap) (t.attrsOf sub)
        );
        "${name}-unset" = row (wrap sub) [ ] [ ];
        "${name}-disabled-element" = row (t.lazyAttrsOf (wrap sub)) [ { p = mkIf false { }; } ] [ "p" ];
      })
      {
        coerced = n.coercedTo n.int (x: {
          inherit x;
        });
        unique = n.uniq;
      };
  rows = wrappers // {
    direct = selected open;
    either = selected union;
    stock = selected (n.either n.int open);
    one-of = selected (
      t.oneOf [
        t.int
        t.str
        open
      ]
    );
    nullable = selected (t.nullOr union);
    mixed = selected (
      t.nullOr (
        n.oneOf [
          n.int
          (t.either t.str open)
        ]
      )
    );
    first = selected (t.either open open);
    second = selected (t.either (keyed (_: false) sub) open);
    unread = selected (t.either open (throw "unused alternative"));
    coerced-member = row (t.either t.str (n.coercedTo n.int (x: { inherit x; }) sub)) [ 5 ] [ ];
    nested = row (t.attrsOf union) [ { p = v; } ] [ "p" ];
    lazy = row (t.lazyAttrsOf union) [ { p = v; } ] [ "p" ];
    override = choose [
      (mkDefault 5)
      v
    ];
    ignored = choose [
      (mkDefault (throw "losing value"))
      v
    ];
    force = choose [
      5
      (mkForce v)
    ];
    disabled = choose [
      (mkIf false (throw "disabled value"))
      v
    ];
    empty = choose [ { } ];
  };
  rejecting =
    hidden:
    let
      inner =
        n.attrsOf (n.addCheck sub (v: (v.x or 0) != 7))
        // {
          canNest = false;
        }
        // lib.optionalAttrs hidden { getSubModules = null; };
    in
    {
      expr =
        (genMerge.evalModuleTree { } [
          {
            options.o = mkOption { type = n.attrsOf (n.uniq inner); };
            config.o.g.k.x = 7;
          }
        ]).config.o.g.k.x;
      expectedError = {
        type = "ThrownError";
        msg = "gen-merge: a definition for option `o[.]g[.]k' is not of type `submodule'";
      };
    };
  tests =
    extra:
    lib.concatMapAttrs (
      name:
      {
        type,
        values,
        key,
      }:
      let
        ev =
          (genMergeCore.evalModuleTreeExposed {
            modules = [
              { options.o = mkOption { inherit type; }; }
            ]
            ++ map (o: { config = { inherit o; }; }) values
            ++ extra;
          })._evaluation;
        id = genScope.mintNtaId {
          host = "module-tree";
          name = "nested";
          group = builtins.toJSON [ "o" ];
          key = builtins.toJSON key;
        };
      in
      lib.mapAttrs'
        (
          read: expr:
          lib.nameValuePair "test-${name}-${read}" {
            inherit expr;
            expectedError = {
              type = "ThrownError";
              msg = "gen-merge: graph: option `o${
                if name == "lazy" || name == "nested" then "[.]p" else ""
              }'.*folded by the foreign merge";
            };
          }
        )
        (
          {
            list = builtins.length ev.allNodeIds;
          }
          //
            lib.optionalAttrs
              (
                !(builtins.elem name [
                  "nested"
                  "lazy"
                ])
              )
              {
                node = builtins.length (ev.node id).decls.seed;
                get = builtins.attrNames (ev.get id "result");
              }
        )
    ) rows;
in
{
  flake.testsError.open-child-graph = {
    test-an-unthreadable-position-refuses-before-an-unread-list-member = {
      expr =
        let
          wrapper =
            el:
            lib.mkOptionType {
              name = "wrapped";
              check = builtins.isAttrs;
              merge = loc: ds: {
                a = el.merge (loc ++ [ "a" ]) (
                  map (d: {
                    inherit (d) file;
                    value = d.value.a;
                  }) ds
                );
              };
              inherit (el) getSubModules;
              substSubModules =
                modules:
                let
                  rebuilt = el.substSubModules modules;
                in
                wrapper (if rebuilt == null then el else rebuilt);
              nestedTypes = {
                left = el;
                rest = [ { }.missing ];
              };
            };
        in
        (genMerge.evalModuleTree { } [
          {
            options.o = mkOption { type = wrapper (n.either n.int sub); };
            config.o.a.x = 3;
          }
        ]).config.o.a.x;
      expectedError = {
        type = "ThrownError";
        msg = "gen-merge: .*at option `o': the option type `wrapped'.*nestedTypes[.]left.*cannot thread";
      };
    };
    test-stated-nonnesting-preserves-the-element-check = rejecting false;
    test-hidden-modules-preserve-the-element-check = rejecting true;
    single = tests [ ];
    multiple = tests [
      {
        options.z = mkOption {
          type = t.int;
          default = 1;
        };
      }
    ];
  };
}
