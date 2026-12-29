{
  genMerge,
  nixpkgsLib,
  modulesShLib,
  ...
}:
let
  l = modulesShLib;
  t = l.types;
  g = genMerge.types;
  option = type: { options.p = l.mkOption { inherit type; }; };
  publish = type: (l.evalModules { modules = [ (option type) ]; }).options.p.type;
  read =
    lib: type: values:
    (lib.evalModules {
      modules = [ (option type) ] ++ map (p: { config = { inherit p; }; }) values;
    }).config.p;
  again = type: value: read l (publish type) [ value ];
  refused = value: !(builtins.tryEval (builtins.deepSeq value true)).success;
  rejects = value: {
    expr = refused value;
    expected = true;
  };
  both =
    a: b:
    (l.evalModules {
      modules = [
        (option (t.attrsOf a))
        (option (t.attrsOf b))
        { config.p.k = bad; }
      ];
    }).config.p;
  field = l.mkOption {
    type = t.int;
    default = 0;
  };
  sub = t.submodule {
    options = {
      x = field;
      r = field;
    };
  };
  native = g.submodule {
    options = {
      x = field;
      r = field;
    };
  };
  check = type: type // { check = v: (v.r or 0) != 7; };
  verify = type: type // { verify = v: if (v.r or 0) == 7 then "bad r" else null; };
  merged = sub // {
    verify = v: if v.x == 1 && v.r == 5 then "bad pair" else null;
  };
  poison = t.uniq sub // {
    check = throw "PC";
  };
  # The intermediate container rebuilds from the unedited submodule.
  loose =
    type:
    g.attrsOf type
    // {
      inherit (sub) getSubModules;
      substSubModules = ms: g.attrsOf (sub.substSubModules ms);
      substructure = (g.attrsOf sub).substructure;
    };
  completion = genMerge.mkOptionType (verify native);
  rebuilt =
    completion
    // {
      substSubModules = _: t.int;
    }
    // (
      if completion ? substructure then
        {
          substructure = completion.substructure // {
            rebuild = _: t.int;
          };
        }
      else
        { }
    );
  nest =
    n: f: v:
    if n == 0 then v else f (nest (n - 1) f v);
  deep = n: again (nest n t.attrsOf (check sub)) (nest n (v: { k = v; }) { r = 7; });
  tag = t.attrTag { a = l.mkOption { type = check sub; }; };
  free = t.submodule { freeformType = t.attrsOf t.int; };
  bad = {
    r = 7;
  };
  pair = [
    { x = 1; }
    { r = 5; }
  ];
  whole = {
    x = 1;
    r = 5;
  };
  drop = names: type: builtins.removeAttrs type names;
  held = type: rejects (again type { a = bad; });
  remount =
    type:
    (l.evalModules {
      modules = [
        { freeformType = publish (t.attrsOf type); }
        { config.k = bad; }
      ];
    }).config.k;
in
{
  flake.tests.one-record = {
    test-door = rejects (again (genMerge.mkOptionType (check sub)) bad);
    test-door-verify = rejects (again (genMerge.mkOptionType (verify sub)) bad);
    test-retained = rejects (
      again (genMerge.mkOptionType (
        (check sub)
        // {
          functor = sub.functor // {
            name = "own";
            binOp = _: _: null;
          };
        }
      )) bad
    );
    test-rebuild-again = rejects (
      read l ((publish (t.attrsOf (check sub))).substSubModules [
        {
          options.x = field;
          options.r = field;
        }
      ]) [ { k = bad; } ]
    );
    test-check-first = rejects (both (check sub) sub);
    test-check-last = rejects (both sub (check sub));
    test-description =
      let
        value.k.x = 3;
        ty = publish (
          (t.attrsOf (check sub))
          // {
            substSubModules =
              ms:
              (t.attrsOf (sub.substSubModules ms))
              // {
                emptyValue = { inherit value; };
                description = "bolts";
              };
          }
        );
      in
      {
        expr = [
          ty.description
          ty.emptyValue.value
        ];
        expected = [
          "bolts"
          value
        ];
      };
    test-nonempty = {
      expr = (publish (t.nonEmptyListOf (check sub))).emptyValue;
      expected = { };
    };
    test-either = {
      expr = again (t.either t.int sub) 9;
      expected = 9;
    };
    test-free-root = rejects (again (check free) bad);
    test-free-below = rejects (again (t.attrsOf (verify free)) { k = bad; });
    test-null-serves = {
      expr = read l (publish (check native // { getSubModules = null; })) pair;
      expected = whole;
    };
    # An absent module set still needs the declaration file on the child.
    test-absent-file = {
      expr = map (o: o.declarations) (
        builtins.filter (o: o.name == "p.x") (
          l.optionAttrSetToDocList (
            (l.evalModules {
              modules = [ ((option (drop [ "getSubModules" ] native)) // { _file = "own.nix"; }) ];
            }).options.p.type.getSubOptions
              [ "p" ]
          )
        )
      );
      expected = [ [ "own.nix" ] ];
    };
    # Only the merged pair satisfies verify.
    test-verify-merged = {
      expr = read nixpkgsLib (publish (
        sub // { verify = v: if v.x or 0 == 1 && v.r or 0 == 5 then null else "not the pair"; }
      )) pair;
      expected = whole;
    };
    # Stock reads the carried merge without consulting verify.
    test-verify-stock-engine = rejects (
      read nixpkgsLib (publish (sub // { verify = v: if v.r == 7 then "bad r" else null; })) [ bad ]
    );
    test-check-beside-verify = rejects (read l (publish (check sub // { verify = _: null; })) [ bad ]);
    # Only the declared element states a module set.
    test-rebuilt-null = rejects (
      read nixpkgsLib (publish (
        t.attrsOf (check sub)
        // {
          substSubModules = ms: t.attrsOf (sub.substSubModules ms // { getSubModules = null; });
        }
      )) [ { k = bad; } ]
    );
    # The rebuild must throw before the missing attribute aborts evaluation.
    test-rebuild-first =
      rejects
        (publish (
          sub
          // {
            verify = _: null;
            check = { }.missing;
            substSubModules = _: throw "rebuild";
          }
        )).name;
    test-poison-verify =
      rejects
        (publish (
          t.uniq sub
          // {
            check = throw "PC";
            verify = _: null;
          }
        )).name;
    test-class-absent = {
      expr =
        (publish (
          t.attrsOf (check sub)
          // {
            substSubModules = ms: drop [ "descriptionClass" ] (t.attrsOf (sub.substSubModules ms));
          }
        )).descriptionClass;
      expected = null;
    };
    test-root-check = {
      expr = (publish (check (t.attrTag { a = l.mkOption { type = sub; }; }))).check { x = 1; };
      expected = true;
    };
    test-null-modules = rejects (again ((check native) // { getSubModules = null; }) bad);
    test-no-modules = rejects (again (builtins.removeAttrs (check native) [ "getSubModules" ]) bad);
    test-plain-list = {
      expr = again (t.listOf (check sub)) [ { x = 2; } ];
      expected = [
        {
          x = 2;
          r = 0;
        }
      ];
    };
    test-check-name = rejects (publish poison).name;
    test-check-value = rejects (read l poison [ { x = 1; } ]);
    test-nested-check = rejects (again (t.attrsOf (loose (check sub))) { k.k = bad; });
    test-nested-verify = rejects (
      again (t.attrsOf (loose merged)) {
        k.k = {
          x = 1;
          r = 5;
        };
      }
    );
    test-completion = {
      expr = read nixpkgsLib (publish rebuilt) [ 5 ];
      expected = 5;
    };
    test-depth-32 = rejects (deep 32);
    test-depth-33 = {
      expr = deep 33;
      expected = nest 33 (v: { k = v; }) {
        r = 7;
        x = 0;
      };
    };
    test-native = rejects (again (check native) bad);
    test-stock = rejects (again (check sub) bad);
    test-nullable = rejects (again (t.nullOr (check sub)) bad);
    test-list = rejects (again (t.listOf (verify sub)) [ bad ]);
    test-merged = rejects (
      read l merged [
        { x = 1; }
        { r = 5; }
      ]
    );
    test-held = held tag;
    test-held-null = held (tag // { carries.element = null; });
    test-null-payload = rejects (
      again (
        (loose ((check sub) // { getSubModules = null; }))
        // {
          functor = (g.attrsOf sub).functor // {
            payload = null;
          };
        }
      ) { k = bad; }
    );
    test-free-check = rejects (remount (check free));
    test-free-verify = rejects (remount (verify free));
  };
}
