{ genMerge, ... }:
let
  gm = genMerge;
  t = gm.types;
  at =
    type: modules:
    (gm.evalModuleTree { } ([ { options.outer.leaf = gm.mkOption { inherit type; }; } ] ++ modules))
    .config.outer.leaf;
  one = type: value: at type [ { outer.leaf = value; } ];
  constant = t.int // {
    merge = _: _: 8;
  };
  copy = t.int // {
    verify = _: null;
  };
  collect =
    verify:
    t.int
    // {
      inherit verify;
      merge = _: map (d: d.value);
    };
  redeclared =
    type: values:
    (gm.evalModuleTree { } (
      [
        { options.o = gm.mkOption { inherit type; }; }
        { options.o = gm.mkOption { inherit type; }; }
      ]
      ++ map (o: { inherit o; }) values
    )).config.o;
  ordered = t.int // {
    merge = loc: defs: {
      inherit loc;
      ordered = map (
        {
          file,
          priority,
          value,
        }:
        [
          file
          priority
          value
        ]
      ) defs;
    };
  };
  last = t.int // {
    merge = _: defs: (builtins.elemAt defs 1).value;
  };
  v2 = body: {
    __functor =
      _: _: _:
      throw "the v1 call must stay unread";
    v2 = body;
  };
  nameUnread = t.int // {
    description = throw "the fold does not read the type description";
    merge = _: _: 8;
  };
  defaultUnread =
    (gm.evalModuleTree { } [
      {
        options.outer.leaf = gm.mkOption {
          type = constant;
          default = throw "the losing default must stay unread";
        };
        config.outer.leaf = 1;
      }
    ]).config.outer.leaf;
in
{
  flake.tests.declared-leaf-merge = {
    test-declared-replacement-serves = {
      expr = one constant 1;
      expected = 8;
    };
    test-declared-passthrough-keeps-the-value = {
      expr = one (t.int // { merge = loc: defs: t.int.merge loc defs; }) 1;
      expected = 1;
    };
    test-declared-raw-replacement = {
      expr = one t.int 1;
      expected = 1;
    };
    test-declared-rebind-preserves-the-default-fold = {
      expr = at (t.int // { inherit (t.int) merge; }) [
        { outer.leaf = 1; }
        { outer.leaf = 1; }
      ];
      expected = 1;
    };
    test-declared-replacement-carries-real-location-and-plain-records = {
      expr = one (
        t.int
        // {
          merge =
            loc: defs:
            if
              loc == [
                "outer"
                "leaf"
              ]
            then
              builtins.head (map ({ file, value }: 8) defs)
            else
              3;
        }
      ) 1;
      expected = 8;
    };
    test-declared-replacement-receives-discharge-order = {
      expr = at ordered [
        {
          _file = "later.nix";
          outer.leaf = gm.mkAfter 1;
        }
        {
          _file = "earlier.nix";
          outer.leaf = gm.mkBefore 2;
        }
      ];
      expected = {
        loc = [
          "outer"
          "leaf"
        ];
        ordered = [
          [
            "earlier.nix"
            500
            2
          ]
          [
            "later.nix"
            1500
            1
          ]
        ];
      };
    };
    test-declared-replacement-folds-all-winners = {
      expr = at last [
        { outer.leaf = 1; }
        { outer.leaf = 2; }
      ];
      expected = 1;
    };
    test-declared-replacement-serves-outside-the-inherited-domain = {
      expr = [
        (one (t.int // { merge = _: _: "bad"; }) 1)
        (one (t.str // { merge = _: map (d: d.value); }) "a")
      ];
      expected = [
        "bad"
        [ "a" ]
      ];
    };
    test-declared-stated-verify-judges-each-definition = {
      expr = one (
        t.int
        // {
          verify = _: null;
          merge = _: defs: (builtins.head defs).value;
        }
      ) "x";
      expected = "x";
    };
    test-declared-v1-replacement-keeps-the-callable-receiver = {
      expr = one (
        t.int
        // {
          merge = {
            answer = 8;
            __functor =
              self: _: _:
              self.answer;
          };
        }
      ) 1;
      expected = 8;
    };
    test-redeclaration-rebuilds-the-leaf-merge = {
      expr = redeclared (collect (_: null)) [ 7 ];
      expected = 7;
    };
    test-redeclaration-keeps-default-leaf-conflicts = {
      expr =
        (builtins.tryEval (
          redeclared (collect (_: null)) [
            7
            9
          ]
        )).success;
      expected = false;
    };
    test-redeclaration-verifies-the-rebuilt-value = {
      expr = redeclared (collect (x: t.int.verify x)) [ 7 ];
      expected = 7;
    };
    test-declared-copy-alone-still-serves = {
      expr = one copy "x";
      expected = "x";
    };
    test-declared-v2-replacement-uses-its-head-and-value = {
      expr = one (
        t.int
        // {
          merge = v2 (
            { loc, defs }: {
              headError = null;
              value = loc ++ [ (builtins.head defs).value ];
              valueMeta = throw "the replacement's value metadata must stay unread";
            }
          );
        }
      ) 1;
      expected = [
        "outer"
        "leaf"
        1
      ];
    };
    test-empty-leaf-does-not-read-its-merge = {
      expr = at (
        t.int
        // {
          whenEmpty.value = 2;
          emptyValue.value = 2;
          merge = throw "unexpected merge read";
        }
      ) [ ];
      expected = 2;
    };
    test-declared-replacement-leaves-unused-inputs-unread = {
      expr = [
        (one nameUnread 1)
        defaultUnread
      ];
      expected = [
        8
        8
      ];
    };
    test-declared-gen-submodule-runs-the-leaf-replacement = {
      expr =
        (gm.evalModuleTree { } [
          { options.o = gm.mkOption { type = t.submodule { options.x = gm.mkOption { type = last; }; }; }; }
          { o.x = 1; }
          { o.x = 2; }
        ]).config.o;
      expected = {
        x = 2;
      };
    };
  }
  # Lix already equates these slots on the baseline.
  // (
    if builtins.match ".*-lix" builtins.nixVersion != null then
      { }
    else
      {
        test-independent-leaf-exports-have-distinct-merge-slots = {
          expr =
            let
              slot = _: builtins.intersectAttrs { merge = null; } (t.struct "s" { a = t.int; });
            in
            slot 0 == slot 1;
          expected = false;
        };
      }
  );
}
