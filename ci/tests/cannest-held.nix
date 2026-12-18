# `canNest`'s answer, held on a record `homedAt` returns as it is (`lib/interface.nix`, `homedAt`'s last arms, and
# `canNest`'s held read). The walk is monotone in its fuel, so a held `true` is its answer at any fuel, and a `false` is
# held as the fuel it needs (the record's height): a walk meeting the record with less answers its exhaustion `true`,
# as it does walking the record.
#
# What the cells hold, over representative shapes, nixpkgs' and gen's:
#   - a held answer IS the walk's, at every fuel a walk can meet the record with (below foreign and gen containers);
#   - which records hold, and what: a recognised container whose element is not a leaf holds its height, a container
#     over leaves and an unrecognised record answering `false` hold nothing, an unrecognised `true` holds `true`;
#   - the homed record is the engine's own fold type and nothing a reader enumerates: the option record, its `type`,
#     `getSubOptions` and nixpkgs' docs list (`optionAttrSetToDocList`) are those of the declared type;
#   - holding the answer forces nothing earlier, and the merged values are unchanged.
{
  genMerge,
  interface,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  nl = nixpkgsLib;
  np = nl.types;

  sub = t.submodule { options.x = gm.mkOption { type = t.int; }; };
  npSub = np.submodule { options.x = nl.mkOption { type = np.int; }; };
  # the shape nixpkgs' `pkgs.formats.json` states: a self-referential value type
  json =
    let
      v =
        np.nullOr (
          np.oneOf [
            np.bool
            np.int
            np.str
            (np.attrsOf v)
            (np.listOf v)
          ]
        )
        // {
          description = "JSON value";
        };
    in
    v;
  # an unrecognised record that may nest and states the opt-out (`declaresNesting = false`): returned as it is
  optedOut = np.coercedTo np.int (x: { inherit x; }) (np.either sub np.str) // {
    declaresNesting = false;
  };

  shapes = {
    npSubmodule = npSub;
    npAttrsOfSubmodule = np.attrsOf npSub;
    npAttrsOfStr = np.attrsOf np.str;
    npListOfListOfStr = np.listOf (np.listOf np.str);
    npEither = np.either np.str np.int;
    npOneOf = np.oneOf [
      np.str
      np.int
      (np.listOf np.str)
    ];
    npNullOr = np.nullOr (np.listOf np.str);
    npCoercedTo = np.coercedTo np.str (x: [ x ]) (np.listOf np.str);
    npFunctionTo = np.functionTo (np.listOf np.str);
    jsonSettings = np.attrsOf json;
    optedOut = optedOut;
    genAttrsOfStr = t.attrsOf t.str;
    genAttrsOfSubmodule = t.attrsOf sub;
  };

  homed = s: interface.homedAt "evalModuleTree" [ "h" ] s;
  ev = s: gm.evalModuleTree { } [ { options.h = gm.mkOption { type = s; }; } ];
  # `x` `k` levels below a chain of nixpkgs' `listOf`, and of gen's
  npDeep = k: x: if k == 0 then x else npDeep (k - 1) (np.listOf x);
  genDeep = k: x: if k == 0 then x else genDeep (k - 1) (t.listOf x);
  # the depths about the walk's fuel (32): the held record met with its whole fuel, with more than its height left,
  # with exactly its height, with less, and past the walk's exhaustion
  depths = [
    0
    1
    29
    30
    31
    32
    33
  ];
  heldOf = s: (homed s).canNest or "none";
in
{
  flake.tests.cannest-held = {
    # a held height answers as the walk does at every depth it is met at: `false` with its height left, `true` below
    test-a-held-height-is-the-walk-s-answer-at-every-fuel =
      let
        s = shapes.npListOfListOfStr;
        held = homed s;
      in
      {
        expr = {
          held = held.canNest or "none";
          np = map (k: interface.canNest (npDeep k held)) depths;
          npAgrees = map (k: interface.canNest (npDeep k held) == interface.canNest (npDeep k s)) depths;
          gen = map (k: interface.canNest (genDeep k held)) depths;
          genAgrees = map (k: interface.canNest (genDeep k held) == interface.canNest (genDeep k s)) depths;
        };
        expected = {
          held.fuel = 2;
          np = [
            false
            false
            false
            false
            true
            true
            true
          ];
          npAgrees = map (_: true) depths;
          gen = [
            false
            false
            false
            false
            true
            true
            true
          ];
          genAgrees = map (_: true) depths;
        };
      };
    # a held `true` answers as the walk does at every depth
    test-a-held-true-is-the-walk-s-answer-at-every-fuel =
      let
        held = homed optedOut;
      in
      {
        expr = {
          held = held.canNest or "none";
          agrees = map (k: interface.canNest (npDeep k held) == interface.canNest (npDeep k optedOut)) depths;
          at = map (k: interface.canNest (npDeep k held)) depths;
        };
        expected = {
          held = true;
          agrees = map (_: true) depths;
          at = map (_: true) depths;
        };
      };
    # which records hold an answer, and which: the height of a recognised container whose element is not a leaf;
    # nothing for one over leaves, for an unrecognised `false`, or for a record re-homed, threaded or gen's own
    test-which-records-hold-an-answer = {
      expr = builtins.mapAttrs (
        _: s:
        let
          h = heldOf s;
        in
        if builtins.isAttrs h then h.fuel else h
      ) shapes;
      expected = {
        npSubmodule = "none";
        npAttrsOfSubmodule = "none";
        npAttrsOfStr = "none";
        npListOfListOfStr = 2;
        npEither = "none";
        npOneOf = 2;
        npNullOr = 2;
        npCoercedTo = "none";
        npFunctionTo = "none";
        jsonSettings = "none";
        optedOut = true;
        genAttrsOfStr = "none";
        genAttrsOfSubmodule = "none";
      };
    };
    # every shape: the homed record answers as the declared one, and a held answer is the walk's on the record
    # without it, at the whole fuel
    test-a-homed-record-answers-as-the-declared-one = {
      expr = builtins.mapAttrs (
        _: s:
        let
          r = homed s;
        in
        interface.canNest r == interface.canNest s
        && (
          !(builtins.isAttrs r && r ? canNest)
          || interface.canNest r == interface.canNest (removeAttrs r [ "canNest" ])
        )
      ) shapes;
      expected = builtins.mapAttrs (_: _: true) shapes;
    };
    # nixpkgs' recursive value type: the homed type terminates, and answers as the declared one at every depth
    test-a-recursive-value-type-answers-at-every-depth =
      let
        r = homed json;
      in
      {
        expr = {
          homed = interface.canNest r;
          at = map (k: interface.canNest (npDeep k r) == interface.canNest (npDeep k json)) depths;
        };
        expected = {
          homed = true;
          at = map (_: true) depths;
        };
      };
    # the option record and its `type` are the declared ones: the same names, and `type` the declared value itself
    # wherever nixpkgs' record states it (a module-set type is restated by nixpkgs' fix-up, on both engines)
    test-the-option-record-states-the-declared-type = {
      expr = builtins.mapAttrs (
        _: s:
        let
          o = (ev s).options.h;
        in
        {
          type = [ o.type ] == [ s ];
          typeNames = builtins.attrNames o.type == builtins.attrNames s;
        }
      ) shapes;
      expected = builtins.mapAttrs (_: s: {
        type =
          [ (nl.evalModules { modules = [ { options.h = nl.mkOption { type = s; }; } ]; }).options.h.type ]
          == [ s ];
        typeNames = true;
      }) shapes;
    };
    # what nixpkgs' manual reads: the docs list over the evaluation's options, and a submodule's sub-options
    test-the-docs-read-the-declared-type = {
      expr = builtins.mapAttrs (
        _: s:
        let
          docs = nl.optionAttrSetToDocList (ev s).options;
        in
        {
          names = map (d: d.name) docs;
          types = map (d: d.type or null) docs;
          subOptions = builtins.attrNames ((ev s).options.h.type.getSubOptions [ "h" ]);
        }
      ) shapes;
      expected = builtins.mapAttrs (
        _: s:
        let
          docs =
            nl.optionAttrSetToDocList
              (nl.evalModules { modules = [ { options.h = nl.mkOption { type = s; }; } ]; }).options;
        in
        {
          names = map (d: d.name) docs;
          types = map (d: d.type or null) docs;
          subOptions = builtins.attrNames (s.getSubOptions [ "h" ]);
        }
      ) shapes;
    };
    # a type whose unread parts throw folds: nothing the held answer reads is read earlier than the fold reads it
    test-holding-the-answer-forces-nothing-earlier =
      let
        poisoned = np.listOf (np.listOf np.str) // {
          description = throw "POISON-DESCRIPTION";
          getSubOptions = throw "POISON-SUBOPTIONS";
          emptyValue = throw "POISON-EMPTY";
        };
        r = homed poisoned;
      in
      {
        expr = {
          value =
            (gm.evalModuleTree { } [
              { options.h = gm.mkOption { type = poisoned; }; }
              { config.h = [ [ "x" ] ]; }
            ]).config.h;
          held = r.canNest.fuel or "none";
          walked = interface.canNest r;
        };
        expected = {
          value = [ [ "x" ] ];
          held = 2;
          walked = false;
        };
      };
    # the folds over the held records serve nixpkgs' values
    test-the-folds-serve-the-same-values = {
      expr = {
        json =
          (gm.evalModuleTree { } [
            { options.h = gm.mkOption { type = shapes.jsonSettings; }; }
            {
              config.h.a = {
                b = [
                  1
                  null
                  "x"
                ];
              };
            }
            { config.h.c = true; }
          ]).config.h;
        nested =
          (gm.evalModuleTree { } [
            { options.h = gm.mkOption { type = shapes.npListOfListOfStr; }; }
            { config.h = [ [ "x" ] ]; }
            { config.h = [ [ "y" ] ]; }
          ]).config.h;
        oneOf =
          (gm.evalModuleTree { } [
            { options.h = gm.mkOption { type = shapes.npOneOf; }; }
            { config.h = [ "z" ]; }
          ]).config.h;
      };
      expected = {
        json = {
          a.b = [
            1
            null
            "x"
          ];
          c = true;
        };
        # nixpkgs' own order (its evaluation of the same modules)
        nested = [
          [ "y" ]
          [ "x" ]
        ];
        oneOf = [ "z" ];
      };
    };
  };
}
