# `canNest`'s answer, held on the record `homedAt` returns unchanged (`lib/interface.nix`, `homedAt`'s last arm).
# `canNest` is a function of the type record alone, so the record may carry its own answer, as a gen container
# carries its element's (`lib/types.nix`, `canNest`), and the walk reads that answer where the record is asked
# again (`modules.threadedIn` asks of exactly the record `homedAt` returned).
#
# What the cells hold, over representative shapes, nixpkgs' and gen's:
#   - the held answer IS the walk's: read on the record, and walked afresh on the record without it;
#   - the homed record is the engine's own fold type and nothing a reader enumerates: the option record, its
#     `type`, `getSubOptions` and nixpkgs' docs list (`optionAttrSetToDocList`) are those of the declared type;
#   - holding the answer forces nothing earlier: a type whose unread parts throw folds as before;
#   - the merged values are unchanged.
# The nesting refusals the walk feeds keep their texts: `ci/tests-error/nesting-threaded.nix`.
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
  # the shapes nixpkgs' `pkgs.formats.json` and `.toml` state: self-referential value types
  json =
    let
      v =
        np.nullOr (
          np.oneOf [
            np.bool
            np.int
            np.float
            np.str
            np.path
            (np.attrsOf v)
            (np.listOf v)
          ]
        )
        // {
          description = "JSON value";
        };
    in
    v;
  toml =
    let
      v =
        np.oneOf [
          np.bool
          np.int
          np.float
          np.str
          np.path
          (np.attrsOf v)
          (np.listOf v)
        ]
        // {
          description = "TOML value";
        };
    in
    v;

  shapes = {
    npSubmodule = npSub;
    npAttrsOfSubmodule = np.attrsOf npSub;
    npListOfSubmodule = np.listOf npSub;
    npAttrsOfStr = np.attrsOf np.str;
    npEither = np.either np.str np.int;
    npOneOf = np.oneOf [
      np.str
      np.int
      (np.listOf np.str)
    ];
    npNullOr = np.nullOr (np.listOf np.str);
    npCoercedTo = np.coercedTo np.str (x: [ x ]) (np.listOf np.str);
    jsonSettings = np.attrsOf json;
    tomlSettings = np.attrsOf toml;
    genAttrsOfStr = t.attrsOf t.str;
    genAttrsOfSubmodule = t.attrsOf sub;
  };

  homed = s: interface.homedAt "evalModuleTree" [ "h" ] s;
  ev = s: gm.evalModuleTree { } [ { options.h = gm.mkOption { type = s; }; } ];
  all = builtins.mapAttrs (_: _: true) shapes;
in
{
  flake.tests.cannest-cache = {
    # the walk's answer on the homed record agrees with its answer on the declared record, and an answer the
    # record holds is the one the walk computes on that record without it
    test-a-held-answer-is-the-walk-s-answer = {
      expr = builtins.mapAttrs (
        _: s:
        let
          r = homed s;
        in
        interface.canNest r == interface.canNest s
        && (
          !(builtins.isAttrs r && r ? canNest) || r.canNest == interface.canNest (removeAttrs r [ "canNest" ])
        )
      ) shapes;
      expected = all;
    };
    # a record that may nest and states the opt-out (`declaresNesting = false`) is returned as it is, holding `true`
    test-a-held-may-nest-answer-is-the-walk-s-answer =
      let
        optedOut = np.coercedTo np.int (x: { inherit x; }) (np.either sub np.str) // {
          declaresNesting = false;
        };
        r = homed optedOut;
      in
      {
        expr = {
          walk = interface.canNest optedOut;
          homed = interface.canNest r;
          held = r.canNest or "none";
        };
        expected = {
          walk = true;
          homed = true;
          held = true;
        };
      };
    # below the walk's start a held record is walked again: at the walk's exhaustion it answers `true`, as the record
    # without the held answer does, so an enclosing type's answer is the one it had before (the held answer is the
    # walk's at its whole fuel, which a walk reaching the record deep does not have left)
    test-a-held-answer-is-read-only-where-the-walk-starts =
      let
        deep = k: x: if k == 0 then x else deep (k - 1) (np.listOf x);
        flat = np.either np.str np.int;
        held = homed flat;
      in
      {
        expr = {
          held = held.canNest or "none";
          at = map (k: interface.canNest (deep k held) == interface.canNest (deep k flat)) [
            1
            31
            32
            33
          ];
        };
        expected = {
          held = false;
          at = [
            true
            true
            true
            true
          ];
        };
      };
    # 1: which records `homedAt` returns holding a literal, and which literal; a record it rebuilds, completes or
    # leaves to gen (a module set, a re-homed container, a gen container) holds none
    test-the-records-returned-as-they-are-hold-the-literal = {
      expr = builtins.mapAttrs (_: s: (homed s).canNest or "none") shapes;
      expected = {
        npSubmodule = "none";
        npAttrsOfSubmodule = "none";
        npListOfSubmodule = "none";
        npAttrsOfStr = false;
        npEither = false;
        npOneOf = false;
        npNullOr = false;
        npCoercedTo = false;
        jsonSettings = "none";
        tomlSettings = "none";
        genAttrsOfStr = "none";
        genAttrsOfSubmodule = "none";
      };
    };
    # a gen container nested in a gen container is its own home (`carries`): returned as it is, the same value, with
    # no literal added; one holding a held record walks it as it walks the record without it, and `postFold`, which
    # holds its element's answer, reads the held record where its own walk starts
    test-a-nested-gen-container-is-not-copied-and-walks-a-held-element =
      let
        nested = t.attrsOf (t.listOf t.str);
        flat = np.either np.str np.int;
        held = homed flat;
      in
      {
        expr = {
          same = [ (homed nested) ] == [ nested ];
          literal = (homed nested) ? canNest;
          walk = interface.canNest nested;
          carriesHeld =
            interface.canNest (t.attrsOf (t.listOf held)) == interface.canNest (t.attrsOf (t.listOf flat));
          postFold = (t.postFold (x: x) held).canNest;
          held = held.canNest or "none";
        };
        expected = {
          same = true;
          literal = false;
          walk = false;
          carriesHeld = true;
          postFold = false;
          held = false;
        };
      };
    # nixpkgs' recursive value types (`pkgs.formats.json`'s shape): a child's walk reaches its ancestor, so no
    # record answer may stand in for walking children by fuel. The homed type terminates, answers as the declared
    # one, and answers the same at every depth below a list chain
    test-a-recursive-value-type-is-walked-by-fuel =
      let
        deep = k: x: if k == 0 then x else deep (k - 1) (np.listOf x);
        r = homed json;
      in
      {
        expr = {
          walk = interface.canNest json;
          homed = interface.canNest r;
          literal = r.canNest or "none";
          at = map (k: interface.canNest (deep k r) == interface.canNest (deep k json)) [
            1
            31
            32
            33
          ];
        };
        expected = {
          walk = true;
          homed = true;
          literal = "none";
          at = [
            true
            true
            true
            true
          ];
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
        poisoned = np.attrsOf np.str // {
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
              { config.h.a = "x"; }
            ]).config.h;
          names = builtins.isList (builtins.attrNames r);
          walked = interface.canNest r;
        };
        expected = {
          value.a = "x";
          names = true;
          walked = false;
        };
      };
    # the folds over the cached records serve nixpkgs' values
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
        coerced =
          (gm.evalModuleTree { } [
            { options.h = gm.mkOption { type = shapes.npCoercedTo; }; }
            { config.h = "x"; }
          ]).config.h;
        either =
          (gm.evalModuleTree { } [
            { options.h = gm.mkOption { type = shapes.npEither; }; }
            { config.h = 3; }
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
        coerced = [ "x" ];
        either = 3;
      };
    };
  };
}
