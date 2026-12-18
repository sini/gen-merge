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
