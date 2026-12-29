# THE ANSWERS A RE-HOMED RECORD HOLDS (`homedTypeAnswers`, `lib/interface.nix` `homedAt`'s rebuild arm), read by the
# value-node walk in place of a type-only predicate per node. The cost cells are the process plane's (`union-fold` in
# `tests-process.nix`) and the refusals the error plane's (`tests-error/union-fold.nix`); these are the value cells.
#
#   - LAZINESS: a sibling key the read never reaches stays unforced (l1), and an option whose held answer would refuse is
#     served while it is not read (l2).
#   - THE CENSUS: no engine reader compares whole re-homed records with `==`, or enumerates and forces their attributes,
#     on the paths the folds below reach. Read by evaluation over a copy of the engine whose re-homed records carry one
#     more field, `homedTypeCensus`, that refuses when forced: every reader that forces a whole record forces it. The
#     copy is made from `lib/` itself, each rewrite required to match its count. Its positive control is the same copy
#     with a planted reader in the key walk that enumerates a re-homed record and forces every attribute: that one
#     refuses, and the reader alone does not. REACH, stated: a comparison deciding `false` before it reaches the field
#     (by size, or at an earlier attribute) is not seen, and could not have changed its answer by this field's values.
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
  np = nixpkgsLib.types;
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
  wrapped = np.addCheck toml builtins.isAttrs;

  # ── the census's copy of the engine ──
  libDir = ../../lib;
  count = needle: text: builtins.length (lib.splitString needle text) - 1;
  rewrite =
    what: rules: text:
    if builtins.all (r: count r.from text == r.n) rules then
      builtins.replaceStrings (map (r: r.from) rules) (map (r: r.to) rules) text
    else
      throw "union-fold census: a rewrite of ${what} no longer matches lib/${what}";
  censusRule = {
    from = "homedTypeAnswers = answers;";
    to = "homedTypeAnswers = answers;\n                            homedTypeCensus = throw \"union-fold census: a whole re-homed record was forced\";";
    n = 2;
  };
  readerRule = {
    from = "        under: group: t: pos: loc: defs:\n        if !(isAttrs t) then\n";
    to = "        under: group: t: pos: loc: defs:\n        if !(isAttrs t) || t ? homedTypeAnswers && builtins.foldl' (a: n: builtins.seq t.\${n} a) false (builtins.attrNames t) then\n";
    n = 1;
  };
  inlineReaderRule = {
    from = "          let\n            n = ev.child { inherit (ev) position; };\n          in\n          mergeDefsResolved loc (";
    to = "          let\n            n = ev.child { inherit (ev) position; };\n            _ = t ? homedTypeAnswers && builtins.foldl' (a: nm: builtins.seq t.\${nm} a) false (builtins.attrNames t);\n          in\n          builtins.seq _ (mergeDefsResolved loc (";
    n = 1;
  };
  inlineReaderCloseRule = {
    from = "            child = site: n.accessor.child site;\n          } t) rawDefs\n";
    to = "            child = site: n.accessor.child site;\n          } t) rawDefs)\n";
    n = 1;
  };
  engineWith =
    {
      census,
      reader,
      inlineReader ? false,
    }:
    let
      absolute = builtins.replaceStrings [ "import ./" ] [ "import ${libDir}/" ];
      interfaceFile = builtins.toFile "interface-census.nix" (
        absolute (
          rewrite "interface.nix" (lib.optional census censusRule) (
            builtins.readFile (libDir + "/interface.nix")
          )
        )
      );
      modulesFile = builtins.toFile "modules-census.nix" (
        builtins.replaceStrings [ "import ${libDir}/interface.nix" ] [ "import ${interfaceFile}" ] (
          absolute (
            rewrite "modules.nix" (
              lib.optional reader readerRule
              ++ lib.optionals inlineReader [
                inlineReaderRule
                inlineReaderCloseRule
              ]
            ) (builtins.readFile (libDir + "/modules.nix"))
          )
        )
      );
      core = import modulesFile {
        inherit prelude;
        priority = import (libDir + "/priority.nix") { inherit prelude; };
        memo = genMemo;
        scope = genScope;
        strategies = vocab;
        types = genTypes;
        leaves = gm.types;
      };
      vocab = import (libDir + "/types.nix") {
        inherit prelude;
        types = genTypes;
        inherit core;
      };
    in
    core;
  # the folds the census reaches: the toml shape read whole (the fold and the key walk), and a self-referential `nullOr`
  folds =
    engine:
    let
      read =
        type: v:
        builtins.deepSeq
          (engine.evalModuleTree { } [
            {
              options.h = gm.mkOption { inherit type; };
              config.h = v;
            }
          ]).config.h
          true;
    in
    (builtins.tryEval (
      read wrapped {
        a.b = [
          1
          { c.d = "x"; }
        ];
        e = 1.5;
      }
      && read wrapped {
        a = gm.mkForce { b = 1; };
      }
      &&
        read
          (
            let
              v = np.nullOr (np.either np.int (np.listOf v));
            in
            v
          )
          [
            [
              1
              null
            ]
          ]
    )).success;
in
{
  flake.tests.union-fold = {
    # (l1) an unread sibling key of a re-homed toml value holding a throw is not forced by reading another key
    test-an-unread-sibling-is-not-forced = {
      expr =
        (gm.evalModuleTree { } [
          {
            options.h = gm.mkOption { type = np.attrsOf toml; };
            config.h = {
              a.x = 1;
              b.y = throw "union-fold: the unread sibling was forced";
            };
          }
        ]).config.h.a.x;
      expected = 1;
    };
    # (l2) an option whose type holds an answer that refuses when read (a member stating the engine's field in a shape
    # it does not write) is served while it is never read
    test-an-option-whose-held-answer-refuses-is-served-unread = {
      expr =
        (gm.evalModuleTree { } [
          {
            options.h = gm.mkOption {
              type =
                let
                  v = np.either (np.str // { homedTypeAnswers = { }; }) (np.either (np.attrsOf v) (np.listOf v));
                in
                v;
            };
            options.g = gm.mkOption { type = np.int; };
            config.g = 1;
            config.h.a = 1;
          }
        ]).config.g;
      expected = 1;
    };
    # the census: the copy over `lib/` as it is folds both; with the refusing field it still does, so no reader on these
    # paths forces a whole re-homed record; the planted enumerating reader forces it (the control fires), and alone it
    # does not refuse (so the control's refusal is the field's)
    test-no-engine-reader-forces-a-whole-re-homed-record = {
      expr = {
        copy = folds (engineWith {
          census = false;
          reader = false;
        });
        census = folds (engineWith {
          census = true;
          reader = false;
        });
        plantedReader = folds (engineWith {
          census = true;
          reader = true;
        });
        readerAlone = folds (engineWith {
          census = false;
          reader = true;
        });
        plantedInlineReader = folds (engineWith {
          census = true;
          reader = false;
          inlineReader = true;
        });
        inlineReaderAlone = folds (engineWith {
          census = false;
          reader = false;
          inlineReader = true;
        });
      };
      expected = {
        copy = true;
        census = true;
        plantedReader = false;
        readerAlone = true;
        plantedInlineReader = false;
        inlineReaderAlone = true;
      };
    };
  };
}
