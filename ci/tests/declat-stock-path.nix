# A `//` copy of a gen nesting record stating its own `nests` (a slot departing from the one its fold was completed
# with) leaves the record, its fold and its completion as written. The engine's threaded gate (`threadedWith`) and the
# open fold (`interface.openForeign`'s element) hand a bridge accessor the record's own `nests`, its empty child too;
# the graph answers from the graph. The exported fold (`interface.bridged`) folds the constructor's tree, as nixpkgs'
# mount of the record sees it. The open root's refusals and the stock path's text and cost are
# `ci/tests-error.nix` (`nesting-threaded`) and `ci/tests-process.nix` (`declat-path-cost`).
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  nl = nixpkgsLib;
  np = nl.types;
  rd =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "R";
  ids =
    a:
    a
    // {
      merge = loc: defs: a.merge loc defs;
      substSubModules = m: ids (a.substSubModules m);
    };
  s0 = t.submodule {
    options.x = gm.mkOption {
      type = t.int;
      default = 0;
    };
    options.seen = gm.mkOption {
      type = t.listOf t.anything;
      default = [ ];
    };
  };
  # the copy's entry appends what it reads: `[null]` = the record's own tree was folded, `[]` = the constructor's
  recording = t.defineType (
    s0
    // {
      nests = s0.nests // {
        entry = d: {
          imports = [ (s0.nests.entry { inherit (d) file value; }) ];
          config.seen = [ (d.declAt or null) ];
        };
        declAt = true;
      };
    }
  );
  # a copy whose tree differs over zero definitions: its own module states `seen`
  stating = t.defineType (
    s0
    // {
      nests = s0.nests // {
        modules = s0.nests.modules ++ [ { config.seen = [ "copy" ]; } ];
      };
    }
  );
  control = t.submodule {
    options.x = gm.mkOption { type = t.int; };
    options.seen = gm.mkOption {
      type = t.listOf t.anything;
      default = [ ];
    };
    config.seen = [ null ];
  };
  ev =
    type: def:
    (gm.evalModuleTree { } [
      {
        options.h = gm.mkOption { inherit type; };
        config.h = def;
      }
    ]).config.h;
  npOpt =
    type: def:
    (nl.evalModules {
      modules = [
        {
          options.h = nl.mkOption { inherit type; };
          config.h = def;
        }
      ];
    }).config.h;
  # the fold record a copy carries, by identity against the constructor's
  sameFold =
    r:
    builtins.intersectAttrs { threaded = null; } r.mergeDefs
    == builtins.intersectAttrs { threaded = null; } s0.mergeDefs;
in
{
  flake.tests.declat-stock-path = {
    # The record is untouched: a copy departing in `nests` keeps the fold it was completed with, as a copy departing
    # nowhere does.
    test-a-copy-stating-its-own-nests-keeps-its-fold-record = {
      expr = {
        nestsOverride = sameFold (
          t.defineType (
            s0
            // {
              nests = s0.nests // {
                declAt = true;
              };
            }
          )
        );
        plainCopy = sameFold (t.defineType (s0 // { description = "x"; }));
      };
      expected = {
        nestsOverride = true;
        plainCopy = true;
      };
    };
    # The exported fold folds the constructor's tree: nixpkgs' mount of the record, at a position no fix-up
    # rebuilds (`either` states no module set) and through the record's own `merge`, reads the constructor's `seen`.
    # The control states `seen = [null]` itself and reads it through the same mount.
    test-the-exported-fold-of-a-copy-folds-the-constructors-tree = {
      expr = {
        eitherAttrs = rd (npOpt (np.attrsOf (np.either recording np.str)) { k.x = 1; }).k.seen;
        hand =
          rd
            (recording.merge
              [ "h" "k" ]
              [
                {
                  file = "f.nix";
                  value = {
                    x = 1;
                  };
                }
              ]
            ).seen;
        control = rd (npOpt (np.attrsOf (np.either control np.str)) { k.x = 1; }).k.seen;
      };
      expected = {
        eitherAttrs = [ ];
        hand = [ ];
        control = [ null ];
      };
    };
    # The empty child is the record's tree too: a key defined only under `mkIf false`, below an open root, reads the
    # copy's empty tree through the threaded gate's empty child; the graph twin reads the same.
    test-an-empty-child-below-an-open-root-folds-the-copys-tree = {
      expr = {
        openEmpty =
          rd
            (ev (ids (np.attrsOf (t.lazyAttrsOf stating))) { k.j = nl.mkIf false { x = 1; }; }).k.j.seen;
        openDefined = rd (ev (ids (np.attrsOf (t.lazyAttrsOf stating))) { k.j.x = 1; }).k.j.seen;
        graphEmpty = rd (ev (t.lazyAttrsOf stating) { j = nl.mkIf false { x = 1; }; }).j.seen;
      };
      expected = {
        openEmpty = [ "copy" ];
        openDefined = [ "copy" ];
        graphEmpty = [ "copy" ];
      };
    };
  };
}
