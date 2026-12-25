# A SEED'S INDEX. A nesting type that states `nests.index = true` receives, on each seed `nests.entry` is
# handed, that definition's index in the list the type's fold receives: `at` below, which the fold zips with
# its own list. So a fold can tell which definition a value of its tree came from. The type asks for it; one
# that does not is handed `{ file; value; }` as before.
#
# RED: the flag unread in `childTree` (`gen`, `beside-declAt`), and unread in the export bridge `nestedTreeAt`
# (`nixpkgs`), where `entry` then meets no `index` at all.
{ genMerge, nixpkgsLib, ... }:
let
  gm = genMerge;
  t = gm.types;
  host =
    flags:
    let
      sub = t.submodule {
        options.seen = gm.mkOption { type = t.listOf t.anything; };
      };
      n = sub.nests;
      nests =
        n
        // flags
        // {
          entry =
            d:
            n.entry {
              inherit (d) file;
              value.seen = [
                (
                  builtins.mapAttrs (k: v: if k == "value" || k == "declAt" then null else v) d
                  // {
                    index = d.index or "none";
                  }
                )
              ];
            };
        };
      fold = tree: defs: {
        files = map (d: d.file) defs;
        # each seed's own record, by the file it came from
        at = builtins.listToAttrs (
          map (s: {
            name = s.file;
            value = s.index;
          }) tree.seen
        );
        handed = builtins.attrNames (removeAttrs (builtins.head tree.seen) [ "index" ]);
      };
    in
    t.defineType (
      sub
      // {
        inherit nests;
        # nixpkgs rebuilds a type that publishes a module set, and a rebuilt `submodule` keeps no `nests` of ours
        substructure = {
          declares = _: { };
          modules = null;
          rebuild = _: null;
        };
        mergeDefs = {
          __functor =
            _: loc: defs:
            fold (sub.mergeDefs loc defs) defs;
          threaded =
            ev: loc: defs:
            fold
              (ev.child {
                inherit (ev) position;
                inherit nests loc defs;
              }).config
              defs;
        };
      }
    );
  def = f: {
    _file = f;
    config.x.a = 1;
  };
  mods = [
    (def "m0")
    (def "m1")
    (def "m2")
  ];
  decl = flags: { options.x = gm.mkOption { type = host flags; }; };
  gen = flags: (gm.evalModuleTree { } ([ (decl flags) ] ++ mods)).config.x;
  nixpkgs = flags: (nixpkgsLib.evalModules { modules = [ (decl flags) ] ++ mods; }).config.x;
  # the index each file was handed is its place in the fold's own list
  agrees =
    r:
    r.at == builtins.listToAttrs (
      builtins.genList (i: {
        name = builtins.elemAt r.files i;
        value = i;
      }) (builtins.length r.files)
    );
  read = r: {
    right = agrees r;
    inherit (r) handed;
  };
in
{
  flake.tests.seed-index.test-a-type-that-asks-is-handed-each-seeds-index = {
    expr = {
      gen = read (gen {
        index = true;
      });
      nixpkgs = read (nixpkgs {
        index = true;
      });
      beside-declAt = read (gen {
        index = true;
        declAt = true;
      });
    };
    expected = {
      gen = {
        right = true;
        handed = [
          "file"
          "value"
        ];
      };
      nixpkgs = {
        right = true;
        handed = [
          "file"
          "value"
        ];
      };
      beside-declAt = {
        right = true;
        handed = [
          "declAt"
          "file"
          "value"
        ];
      };
    };
  };
  flake.tests.seed-index.test-a-type-that-does-not-ask-is-handed-none = {
    expr = {
      gen = (gen { }).at;
      nixpkgs = (nixpkgs { }).at;
    };
    expected = {
      gen = {
        m0 = "none";
        m1 = "none";
        m2 = "none";
      };
      nixpkgs = {
        m0 = "none";
        m1 = "none";
        m2 = "none";
      };
    };
  };
}
