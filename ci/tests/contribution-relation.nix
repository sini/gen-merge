{ prelude, ... }:
let
  build = import ../../lib/contribution-relation.nix prelude;
  a.path = [
    "a.b"
    "c"
  ];
  b.path = [
    "a"
    "b.c"
  ];
  entry = footprint: {
    inherit footprint;
    value = throw "forced a module value";
  };
  relation = build (
    [
      (entry [
        a
        b
        a
      ])
    ]
    ++ builtins.genList (_: entry [ ]) 8
    ++ [
      (entry [ a ])
      (entry [ a ])
    ]
  );
  deps = key: relation.depMap.${key} or [ ];
in
{
  flake.tests.contribution-relation = {
    test-empty-input = {
      expr = build [ ];
      expected = {
        depMap = { };
        entryNodes = [ ];
      };
    };
    test-one-contribution-per-entry-in-input-order = {
      expr = {
        nodes = map (e: e.id) relation.entryNodes;
        locs = builtins.attrNames relation.depMap;
        contributors = map deps [
          (builtins.toJSON a.path)
          (builtins.toJSON b.path)
          "entry:1"
          "absent"
        ];
      };
      expected = {
        nodes = builtins.genList (i: "entry:${toString i}") 11;
        locs = [
          (builtins.toJSON b.path)
          (builtins.toJSON a.path)
        ];
        contributors = [
          [
            "entry:0"
            "entry:9"
            "entry:10"
          ]
          [ "entry:0" ]
          [ ]
          [ ]
        ];
      };
    };
    test-key-list-does-not-force-an-entry-id = {
      expr = builtins.attrNames (
        (import ../../lib/contribution-relation.nix (
          prelude
          // {
            imap0 = f: xs: prelude.imap0 (_: x: f (throw "forced id") x) xs;
          }
        ) [ (entry [ a ]) ]).depMap
      );
      expected = [ (builtins.toJSON a.path) ];
    };
  };
}
