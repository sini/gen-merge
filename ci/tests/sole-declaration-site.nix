# The declaration zip is used only with a second contributor to the tree.
# Check positions against the authored sets, independent of the served tree.
{ modulesShLib, ... }:
let
  L = modulesShLib;
  opt = L.mkOption {
    type = L.types.int;
    default = 7;
  };
  extra = L.mkOption { description = "also declared"; };
  first = {
    _file = "first";
    options.x = opt;
  };
  second = {
    _file = "second";
    options.x = extra;
    config.x = 9;
  };
  third = {
    _file = "third";
    options.x = L.mkOption { };
  };
  other = {
    _file = "other";
    options.unrelated = opt;
  };
  nested = {
    _file = "A";
    options.g.h.x = opt;
  };
  again = {
    _file = "B";
    options.g.h.x = extra;
  };
  group = {
    _file = "group";
    options.g.x = opt;
  };
  more = {
    _file = "more";
    options.g.y = opt;
  };
  leaf = {
    _file = "leaf";
    options.g = L.mkOption {
      type = L.types.submodule {
        options.y = L.mkOption {
          type = L.types.int;
          default = 8;
        };
      };
      default = { };
    };
  };
  names = {
    parent = opt;
    e = opt;
  };
  run = modules: (L.evalModules { inherit modules; }).options;
  read = x: { inherit (x) declarations declarationPositions value; };
  answer = key: files: sets: value: {
    inherit value;
    declarations = files;
    declarationPositions = map (builtins.unsafeGetAttrPos key) sets;
  };
  flat = ms: sources: value: {
    expr = read (run ms).x;
    expected = answer "x" (map (m: m._file) sources) (map (m: m.options) sources) value;
  };
  mixed = a: b: {
    expr =
      read
        (run [
          a
          b
        ]).g;
    expected = answer "g" [ b._file a._file ] [ b.options a.options ] {
      x = 7;
      y = 8;
    };
  };
  children =
    g:
    map read [
      g.parent
      g.e
    ];
  expectedNames = map (k: answer k [ "names" ] [ names ] 7) [
    "parent"
    "e"
  ];
in
{
  flake.tests.sole-declaration-site = {
    test-single = flat [ first ] [ first ] 7;
    test-separate = flat [ first other ] [ first ] 7;
    test-repeated = flat [ first second third ] [ third second first ] 9;
    test-flipped = flat [ third second first ] [ first second third ] 9;
    test-nested = {
      expr =
        read
          (run [
            nested
            again
          ]).g.h.x;
      expected = answer "x" [ "B" "A" ] [ again.options.g.h nested.options.g.h ] 7;
    };
    test-group-then-leaf = mixed group leaf;
    test-leaf-then-group = mixed leaf group;
    test-authored-names = {
      expr =
        children
          (run [
            {
              _file = "names";
              options.g = names;
            }
            other
          ]).g;
      expected = expectedNames;
    };
    test-authored-root-names = {
      expr = children (run [
        {
          _file = "names";
          options = names;
        }
        other
      ]);
      expected = expectedNames;
    };
    # A group publishes just its children. The error plane also demands
    # the group's own sites through the engine-owned key diagnostic.
    test-published-groupSole = {
      expr =
        builtins.attrNames
          (run [
            group
            other
          ]).g;
      expected = [ "x" ];
    };
    test-published-groupRepeat = {
      expr =
        builtins.attrNames
          (run [
            group
            more
            other
          ]).g;
      expected = [
        "x"
        "y"
      ];
    };
  };
}
