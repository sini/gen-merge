# The stock-knot walk's two copies, read live at the fuel boundary on the seam's stock root (`../tests/stock-knot-copies.nix`
# pins their texts). The walk answers `true` where some path of the type's declared structure spends the fuel
# (`importedTypeWalkFuel`, 32) on a record that still wraps something, and a leaf ends it at any fuel, so a finite type
# whose deepest leaf sits at walk depth 32 keeps stock's finite text and one a level deeper is refused without its
# description. Each site is read one level either side of the boundary, so either copy edited at its boundary (the walk
# answering `true` on a leaf at fuel 0, as it once did) reds the pair at that site:
#   - `homedAt`'s B4a write (`__stockKnotProbe`, read by `v2Fold`): an option `coercedTo int toString (either sub
#     (attrsOf^n enum))`, whose `either` declares a module set it cannot thread. n = 30 puts the leaf at depth 32.
#   - `metaGuarded`'s knot arm: a root marked by a self-referential sibling (`r`), its failing position `o.k` of type
#     `either enum (attrsOf^n enum)`. n = 31 puts the leaf at depth 32 below the position.
# The texts past the boundary are pinned in full: the root frame names the option and the type's name, the below
# frame names the option root (not the position) and the position type's name.
{
  genMerge,
  modulesShLib,
  ...
}:
let
  L = modulesShLib;
  t = L.types;
  sub = genMerge.types.submodule { options.x = genMerge.mkOption { type = genMerge.types.int; }; };
  vc = t.enum [
    "a"
    "b"
  ];
  na = k: ty: if k == 0 then ty else na (k - 1) (t.attrsOf ty);
  ev =
    type: def:
    builtins.deepSeq
      (L.evalModules {
        modules = [
          {
            options.o = L.mkOption { inherit type; };
            config.o = def;
          }
        ];
      }).config.o
      null;
  atRoot = n: ev (t.coercedTo t.int toString (t.either sub (na n vc))) 7;
  knot = t.coercedTo t.int (_: "b") (t.either vc (t.attrsOf knot));
  below =
    n:
    ev (t.coercedTo t.str (_: { k = true; }) (t.either (t.attrsOf (t.either vc (na n vc))) knot)) "x";
  text = "its description is not rendered: the engine's walk of the type did not complete \\(it nests deeper than the walk's fuel of 32, or the walk refused it\\), and the description of such a type need not terminate; nor is the stock merge's message, which renders it";
in
{
  flake.testsError.stock-knot-copies = {
    test-at-the-b4a-write-a-leaf-at-the-walks-fuel-keeps-stocks-finite-text = {
      expr = atRoot 30;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `o' is not of type `\\(\\(submodule\\) or attribute set of attribute set of .*";
      };
    };
    test-at-the-b4a-write-a-type-one-level-deeper-is-refused-without-its-description = {
      expr = atRoot 31;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `o' is not of type `coercedTo'. TypeError: ${text}$";
      };
    };
    test-below-a-knot-a-leaf-at-the-walks-fuel-keeps-stocks-finite-text = {
      expr = below 31;
      expectedError = {
        type = "ThrownError";
        msg = "^A definition for option `o.k' is not of type `one of \"a\", \"b\" or attribute set of attribute set of .*";
      };
    };
    test-below-a-knot-a-type-one-level-deeper-is-refused-by-the-option-root = {
      expr = below 32;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition below option `o' is not of type `either'. TypeError: ${text}$";
      };
    };
  };
}
