# The stock-knot refusal's walk and text are spelled twice in `lib/interface.nix`, so no binding is added where a native
# evaluation allocates: the walk at `homedAt`'s B4a write (its `__stockKnot` answer, read by `v2Fold`) and in
# `metaGuarded`'s knot arm (`walk`), the text in `v2Fold`'s refusal and in `metaGuarded`'s. This cell pins both copies
# of each in full against one stated text, so an edit to either copy alone reds it: the full text must occur exactly
# twice, and its head exactly twice, so a copy edited past its head leaves the head at two and the full text at one.
# The two refusal frames and the two walk sites are pinned once each. The source is read with its whitespace squeezed,
# since the two copies sit at different indentation.
#
# Both copies' free names (`isAttrs`, `isNesting`, `declaredWrapped`, `prelude`, `importedTypeWalkFuel`) are the
# file's top-level bindings at both sites, so two equal texts are one walk. The walk's answers at its fuel boundary are
# read live at both sites in `../tests-error/stock-knot-copies.nix`.
{ nixpkgsLib, ... }:
let
  nl = nixpkgsLib;
  flat = builtins.concatStringsSep " " (
    builtins.filter (x: builtins.isString x && x != "") (
      builtins.split "[[:space:]]+" (builtins.readFile ../../lib/interface.nix)
    )
  );
  occurrences = needle: builtins.length (nl.splitString needle flat) - 1;
  walkHead = "go = fuel: x: isAttrs x && !(isNesting x) &&";
  walk = "go = fuel: x: isAttrs x && !(isNesting x) && ( if fuel <= 0 then declaredWrapped x != [ ] else prelude.any (go (fuel - 1)) (declaredWrapped x) );";
  textHead = "its description is not rendered:";
  text = "its description is not rendered: the engine's walk of the type did not complete (it nests deeper than the walk's fuel of \${toString importedTypeWalkFuel}, or the walk refused it), and the description of such a type need not terminate; nor is the stock merge's message, which renders it";
  rootFrame = "if k then \"${text}\" else headError.message";
  belowFrame = "throw \"gen-merge: a definition below option `\${showOption args.loc}' is not of type `\${nameOf m._internal.type}'. TypeError: ${text}\"";
  b4aSite = "__stockKnot = let ${walk} in go importedTypeWalkFuel t;";
  metaSite = "walk = let ${walk} in go importedTypeWalkFuel;";
in
{
  flake.tests.stock-knot-copies = {
    test-the-walk-is-spelled-twice-in-full-and-nowhere-else = {
      expr = {
        full = occurrences walk;
        head = occurrences walkHead;
      };
      expected = {
        full = 2;
        head = 2;
      };
    };
    test-the-walk-copies-sit-at-the-b4a-write-and-the-knot-arm = {
      expr = {
        b4a = occurrences b4aSite;
        meta = occurrences metaSite;
      };
      expected = {
        b4a = 1;
        meta = 1;
      };
    };
    test-the-text-is-spelled-twice-in-full-and-nowhere-else = {
      expr = {
        full = occurrences text;
        head = occurrences textHead;
      };
      expected = {
        full = 2;
        head = 2;
      };
    };
    test-the-text-copies-sit-in-the-root-and-the-below-frames = {
      expr = {
        root = occurrences rootFrame;
        below = occurrences belowFrame;
      };
      expected = {
        root = 1;
        below = 1;
      };
    };
  };
}
