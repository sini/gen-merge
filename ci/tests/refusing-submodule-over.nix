# A SUBMODULE MINTED OVER ITS STATED CONSTRUCTION. `refusingSubmodule stated keys
# mods` mints over the constructor and argument components another library states, in place of the
# module list's seal: twins over equal arguments are one type, a differing argument or constructor two,
# and the constructor keeps the stating library's namespace. A rebuild keeps the statement and seals
# the rebuilt set beside it. `null` states nothing and mints over the module list's seal, as before.
{ genMerge, ... }:
let
  gm = genMerge;
  gt = gm.types;
  # `typeEq`, never `idOf`: a module list, and a rebuilt set, are sealed components
  mods = [ { options.a = gm.mkOption { default = 1; }; } ];
  stating = ctor: n: {
    inherit ctor;
    members = [ ];
    args = _: { inherit n; };
    sealed = [ ];
  };
  over = s: gm.refusingSubmodule s [ "config" ] mods;
  eq = gt.typeEq;
  rebuilt = t: t.substructure.rebuild mods;
in
{
  flake.tests.refusing-submodule-over = {
    test-twin-statements-mint-one-type = {
      expr = eq (over (stating "lib-a.inst" 1)) (over (stating "lib-a.inst" 1));
      expected = true;
    };
    test-a-stated-argument-decides = {
      expr = eq (over (stating "lib-a.inst" 1)) (over (stating "lib-a.inst" 2));
      expected = false;
    };
    # the mint is the stated one, spelled as stated: never `gen-merge.lib-a.inst`
    test-the-constructor-keeps-its-namespace = {
      expr =
        gt.idOf (over (stating "lib-a.inst" 1)) == (gt.mkIdentity "lib-a.inst" [ ] (_: {
          n = 1;
          specialArgs = { };
          refusedArgs = [ "config" ];
        }) [ ] "submodule").__mint.minted;
      expected = true;
    };
    test-a-statement-replaces-the-module-list-seal = {
      expr = eq (over (stating "lib-a.inst" 1)) (over null);
      expected = false;
    };
    # The null statement mints over the module list and the two remaining refused keys.
    test-null-mints-the-module-list-seal = {
      expr = (gm.refusingSubmodule null [ "config" "options" ] { }).__mint.minted;
      expected = "type:9d84ca56a30215567290b42832593d558b3d4fa8875a105b5d31ac6900d20f43";
    };
    test-a-rebuild-keeps-the-statement = {
      expr = {
        twins = gt.typeEq (rebuilt (over (stating "lib-a.inst" 1))) (
          rebuilt (over (stating "lib-a.inst" 1))
        );
        apart = gt.typeEq (rebuilt (over (stating "lib-a.inst" 1))) (
          rebuilt (over (stating "lib-a.inst" 2))
        );
      };
      expected = {
        twins = true;
        apart = false;
      };
    };
  };
}
