# FORCING INCLUSION, the error-plane half of `tests/foreign-forcing-inclusion.nix`. nixpkgs reads a type's `functor`
# from the second typed declaration of an option (`mergeOptionDecls`' `typeMerge`), so there gen reads it too: autorandr's
# transform type (nixos-26.11, vendored in the value suite) declared twice aborts on the locked lib's missing
# `elemTypeFunctor`, and so does nixpkgs' own evaluation of the same declarations (the `-nixpkgs-twin` cell).
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  lib = nixpkgsLib;
  np = lib.types;
  force = v: builtins.deepSeq v null;
  matrixOf =
    n: m: elemType:
    lib.mkOptionType rec {
      name = "matrixOf";
      description = "${toString n}×${toString m} matrix of ${elemType.description}s";
      check =
        xss:
        let
          listOfSize = l: xs: lib.isList xs && lib.length xs == l;
        in
        listOfSize n xss && lib.all (xs: listOfSize m xs && lib.all elemType.check xs) xss;
      merge = lib.mergeOneOption;
      getSubOptions =
        prefix:
        elemType.getSubOptions (
          prefix
          ++ [
            "*"
            "*"
          ]
        );
      getSubModules = elemType.getSubModules;
      substSubModules = mod: matrixOf n m (elemType.substSubModules mod);
      functor = (lib.types.elemTypeFunctor "attrsWith" { inherit elemType name; });
    };
  T = np.nullOr (matrixOf 3 3 np.float);
  mods = mk: [
    { options.y = mk { type = T; }; }
    { options.y = mk { type = T; }; }
    {
      config.y = [
        [
          1.0
          0.0
          0.0
        ]
        [
          0.0
          1.0
          0.0
        ]
        [
          0.0
          0.0
          1.0
        ]
      ];
    }
  ];
  missing = {
    type = "EvalError";
    msg = "attribute 'elemTypeFunctor' missing";
  };
in
{
  flake.testsError.foreign-forcing-inclusion = {
    test-a-second-typed-declaration-reads-the-functor-and-aborts = {
      expr = force (gm.evalModuleTree { } (mods gm.mkOption)).config.y;
      expectedError = missing;
    };
    test-a-second-typed-declaration-reads-the-functor-and-aborts-nixpkgs-twin = {
      expr = force (lib.evalModules { modules = mods lib.mkOption; }).config.y;
      expectedError = missing;
    };
  };
}
