# WHICH REFUSAL each refusing row of `../tests/step-free-one-pass.nix` is. The value plane reads `REFUSED` on gen and
# on nixpkgs there; here the text names the reader that refuses. A step-free container's element folds the definitions
# its option's passes resolved, so a property left inside a winning override reaches the element as a value: a leaf
# refuses it by type, `listOf` refuses to consume it, and a module import refuses a merge marker with nixpkgs' own text.
# None of them is "no definitions after priority resolution": the forced definition is defined.
{ genMerge, nixpkgsLib, ... }:
let
  gm = genMerge;
  T = gm.types;
  np = nixpkgsLib;
  m = v: { o = [ v ]; };
  at =
    type: defs:
    (gm.evalModuleTree { } (
      [
        {
          options.x = gm.mkOption {
            inherit type;
            default = null;
          };
        }
      ]
      ++ map (d: { x = d; }) defs
    )).config.x;
  read = v: builtins.deepSeq v null;
  # a module value, imported as a class key is
  imported =
    v:
    builtins.deepSeq
      (np.evalModules {
        modules = [
          {
            options.o = np.mkOption {
              type = np.types.listOf np.types.str;
              default = [ "cd" ];
            };
          }
          v
        ];
      }).config.o
      null;
  thrown = msg: {
    type = "ThrownError";
    inherit msg;
  };
  notString = thrown "^gen-merge: a definition for option `x' is not of the expected type: expected type 'string' but value \\{ _type = …; condition = …; content = …; \\} is of type 'set'$";
  listCannot = thrown "^gen-merge: option `x' has definitions `listOf' cannot consume \\(<unknown-file>\\)$";
  mergeMarker = thrown "^Expected a module, but found a value of type \"merge\", while trying to load a module into <unknown-file>, via option x\\.\nA module is typically loaded";
in
{
  flake.testsError.step-free-one-pass = {
    test-nullOr-str-refuses-a-condition-left-inside-an-override = {
      expr = read (at (T.nullOr T.str) [ (gm.mkForce (gm.mkIf true "x")) ]);
      expectedError = notString;
    };
    test-nested-nullOr-str-refuses-a-condition-left-inside-an-override = {
      expr = read (at (T.nullOr (T.nullOr T.str)) [ (gm.mkForce (gm.mkIf true "x")) ]);
      expectedError = notString;
    };
    # the condition's own fields reach `attrsOf int` as keys, the position nixpkgs names too
    test-nullOr-attrs-refuses-a-condition-left-inside-an-override = {
      expr = read (at (T.nullOr (T.attrsOf T.int)) [ (gm.mkForce (gm.mkIf true { a = 1; })) ]);
      expectedError = thrown "^gen-merge: a definition for option `x\\._type' is not of the expected type: expected type 'int' but value \"if\" is of type 'string'$";
    };
    test-nullOr-list-refuses-a-false-condition-left-inside-an-override = {
      expr = read (at (T.nullOr (T.listOf T.str)) [ (gm.mkForce (gm.mkIf false [ "x" ])) ]);
      expectedError = listCannot;
    };
    test-nullOr-list-refuses-a-doubled-override = {
      expr = read (
        at (T.nullOr (T.listOf T.str)) [
          (gm.mkForce (gm.mkForce [ "a" ]))
          (gm.mkForce [ "b" ])
        ]
      );
      expectedError = listCannot;
    };
    test-nullOr-list-refuses-a-merge-left-inside-an-override = {
      expr = read (
        at (T.nullOr (T.listOf T.str)) [
          (gm.mkForce (
            gm.mkMerge [
              [ "a" ]
              [ "b" ]
            ]
          ))
        ]
      );
      expectedError = listCannot;
    };
    # A merge marker inside an override is no module: the import refuses it, nixpkgs' text, at `nullOr` and nested.
    test-nullOr-module-import-refuses-a-merge-left-inside-an-override = {
      expr = imported (
        at (T.nullOr T.deferredModule) [ (gm.mkForce (gm.mkMerge [ (gm.mkIf false (m "l")) ])) ]
      );
      expectedError = mergeMarker;
    };
    test-nested-nullOr-module-import-refuses-a-merge-left-inside-an-override = {
      expr = imported (
        at (T.nullOr (T.nullOr T.deferredModule)) [ (gm.mkForce (gm.mkMerge [ (gm.mkIf false (m "l")) ])) ]
      );
      expectedError = mergeMarker;
    };
  };
}
