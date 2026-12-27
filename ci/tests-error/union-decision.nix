{
  modulesShLib,
  interface,
  genMergeVocab,
  ...
}:
let
  lib = modulesShLib;
  t = lib.types;
  tree =
    (t.oneOf [
      t.int
      t.str
      t.bool
      t.float
      t.path
      (t.attrsOf tree)
      (t.listOf tree)
    ])
    // {
      description = "TOML";
    };
  child = interface.homedAt "evalModuleTree" [ "p" ] (
    t.oneOf [
      t.int
      t.str
      t.bool
      t.float
      t.path
      (t.attrsOf tree)
    ]
  );
  patch =
    changes:
    (genMergeVocab.either (child // { mergeDefs = child.mergeDefs // changes; }) t.str)
    .mergeDefs.threaded
      { }
      [ "p" ]
      [
        {
          file = "def";
          value = 7;
        }
      ];
  read =
    key: a: b:
    let
      result =
        (lib.evalModules {
          modules = [
            { options.${key} = lib.mkOption { type = t.addCheck tree builtins.isAttrs; }; }
            {
              _file = "first";
              config.${key}.x = a;
            }
            {
              _file = "second";
              config.${key}.x = b;
            }
          ];
        }).config.${key};
    in
    builtins.deepSeq result result;
  fail = msg: expr: {
    inherit expr;
    expectedError = {
      type = "ThrownError";
      inherit msg;
    };
  };
in
{
  flake.testsError.union-decision = {
    test-first-demand = fail "^SECOND$" (read "p" (throw "FIRST") (throw "SECOND"));
    test-reversed-demand = fail "^FIRST$" (read "p" (throw "SECOND") (throw "FIRST"));
    test-copy-head = fail "^EDIT-HEAD$" (patch {
      headJudge = _: _: throw "EDIT-HEAD";
    });
    test-copy-threaded = fail "^EDIT-THREAD$" (patch {
      threaded =
        _: _: _:
        throw "EDIT-THREAD";
    });
    test-location =
      fail "^gen-merge: option `q[.]x' has definitions no single `either' member accepts .*"
        (read "q" 7 "s");
  };
}
