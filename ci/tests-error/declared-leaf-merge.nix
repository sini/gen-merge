{ genMerge, ... }:
let
  gm = genMerge;
  t = gm.types;
  read =
    type: definitions:
    builtins.deepSeq
      (gm.evalModuleTree { } ([ { options.o = gm.mkOption { inherit type; }; } ] ++ definitions)).config.o
      null;
in
{
  flake.testsError.declared-leaf-merge = {
    test-a-bad-winner-refuses-before-the-call-without-its-file = {
      expr = read (t.int // { merge = _: _: throw "merge invocation must stay unread"; }) [
        { o = 1; }
        {
          o = gm.mkDefinition {
            file = null;
            value = "bad";
          };
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `o' is not of the expected type: expected type 'int' but value";
      };
    };
    test-the-authors-verify-refuses-the-settled-value = {
      expr = read (
        t.int
        // {
          verify = v: if v == 8 then { message = "result rejected"; } else null;
          merge = _: _: 8;
        }
      ) [ { o = 1; } ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `o' is not of the expected type: result rejected$";
      };
    };
    test-a-v2-head-refuses-without-demanding-its-value = {
      expr = read (
        t.int
        // {
          description = throw "the type description must stay unread";
          merge = {
            __functor =
              _: _: _:
              throw "the v1 call must stay unread";
            v2 = _: {
              headError = {
                message = "v2 head rejected";
              };
              value = throw "the rejected value must stay unread";
              valueMeta = throw "the rejected metadata must stay unread";
            };
          };
        }
      ) [ { o = 1; } ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `o' is not of the expected type: v2 head rejected$";
      };
    };
  };
}
