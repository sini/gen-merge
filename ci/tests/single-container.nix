{
  genMerge,
  genMergeCore,
  ...
}:
let
  t = genMerge.types;
  sub = t.submodule { options.x = genMerge.mkOption { type = t.int; }; };
  container = t.listOf sub;
  position = [ "k" ];
  # A node's answer differs from folding the input inline, so the value witnesses which path was taken:
  # wrapped input falls back to `n.value` ("node"), while plain input defers through `n.accessor.child`.
  fold =
    marks: type: value:
    genMergeCore.mergeDefsThreaded
      (
        {
          inherit position;
          containerNodes = true;
          child =
            q:
            if q.position == position then
              {
                value = "node";
                accessor = {
                  position = [ ];
                  containerNodes = true;
                  child =
                    inner:
                    if
                      inner.position == [
                        0
                        0
                      ]
                    then
                      { config = "deferred-node"; }
                    else
                      throw "wrong inner position";
                };
              }
            else
              throw "wrong position";
        }
        // marks
      )
      [ "p" "k" ]
      type
      [
        {
          file = "input";
          inherit value;
        }
      ];
  under = fold { under = true; };
  exact = fold { exactAt = position; };
  input = [ { x = 1; } ];
  wrappedInput = genMerge.mkForce input;
in
{
  flake.tests.single-container = {
    test-under-container = {
      expr = [
        (under container wrappedInput)
        (under container input)
      ];
      expected = [
        "node"
        [ "deferred-node" ]
      ];
    };
    test-under-null-or-adds-no-step = {
      expr = [
        (under (t.nullOr container) null)
        (under (t.nullOr container) wrappedInput)
        (under (t.nullOr container) input)
      ];
      expected = [
        null
        "node"
        [ "deferred-node" ]
      ];
    };
    test-exact-union-container = {
      expr = [
        (exact (t.either t.int container) wrappedInput)
        (exact (t.either t.int container) input)
      ];
      expected = [
        "node"
        [ "deferred-node" ]
      ];
    };
    test-under-leaf-folds-inline = {
      expr = under t.int 7;
      expected = 7;
    };
  };
}
