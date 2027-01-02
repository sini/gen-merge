# What a collection its entries can read (`types.collectionOf`) says where it refuses. ./../tests/collection-view.nix holds that
# each refusal is catchable; these hold the words, which name the cause and the remedy.
{ genMerge, nixpkgsLib, ... }:
let
  t = genMerge.types;
  plain = t.submodule {
    options.n = genMerge.mkOption {
      type = t.int;
      default = 0;
    };
  };
  other = t.submodule {
    options.w = genMerge.mkOption {
      type = t.int;
      default = 7;
    };
  };
  reader = t.submodule (
    { s, ... }:
    {
      options.n = genMerge.mkOption {
        type = nixpkgsLib.types.raw;
        default = s;
      };
    }
  );
  ev =
    ts:
    (genMerge.evalModuleTree { } (
      [ { config.rows.c = { }; } ]
      ++ map (type: {
        _file = "decl";
        options.rows = genMerge.mkOption { inherit type; };
      }) ts
    )).config.rows.c.n;
  form = t.collectionOf {
    args = own: { s = own.raw.c.w or 0; };
    finish = r: r;
  } plain;
  none = t.collectionOf { args = _: null; } other;
  thrown = msg: {
    type = "ThrownError";
    msg = "^gen-merge: ${msg}$";
  };
  noSet = thrown "`collectionOf': `args' answered a value of type `null', where it answers the set of arguments its entries receive";
in
{
  flake.testsError.collection-view = {
    test-a-provider-answering-no-set-first = {
      expr = ev [
        none
        form
      ];
      expectedError = noSet;
    };
    test-a-provider-answering-no-set-last = {
      expr = ev [
        form
        none
      ];
      expectedError = noSet;
    };
    test-one-argument-given-by-two-declarations = {
      expr = ev [
        form
        (t.collectionOf { args = _: { s = 1; }; } other)
      ];
      expectedError = thrown "two `collectionOf' declarations of one option each give their entries the argument `s'\\. Give one of them another name";
    };
    test-two-finishes = {
      expr = ev [
        form
        (t.collectionOf {
          args = _: { };
          finish = r: r;
        } other)
      ];
      expectedError = {
        type = "ThrownError";
        msg = "two `collectionOf' types that each state a `finish'";
      };
    };
    test-an-argument-the-evaluation-supplies = {
      expr = ev [ (t.collectionOf { args = _: { config = 1; }; } plain) ];
      expectedError = thrown "`collectionOf': `args' gives `config', an argument every evaluation supplies itself, so an entry would lose its own\\. Give it another name";
    };
    test-finished-where-no-finish-is-stated = {
      expr = ev [ (t.collectionOf { args = own: { s = own.finished.c; }; } reader) ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: `collectionOf': the `finished' view was asked for, and this collection states no `finish'.*Read the `raw' view";
      };
    };
    test-a-pattern-that-takes-one-view = {
      expr = ev [ (t.collectionOf { args = { raw }: { s = raw; }; } plain) ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: `collectionOf': `args' is called with the two views `raw' and `finished', and its pattern does not take them";
      };
    };
    test-an-element-that-is-no-entry = {
      expr = ev [ (t.collectionOf { args = _: { }; } t.int) ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: `collectionOf': an entry is a submodule, or a container of one, and this element is `int'$";
      };
    };
    test-a-failing-entry-is-named-not-recursed-into = {
      expr =
        (genMerge.evalModuleTree { } [
          { config.rows.c.n = 9; }
          {
            options.rows = genMerge.mkOption {
              type = t.collectionOf {
                args = own: { s = own; };
                finish = r: r;
              } (nixpkgsLib.types.addCheck plain (v: !(v ? n)));
            };
          }
        ]).config.rows.c.n;
      expectedError = {
        type = "ThrownError";
        msg = "option `rows\\.c' is not of (the expected )?type";
      };
    };
  };
}
