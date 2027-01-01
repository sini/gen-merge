{ genMerge, nixpkgsLib, ... }:
let
  gm = genMerge;
  nl = nixpkgsLib;
  np = nl.types;
  gt = gm.types;
  wrappers = {
    u = np.uniq;
    c = np.coercedTo np.int (x: [ { inherit x; } ]);
  };
  groups = [
    "u"
    "c"
    "uu"
    "uc"
    "cu"
    "cc"
  ];
  run =
    native: word:
    let
      t = if native then gt else np;
      mk = if native then gm.mkOption else nl.mkOption;
      eval = mods: if native then gm.evalModuleTree { } mods else nl.evalModules { modules = mods; };
      read =
        type: defs:
        (eval ([ { options.o = mk { inherit type; }; } ] ++ map (o: { inherit o; }) defs)).config.o;
      sub = t.submodule { options.x = mk { type = t.int; }; };
      wrap = inner: nl.foldr (letter: f: wrappers.${letter} f) inner (nl.stringToCharacters word);
      leaf = t.listOf sub;
      el = wrap (leaf // { emptyValue.value = "EL"; });
      outer = el // {
        emptyValue.value = "WR";
      };
      bomb = el // {
        emptyValue.value = throw "unread empty";
      };
      body = _: (if native then gm.mkIf else nl.mkIf) false [ ];
      call = ty: read (t.either (np.functionTo ty) t.int) [ body ];
      force =
        x:
        let
          o = builtins.tryEval (builtins.deepSeq x x);
        in
        if o.success then o.value else "REFUSED";
    in
    {
      inner = force (call el null);
      wrapper = force (call outer null);
      key = force ((read (t.either (t.attrsOf (np.functionTo outer)) t.int) [ { k = body; } ]).k null);
      unset = force (read outer [ ]);
      lazyKey = force (
        (read (t.lazyAttrsOf outer) [
          { k = (if native then gm.mkIf else nl.mkIf) false (throw "inactive"); }
        ]).k
      );
      unused = force (builtins.seq (call bomb) true);
      demanded = force (call bomb null);
      defined = force (read bomb [ [ { x = 5; } ] ]);
    };
in
{
  flake.tests.foreign-wrapper-empty = nl.genAttrs (map (w: "test-" + w) groups) (
    name:
    let
      w = nl.removePrefix "test-" name;
    in
    {
      expr = run true w;
      expected = run false w;
    }
  );
}
