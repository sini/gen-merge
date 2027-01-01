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
  admitted =
    native:
    let
      t = if native then gt else np;
      eval = mods: if native then gm.evalModuleTree { } mods else nl.evalModules { modules = mods; };
      read =
        type: defs:
        (eval ([ { options.o = nl.mkOption { inherit type; }; } ] ++ map (o: { inherit o; }) defs)).config;
      sub = t.submodule { options.p = nl.mkOption { type = t.int; }; };
      e9 = [ { p = 9; } ];
      stated = value: type: type // { emptyValue = { inherit value; }; };
      coerce = np.coercedTo np.bool (_: e9);
      fn = np.uniq (stated (_: e9) (np.functionTo (t.listOf sub)));
      nonempty = coerce (stated e9 (np.nonEmptyListOf sub));
      list = np.uniq (coerce (stated e9 (t.listOf sub)));
      rejected = np.addCheck list (v: v == [ ]);
      checked = np.addCheck list (v: if v == e9 then throw "source check" else true);
      constructor = np.addCheck (np.uniq (coerce (t.listOf sub))) (_: throw "constructor check");
      shallow = np.uniq (coerce (stated [ (throw "unread element") ] (t.listOf sub)));
      intFn = np.uniq (stated (_: [ 7 ]) (np.functionTo (t.listOf t.int)));
      bad = np.uniq (stated "outside the type" (np.functionTo (t.listOf sub)));
      throwing = np.uniq (stated (throw "unread empty") (np.functionTo (t.listOf sub)));
      cleared = np.uniq ((t.listOf sub) // { emptyValue = { }; });
      force =
        x:
        let
          r = builtins.tryEval (builtins.deepSeq x x);
        in
        if r.success then r.value else "REFUSED";
      off = nl.mkIf false (throw "inactive definition");
    in
    {
      function = force ((read fn [ ]).o null);
      nonempty = force (read nonempty [ off ]).o;
      list = force (read (t.lazyAttrsOf list) [ { k = off; } ]).o.k;
      intFunction = force ((read intFn [ ]).o null);
      intList = force (read (coerce (stated [ 7 ] (t.listOf t.int))) [ ]).o;
      outsideType = force (read bad [ ]).o;
      throwing = force (read throwing [ ]).o;
      cleared = force (read cleared [ ]).o;
      unused = force ((read checked [ ]) ? o);
      defined = force (read (np.uniq (stated (throw "unread empty") (t.listOf sub))) [ e9 ]).o;
      checkedDefined = force (read checked [ [ { p = 8; } ] ]).o;
      checkRefuses = force (read rejected [ ]).o;
      checkThrows = force (read checked [ ]).o;
      constructorDefault = force (read constructor [ ]).o;
      shallowLength = force (builtins.length (read shallow [ ]).o);
    };
in
{
  flake.tests.foreign-wrapper-empty =
    (nl.genAttrs (map (w: "test-" + w) groups) (
      name:
      let
        w = nl.removePrefix "test-" name;
      in
      {
        expr = run true w;
        expected = run false w;
      }
    ))
    // {
      test-an-unknown-constructor-can-supply-its-own-empty-value =
        let
          sub = gt.submodule {
            options.p = nl.mkOption {
              type = gt.int;
              default = 7;
            };
          };
          list = gt.listOf sub;
          e9 = [ { p = 9; } ];
          leaf = list // {
            emptyValue.value = e9;
          };
          one =
            t:
            nl.mkOptionType {
              name = "one";
              inherit (t)
                description
                descriptionClass
                check
                emptyValue
                getSubOptions
                getSubModules
                ;
              merge = nl.mergeUniqueOption {
                message = "";
                inherit (t) merge;
              };
              substSubModules = ms: one (t.substSubModules ms);
              functor = nl.defaultFunctor "one" // {
                wrapped = t;
              };
              nestedTypes.elemType = t;
            };
          custom = nl.mkOptionType {
            name = "custom";
            inherit (list)
              description
              check
              merge
              getSubOptions
              getSubModules
              substSubModules
              ;
            nestedTypes.elemType = list;
            emptyValue.value = e9;
          };
          partial = gt.submodule {
            options.p = nl.mkOption { type = gt.int; };
            options.r = nl.mkOption {
              type = gt.int;
              default = 2;
            };
          };
          dagOf =
            t:
            let
              attrs = np.attrsOf t;
            in
            nl.mkOptionType {
              name = "dagOf";
              inherit (attrs)
                description
                check
                merge
                emptyValue
                getSubOptions
                getSubModules
                ;
              substSubModules = ms: dagOf (t.substSubModules ms);
              nestedTypes.elemType = t;
            };
          mapped = builtins.mapAttrs (_: x: x) sub;
          read = type: (gm.evalModuleTree { } [ { options.o = gm.mkOption { inherit type; }; } ]).config.o;
          wrap = t: np.uniq (np.coercedTo np.bool (_: [ ]) t);
        in
        {
          expr = {
            inherited = (read (np.addCheck (np.uniq (one partial)) (x: x.p != 3))).r;
            dag = read (np.addCheck (np.uniq (dagOf sub)) (d: d.a.p == 7));
            values = map read [
              (wrap (one leaf))
              (one (one leaf))
              (one (np.uniq leaf))
              custom
            ];
            check =
              (builtins.tryEval (read (np.addCheck (np.uniq (np.uniq mapped)) (_: throw "no field position"))).p)
              .success;
          };
          expected = {
            inherited = 2;
            dag = { };
            values = [
              e9
              e9
              e9
              e9
            ];
            check = false;
          };
        };
      test-constructor-empty-does-not-ask-an-authors-check =
        let
          run =
            native:
            let
              t = if native then gt else np;
              sub = t.submodule {
                options = {
                  p = nl.mkOption { type = t.int; };
                  r = nl.mkOption {
                    type = t.int;
                    default = 2;
                  };
                };
              };
              read =
                type:
                let
                  modules = [ { options.o = nl.mkOption { inherit type; }; } ];
                in
                (if native then gm.evalModuleTree { } modules else nl.evalModules { inherit modules; }).config.o;
              twice = x: np.uniq (np.uniq x);
              check = x: x.p != 3;
              wrap = x: np.uniq (np.coercedTo np.bool (_: { }) x);
              replace =
                x:
                let
                  emptyValue.value = {
                    p = 9;
                    r = 5;
                  };
                in
                x // { inherit emptyValue; };
              edited = sub // {
                inherit (sub) getSubModules;
                emptyValue.value = {
                  p = throw "unused p";
                  r = 6;
                };
              };
              rewrite =
                x:
                (np.uniq x)
                // {
                  substSubModules = ms: (np.uniq (x.substSubModules ms)) // { emptyValue.value = "SR"; };
                };
            in
            {
              outer = (read (np.addCheck (twice sub) check)).r;
              inner = (read (wrap (np.addCheck sub check))).r;
              untouched = (read (np.addCheck (twice sub) (_: abort "unexpected default check"))).r;
              helper = (read (twice (replace sub))).r;
              otherField = (read (twice edited)).r;
              rewritten = read (np.uniq (rewrite sub));
              rewrittenList = read (np.uniq (rewrite (t.listOf sub)));
            };
          common = {
            outer = 2;
            inner = 2;
            untouched = 2;
            rewritten = "SR";
            rewrittenList = "SR";
          };
        in
        {
          expr = {
            gen = run true;
            stock = run false;
          };
          expected = {
            gen = common // {
              helper = 5;
              otherField = 6;
            };
            stock = common // {
              helper = 2;
              otherField = 2;
            };
          };
        };
      test-dcn8s-open-foreign-rebuild-divergence = {
        expr = {
          gen = admitted true;
          stock = admitted false;
        };
        expected =
          let
            e9 = [ { p = 9; } ];
            common = {
              intFunction = [ 7 ];
              intList = [ 7 ];
              outsideType = "REFUSED";
              throwing = "REFUSED";
              cleared = [ ];
              unused = true;
              defined = e9;
              checkedDefined = [ { p = 8; } ];
              checkRefuses = [ ];
              constructorDefault = [ ];
            };
          in
          {
            gen = common // {
              function = e9;
              nonempty = e9;
              list = e9;
              checkThrows = "REFUSED";
              shallowLength = 1;
            };
            stock = common // {
              function = "REFUSED";
              nonempty = "REFUSED";
              list = [ ];
              checkThrows = [ ];
              shallowLength = 0;
            };
          };
      };
    };
}
