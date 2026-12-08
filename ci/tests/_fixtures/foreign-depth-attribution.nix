# The shapes `foreign-depth-attribution.nix` (value plane) and `../../tests-error-foreign-depth-attribution.nix`
# (error plane) read: a nixpkgs `addCheck` over a gen submodule `S`, below chains of nixpkgs containers, and a
# hand-built two-position foreign container whose positions hold the same `S`. `c` is the refinement's verdict.
# Each cell evaluates option `o`, declared in `decl.nix` and defined in `def.nix`, and is read whole.
{ genMerge, nixpkgsLib }:
let
  gm = genMerge;
  np = nixpkgsLib.types;
  S = gm.types.submodule {
    options.a = gm.mkOption {
      type = gm.types.str;
      default = "x";
    };
  };
  ck = c: np.addCheck S (_: c);
  e = {
    a = "y";
  };
  kv = {
    k = e;
  };
  # A foreign container with two nesting positions, written as a stock nixpkgs container is: each key folded by
  # nixpkgs' `mergeDefinitions` at `loc ++ [ key ]`, its rebuild forwarding the module set to both positions.
  pairOf =
    l: r:
    np.mkOptionType {
      name = "pairOf";
      description = "pair";
      check = builtins.isAttrs;
      merge =
        loc: defs:
        let
          at =
            k: ty:
            let
              v =
                (nixpkgsLib.mergeDefinitions (loc ++ [ k ]) ty (
                  map (d: {
                    inherit (d) file;
                    value = d.value.${k};
                  }) (builtins.filter (d: d.value ? ${k}) defs)
                )).optionalValue;
            in
            if v ? value then { ${k} = v.value; } else { };
        in
        at "l" l // at "r" r;
      getSubModules = l.getSubModules;
      substSubModules = m: pairOf (l.substSubModules m) (r.substSubModules m);
      nestedTypes = { inherit l r; };
    };
  cell =
    { ty, d }:
    let
      v =
        (gm.evalModuleTree { } [
          {
            _file = "decl.nix";
            options.o = gm.mkOption { type = ty; };
          }
          {
            _file = "def.nix";
            config.o = d;
          }
        ]).config.o;
    in
    builtins.deepSeq v v;
  at = pos: { ${pos} = e; };
in
{
  inherit e kv;
  # one F/T pair per walked row, and the depth-1 controls
  rows = c: {
    # depth 1 below attrListOf: the refinement is a direct position
    rf = cell {
      ty = np.attrListOf (ck c);
      d = [ kv ];
    };
    d2 = cell {
      ty = np.attrListOf (np.listOf (ck c));
      d = [ { k = [ e ]; } ];
    };
    Ud2 = cell {
      ty = gm.types.attrsOf (np.attrListOf (np.listOf (ck c)));
      d = {
        j = [ { k = [ e ]; } ];
      };
    };
    fn = cell {
      ty = np.functionTo (np.listOf (ck c));
      d = _: [ e ];
    } null;
    fA = cell {
      ty = np.functionTo (np.attrListOf (ck c));
      d = _: [ kv ];
    } null;
    UfN =
      (cell {
        ty = gm.types.attrsOf (np.functionTo (np.listOf (ck c)));
        d = {
          j = _: [ e ];
        };
      }).j
        null;
    a2 = cell {
      ty = np.attrsOf (np.listOf (ck c));
      d = {
        k = [ e ];
      };
    };
    cA = cell {
      ty = np.attrListOf (np.coercedTo np.str (s: { a = s; }) (ck c));
      d = [ kv ];
    };
    aW = cell {
      ty = np.attrListOf (np.attrsOf (ck c));
      d = [ { k.k2 = e; } ];
    };
    nO = cell {
      ty = np.attrListOf (np.nullOr (ck c));
      d = [ kv ];
    };
    uq = cell {
      ty = np.attrListOf (np.unique { message = "m"; } (ck c));
      d = [ kv ];
    };
    # the refinement over a `defineType` copy of `S`
    dc = cell {
      ty = np.attrListOf (np.listOf (np.addCheck (gm.types.defineType (S // { })) (_: c)));
      d = [ { k = [ e ]; } ];
    };
  };
  # two entries at ONE key below `attrListOf` (a loc they share), at depth 1, 2 and 4: each is read through the
  # shared-loc arm, where the host's child folds it (`entriesRead`, `childFold`), not the element's own merge
  shared =
    c:
    let
      two = v: [
        { k0 = v; }
        { k0 = v; }
      ];
    in
    {
      sh1 = cell {
        ty = np.attrListOf (ck c);
        d = two e;
      };
      sh2 = cell {
        ty = np.attrListOf (np.listOf (ck c));
        d = two [ e ];
      };
      sh4 = cell {
        ty = np.attrListOf (np.listOf (np.listOf (np.listOf (ck c))));
        d = two [ [ [ e ] ] ];
      };
    };
  # the two-position container: `P1` at the option root, `P2` below `attrListOf`, `PQ` refining `l` beside a
  # `listOf S` at `r`; `pos` is the position the definition reaches
  pairs = c: pos: {
    P1 = cell {
      ty = pairOf S (ck c);
      d = at pos;
    };
    P2 = cell {
      ty = np.attrListOf (pairOf S (ck c));
      d = [ { k = at pos; } ];
    };
    PQ = cell {
      ty = pairOf (ck c) (np.listOf S);
      d = if pos == "l" then at "l" else { r = [ e ]; };
    };
  };
}
