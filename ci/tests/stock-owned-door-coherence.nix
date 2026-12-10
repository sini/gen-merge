# Who owns a door's record decides what coherence its return states. A stock container of a gen submodule, copied
# `// { check; verify }`, is stock-owned: `deriveType` and `mkOptionType` over it state the incoherence the copy declared,
# so nixpkgs' `lib.evalModules` refuses the return where nixpkgs refuses the copy raw. A record stating gen's relation
# (`typeMergeRel`) is gen-owned and keeps the door's mark as it was. Each reading is S (served, the definition
# evaluated), R (refused) or the value served. The tests named `test-open-*` pin served rows that nixpkgs refuses: they
# are open parity defects under ADR-0039's parity-defect rule, pinned as they read so a change to them is visible, and
# not certified coherent.
# Red: with the stock-owned door stating gen's constant coherence, `test-stock-owned` and
# `test-door-over-a-stock-host-in-nixpkgs` serve their union rows in nixpkgs' engine.
{ genMerge, nixpkgsLib, ... }:
let
  gm = genMerge;
  gt = gm.types;
  nl = nixpkgsLib;
  np = nl.types;
  inherit (builtins)
    any
    attrValues
    concatMap
    deepSeq
    isAttrs
    isList
    listToAttrs
    toJSON
    tryEval
    ;
  gs = gt.submodule {
    key = "stock-owned-door-coherence-gs";
    options.a = gm.mkOption {
      type = gt.int;
      default = 0;
    };
    options.b = gm.mkOption {
      type = gt.int;
      default = 0;
    };
  };
  ns = np.submodule {
    key = "stock-owned-door-coherence-ns";
    options.a = nl.mkOption {
      type = np.int;
      default = 0;
    };
    options.b = nl.mkOption {
      type = np.int;
      default = 0;
    };
  };
  # a number judged at any depth, so one copy serves every base: the check refuses 3, the verify rejects 2
  hasN = n: v: v == n || isAttrs v && any (hasN n) (attrValues v) || isList v && any (hasN n) v;
  copy =
    t:
    t
    // {
      check = v: t.check v && !(hasN 3 v);
      verify = v: if hasN 2 v then "stock-owned-door-coherence: verify rejects 2" else null;
    };
  # a check-only copy: it states no `verify`
  checkOnly = t: t // { check = v: t.check v && !(hasN 3 v); };
  derive = t: gm.deriveType { } "stock-owned-door-coherence" t;
  sub = k: { a = k; };
  full = k: {
    a = k;
    b = 0;
  };
  # base: the declared container (copied by `copy`), where a number sits in a definition, and the value served
  bases = {
    # gen containers of a submodule, and gen containers with no module set: gen-owned
    ns1c = {
      c = gt.nullOr ns;
      w = sub;
      s = full;
    };
    gs1c = {
      c = gt.nullOr gs;
      w = sub;
      s = full;
    };
    nse = {
      c = gt.either ns gt.str;
      w = sub;
      s = full;
    };
    gse = {
      c = gt.either gs gt.str;
      w = sub;
      s = full;
    };
    gei = {
      c = gt.either gt.int gt.str;
      w = k: k;
      s = k: k;
    };
    gni = {
      c = gt.nullOr gt.int;
      w = k: k;
      s = k: k;
    };
    # stock containers of a gen submodule: stock-owned
    seg = {
      c = np.either gs np.str;
      w = sub;
      s = full;
    };
    ten = {
      c = np.attrsOf gs;
      w = k: { n = sub k; };
      s = k: { n = full k; };
    };
    # stock containers of a stock submodule, and the stock submodule itself: stock-owned
    tns = {
      c = np.attrsOf ns;
      w = k: { n = sub k; };
      s = k: { n = full k; };
    };
    bns = {
      c = ns;
      w = sub;
      s = full;
    };
    # a stock host of `deriveType`'s return of a stock copy, and a gen container stating no check witness
    h3 = {
      c = np.attrsOf (derive (copy (np.attrsOf gs)));
      w = k: { m.n = sub k; };
      s = k: { m.n = full k; };
    };
    gnw = {
      c = removeAttrs (gt.attrsOf gs) [ "_checkWitness" ];
      w = k: { n = sub k; };
      s = k: { n = full k; };
    };
    # a v2 gen container (`nullOr` of a gen submodule) stating gen's relation and no check witness
    gnn = {
      c = removeAttrs (gt.nullOr gs) [ "_checkWitness" ];
      w = sub;
      s = full;
    };
    # a stock container of a gen submodule stating an empty module set, and the same over a stock submodule (an empty
    # module set admits only `{ }`)
    topread = {
      c = np.attrsOf gs // {
        getSubModules = [ ];
      };
      w = k: { n = sub k; };
      s = k: { n = full k; };
    };
    topreadE = {
      c = np.attrsOf ns // {
        getSubModules = [ ];
      };
      w = _: { n = { }; };
      s = _: { n = { }; };
    };
    # a caller's copy over `deriveType`'s return of a stock base: it states gen's relation by inheritance
    p2 = {
      c = derive (copy (np.attrsOf gs));
      w = k: { n = sub k; };
      s = k: { n = full k; };
    };
  };
  routes = {
    raw = t: t;
    inherit derive;
    mkOptionType = gm.mkOptionType;
    defineType = gt.defineType;
    # `defineType` over its own return
    redoor = t: gt.defineType (gt.defineType t);
  };
  # the alternative (a string) admits none of the definitions
  positions = {
    root = t: t;
    npU = t: np.either t np.str;
    npL = t: np.either np.str t;
    oneOf =
      t:
      np.oneOf [
        t
        np.str
      ];
  };
  # the coherence mark nixpkgs' union reads off a member's check
  mark = t: t.check.isV2MergeCoherent or false;
  # a stock host of `D = derive (copy c)`, and where D's definition sits in it
  hosts = {
    eitherL = {
      t = d: np.either d np.int;
      w = v: v;
    };
    eitherR = {
      t = d: np.either np.int d;
      w = v: v;
    };
    listOf = {
      t = np.listOf;
      w = v: [ v ];
    };
    nullOr = {
      t = np.nullOr;
      w = v: v;
    };
  };
  # a second gen door over a stock base's `deriveType` return
  seconds = {
    derive = derive;
    verifyCopy = d: gm.mkOptionType (d // { verify = _: null; });
    defineType = gt.defineType;
  };
  engines = {
    nixpkgs =
      t: v:
      (nl.evalModules {
        modules = [
          { options.x = nl.mkOption { type = t; }; }
          { x = v; }
        ];
      }).config.x;
    gen =
      t: v:
      (gm.evalModuleTree { } [
        { options.x = gm.mkOption { type = t; }; }
        { x = v; }
      ]).config.x;
  };
  # S: served, and served the evaluated definition; R: refused; anything else is the value served, verbatim
  read =
    e: t: v: s:
    let
      o = tryEval (deepSeq (engines.${e} t v) (engines.${e} t v));
    in
    if !o.success then
      "R"
    else if o.value == s then
      "S"
    else
      toJSON o.value;
  ns3 = [
    1
    2
    3
  ];
  # base/route/position/engine/k, each base copied by `cp`
  gridBy =
    cp: bs: rs: ps: es: ks:
    listToAttrs (
      concatMap (
        b:
        concatMap (
          r:
          concatMap (
            p:
            concatMap (
              e:
              map (
                k:
                let
                  B = bases.${b};
                in
                {
                  name = "${b}/${r}/${p}/${e}/a${toString k}";
                  value = read e (positions.${p} (routes.${r} (cp B.c))) (B.w k) (B.s k);
                }
              ) ks
            ) es
          ) ps
        ) rs
      ) bs
    );
  grid = gridBy copy;
  # D/host/route/engine/k
  g3b =
    ds: hs: rs: es: ks:
    listToAttrs (
      concatMap (
        dn:
        concatMap (
          hn:
          concatMap (
            r:
            concatMap (
              e:
              map (
                k:
                let
                  B = bases.${dn};
                  H = hosts.${hn};
                in
                {
                  name = "${dn}/${hn}/${r}/${e}/a${toString k}";
                  value = read e (routes.${r} (H.t (derive (copy B.c)))) (H.w (B.w k)) (H.w (B.s k));
                }
              ) ks
            ) es
          ) rs
        ) hs
      ) ds
    );
  # D/host/twin/engine/k: the host over the copy itself, no derivation; the reference a derivation's host reads against
  # (deriveType's contract: the derivation refuses what the base refuses)
  twin =
    ds: hs: es: ks:
    listToAttrs (
      concatMap (
        dn:
        concatMap (
          hn:
          concatMap (
            e:
            map (
              k:
              let
                B = bases.${dn};
                H = hosts.${hn};
              in
              {
                name = "${dn}/${hn}/twin/${e}/a${toString k}";
                value = read e (H.t (copy B.c)) (H.w (B.w k)) (H.w (B.s k));
              }
            ) ks
          ) es
        ) hs
      ) ds
    );
  # second/position/engine/k
  second =
    ss: ps: es: ks:
    listToAttrs (
      concatMap (
        sn:
        concatMap (
          p:
          concatMap (
            e:
            map (
              k:
              let
                B = bases.ten;
              in
              {
                name = "${sn}/${p}/${e}/a${toString k}";
                value = read e (positions.${p} (seconds.${sn} (derive (copy B.c)))) (B.w k) (B.s k);
              }
            ) ks
          ) es
        ) ps
      ) ss
    );
  bothEngines = [
    "nixpkgs"
    "gen"
  ];
in
{
  flake.tests.stock-owned-door-coherence = {
    # A stock container of a gen submodule, copied `// { check; verify }`, is stock-owned: `deriveType` and `mkOptionType`
    # over it state the coherence the copy declared, so in nixpkgs' `lib.evalModules` nixpkgs' coherence guard refuses the
    # derivation where it refuses the copy raw (the stock union at the root, the stock `attrsOf` inside a union). In gen's
    # engine every route reads as raw does.
    test-stock-owned = {
      expr = grid [ "seg" "ten" ] [ "raw" "derive" "mkOptionType" ] [ "root" "npU" ] bothEngines ns3;
      expected = {
        "seg/derive/npU/gen/a1" = "R";
        "seg/derive/npU/gen/a2" = "R";
        "seg/derive/npU/gen/a3" = "R";
        "seg/derive/npU/nixpkgs/a1" = "R";
        "seg/derive/npU/nixpkgs/a2" = "R";
        "seg/derive/npU/nixpkgs/a3" = "R";
        "seg/derive/root/gen/a1" = "R";
        "seg/derive/root/gen/a2" = "R";
        "seg/derive/root/gen/a3" = "R";
        "seg/derive/root/nixpkgs/a1" = "R";
        "seg/derive/root/nixpkgs/a2" = "R";
        "seg/derive/root/nixpkgs/a3" = "R";
        "seg/mkOptionType/npU/gen/a1" = "R";
        "seg/mkOptionType/npU/gen/a2" = "R";
        "seg/mkOptionType/npU/gen/a3" = "R";
        "seg/mkOptionType/npU/nixpkgs/a1" = "R";
        "seg/mkOptionType/npU/nixpkgs/a2" = "R";
        "seg/mkOptionType/npU/nixpkgs/a3" = "R";
        "seg/mkOptionType/root/gen/a1" = "R";
        "seg/mkOptionType/root/gen/a2" = "R";
        "seg/mkOptionType/root/gen/a3" = "R";
        "seg/mkOptionType/root/nixpkgs/a1" = "R";
        "seg/mkOptionType/root/nixpkgs/a2" = "R";
        "seg/mkOptionType/root/nixpkgs/a3" = "R";
        "seg/raw/npU/gen/a1" = "R";
        "seg/raw/npU/gen/a2" = "R";
        "seg/raw/npU/gen/a3" = "R";
        "seg/raw/npU/nixpkgs/a1" = "R";
        "seg/raw/npU/nixpkgs/a2" = "R";
        "seg/raw/npU/nixpkgs/a3" = "R";
        "seg/raw/root/gen/a1" = "R";
        "seg/raw/root/gen/a2" = "R";
        "seg/raw/root/gen/a3" = "R";
        "seg/raw/root/nixpkgs/a1" = "R";
        "seg/raw/root/nixpkgs/a2" = "R";
        "seg/raw/root/nixpkgs/a3" = "R";
        "ten/derive/npU/gen/a1" = "S";
        "ten/derive/npU/gen/a2" = "R";
        "ten/derive/npU/gen/a3" = "R";
        "ten/derive/npU/nixpkgs/a1" = "R";
        "ten/derive/npU/nixpkgs/a2" = "R";
        "ten/derive/npU/nixpkgs/a3" = "R";
        "ten/derive/root/gen/a1" = "S";
        "ten/derive/root/gen/a2" = "R";
        "ten/derive/root/gen/a3" = "R";
        "ten/derive/root/nixpkgs/a1" = "S";
        "ten/derive/root/nixpkgs/a2" = "R";
        "ten/derive/root/nixpkgs/a3" = "R";
        "ten/mkOptionType/npU/gen/a1" = "S";
        "ten/mkOptionType/npU/gen/a2" = "R";
        "ten/mkOptionType/npU/gen/a3" = "R";
        "ten/mkOptionType/npU/nixpkgs/a1" = "R";
        "ten/mkOptionType/npU/nixpkgs/a2" = "R";
        "ten/mkOptionType/npU/nixpkgs/a3" = "R";
        "ten/mkOptionType/root/gen/a1" = "S";
        "ten/mkOptionType/root/gen/a2" = "R";
        "ten/mkOptionType/root/gen/a3" = "R";
        "ten/mkOptionType/root/nixpkgs/a1" = "S";
        "ten/mkOptionType/root/nixpkgs/a2" = "R";
        "ten/mkOptionType/root/nixpkgs/a3" = "R";
        "ten/raw/npU/gen/a1" = "S";
        "ten/raw/npU/gen/a2" = "R";
        "ten/raw/npU/gen/a3" = "R";
        "ten/raw/npU/nixpkgs/a1" = "R";
        "ten/raw/npU/nixpkgs/a2" = "R";
        "ten/raw/npU/nixpkgs/a3" = "R";
        "ten/raw/root/gen/a1" = "S";
        "ten/raw/root/gen/a2" = "R";
        "ten/raw/root/gen/a3" = "R";
        "ten/raw/root/nixpkgs/a1" = "S";
        "ten/raw/root/nixpkgs/a2" = "S";
        "ten/raw/root/nixpkgs/a3" = "S";
      };
    };
    # A door over a stock host of a derivation reads as the host raw in gen's engine, whichever owner the derivation's base
    # has and on either side of the union. Red: with gen-owned records routed to `rebuildClosed.declared` as well (both
    # sites in `types.nix`), a gen container's derivation states its declared incoherence, the six `ns1c` union rows at a1
    # refuse in gen's engine, and four `test-open-*` tests red too (copy-over-a-stock-derivation, door-over-a-stock-host-of-a-gen-copy, gen-owned-container-copy, second-gen-door).
    test-door-over-a-stock-host-in-gen = {
      expr = g3b [
        "ns1c"
        "gs1c"
        "ten"
      ] [ "eitherL" "eitherR" "listOf" "nullOr" ] [ "raw" "mkOptionType" "defineType" ] [ "gen" ] [ 1 2 ];
      expected = {
        "gs1c/eitherL/defineType/gen/a1" = "S";
        "gs1c/eitherL/defineType/gen/a2" = "R";
        "gs1c/eitherL/mkOptionType/gen/a1" = "S";
        "gs1c/eitherL/mkOptionType/gen/a2" = "R";
        "gs1c/eitherL/raw/gen/a1" = "S";
        "gs1c/eitherL/raw/gen/a2" = "R";
        "gs1c/eitherR/defineType/gen/a1" = "S";
        "gs1c/eitherR/defineType/gen/a2" = "R";
        "gs1c/eitherR/mkOptionType/gen/a1" = "S";
        "gs1c/eitherR/mkOptionType/gen/a2" = "R";
        "gs1c/eitherR/raw/gen/a1" = "S";
        "gs1c/eitherR/raw/gen/a2" = "R";
        "gs1c/listOf/defineType/gen/a1" = "S";
        "gs1c/listOf/defineType/gen/a2" = "R";
        "gs1c/listOf/mkOptionType/gen/a1" = "S";
        "gs1c/listOf/mkOptionType/gen/a2" = "R";
        "gs1c/listOf/raw/gen/a1" = "S";
        "gs1c/listOf/raw/gen/a2" = "R";
        "gs1c/nullOr/defineType/gen/a1" = "S";
        "gs1c/nullOr/defineType/gen/a2" = "R";
        "gs1c/nullOr/mkOptionType/gen/a1" = "S";
        "gs1c/nullOr/mkOptionType/gen/a2" = "R";
        "gs1c/nullOr/raw/gen/a1" = "S";
        "gs1c/nullOr/raw/gen/a2" = "R";
        "ns1c/eitherL/defineType/gen/a1" = "S";
        "ns1c/eitherL/defineType/gen/a2" = "R";
        "ns1c/eitherL/mkOptionType/gen/a1" = "S";
        "ns1c/eitherL/mkOptionType/gen/a2" = "R";
        "ns1c/eitherL/raw/gen/a1" = "S";
        "ns1c/eitherL/raw/gen/a2" = "R";
        "ns1c/eitherR/defineType/gen/a1" = "S";
        "ns1c/eitherR/defineType/gen/a2" = "R";
        "ns1c/eitherR/mkOptionType/gen/a1" = "S";
        "ns1c/eitherR/mkOptionType/gen/a2" = "R";
        "ns1c/eitherR/raw/gen/a1" = "S";
        "ns1c/eitherR/raw/gen/a2" = "R";
        "ns1c/listOf/defineType/gen/a1" = "S";
        "ns1c/listOf/defineType/gen/a2" = "R";
        "ns1c/listOf/mkOptionType/gen/a1" = "S";
        "ns1c/listOf/mkOptionType/gen/a2" = "R";
        "ns1c/listOf/raw/gen/a1" = "S";
        "ns1c/listOf/raw/gen/a2" = "R";
        "ns1c/nullOr/defineType/gen/a1" = "S";
        "ns1c/nullOr/defineType/gen/a2" = "R";
        "ns1c/nullOr/mkOptionType/gen/a1" = "S";
        "ns1c/nullOr/mkOptionType/gen/a2" = "R";
        "ns1c/nullOr/raw/gen/a1" = "S";
        "ns1c/nullOr/raw/gen/a2" = "R";
        "ten/eitherL/defineType/gen/a1" = "S";
        "ten/eitherL/defineType/gen/a2" = "R";
        "ten/eitherL/mkOptionType/gen/a1" = "S";
        "ten/eitherL/mkOptionType/gen/a2" = "R";
        "ten/eitherL/raw/gen/a1" = "S";
        "ten/eitherL/raw/gen/a2" = "R";
        "ten/eitherR/defineType/gen/a1" = "S";
        "ten/eitherR/defineType/gen/a2" = "R";
        "ten/eitherR/mkOptionType/gen/a1" = "S";
        "ten/eitherR/mkOptionType/gen/a2" = "R";
        "ten/eitherR/raw/gen/a1" = "S";
        "ten/eitherR/raw/gen/a2" = "R";
        "ten/listOf/defineType/gen/a1" = "S";
        "ten/listOf/defineType/gen/a2" = "R";
        "ten/listOf/mkOptionType/gen/a1" = "S";
        "ten/listOf/mkOptionType/gen/a2" = "R";
        "ten/listOf/raw/gen/a1" = "S";
        "ten/listOf/raw/gen/a2" = "R";
        "ten/nullOr/defineType/gen/a1" = "S";
        "ten/nullOr/defineType/gen/a2" = "R";
        "ten/nullOr/mkOptionType/gen/a1" = "S";
        "ten/nullOr/mkOptionType/gen/a2" = "R";
        "ten/nullOr/raw/gen/a1" = "S";
        "ten/nullOr/raw/gen/a2" = "R";
      };
    };
    # The same over a stock-owned derivation in nixpkgs' `lib.evalModules`: a union host refuses the derivation's declared
    # incoherence on every route, raw included; a host that reads no member coherence (`listOf`, `nullOr`) serves. Beside
    # them, each host over the copy with no derivation (`twin`), the reference: nixpkgs refuses it in a union as it
    # refuses the derivation there. At a2 the derivation also reads the copy's `verify`, which the twin never reads.
    test-door-over-a-stock-host-in-nixpkgs = {
      expr =
        g3b [ "ten" ] [ "eitherL" "eitherR" "listOf" "nullOr" ] [ "raw" "mkOptionType" "defineType" ]
          [ "nixpkgs" ]
          [ 1 2 ]
        // twin [ "ten" ] [ "eitherL" "eitherR" "listOf" "nullOr" ] [ "nixpkgs" ] [ 1 2 ];
      expected = {
        "ten/eitherL/defineType/nixpkgs/a1" = "R";
        "ten/eitherL/defineType/nixpkgs/a2" = "R";
        "ten/eitherL/mkOptionType/nixpkgs/a1" = "R";
        "ten/eitherL/mkOptionType/nixpkgs/a2" = "R";
        "ten/eitherL/raw/nixpkgs/a1" = "R";
        "ten/eitherL/raw/nixpkgs/a2" = "R";
        "ten/eitherR/defineType/nixpkgs/a1" = "R";
        "ten/eitherR/defineType/nixpkgs/a2" = "R";
        "ten/eitherR/mkOptionType/nixpkgs/a1" = "R";
        "ten/eitherR/mkOptionType/nixpkgs/a2" = "R";
        "ten/eitherR/raw/nixpkgs/a1" = "R";
        "ten/eitherR/raw/nixpkgs/a2" = "R";
        "ten/listOf/defineType/nixpkgs/a1" = "S";
        "ten/listOf/defineType/nixpkgs/a2" = "R";
        "ten/listOf/mkOptionType/nixpkgs/a1" = "S";
        "ten/listOf/mkOptionType/nixpkgs/a2" = "R";
        "ten/listOf/raw/nixpkgs/a1" = "S";
        "ten/listOf/raw/nixpkgs/a2" = "R";
        "ten/nullOr/defineType/nixpkgs/a1" = "S";
        "ten/nullOr/defineType/nixpkgs/a2" = "R";
        "ten/nullOr/mkOptionType/nixpkgs/a1" = "S";
        "ten/nullOr/mkOptionType/nixpkgs/a2" = "R";
        "ten/nullOr/raw/nixpkgs/a1" = "S";
        "ten/nullOr/raw/nixpkgs/a2" = "R";
        "ten/eitherL/twin/nixpkgs/a1" = "R";
        "ten/eitherL/twin/nixpkgs/a2" = "R";
        "ten/eitherR/twin/nixpkgs/a1" = "R";
        "ten/eitherR/twin/nixpkgs/a2" = "R";
        "ten/listOf/twin/nixpkgs/a1" = "S";
        "ten/listOf/twin/nixpkgs/a2" = "S";
        "ten/nullOr/twin/nixpkgs/a1" = "S";
        "ten/nullOr/twin/nixpkgs/a2" = "S";
      };
    };
    # OPEN: over a derivation of a gen container's copy, nixpkgs' `lib.evalModules` serves a union host on every route,
    # where nixpkgs' own twin refuses; an open parity defect under ADR-0039's parity-defect rule, pinned as it reads.
    test-open-door-over-a-stock-host-of-a-gen-copy = {
      expr =
        g3b [ "ns1c" "gs1c" ]
          [ "eitherL" "eitherR" "listOf" "nullOr" ]
          [ "raw" "mkOptionType" "defineType" ]
          [ "nixpkgs" ]
          [ 1 2 ];
      expected = {
        "gs1c/eitherL/defineType/nixpkgs/a1" = "S";
        "gs1c/eitherL/defineType/nixpkgs/a2" = "R";
        "gs1c/eitherL/mkOptionType/nixpkgs/a1" = "S";
        "gs1c/eitherL/mkOptionType/nixpkgs/a2" = "R";
        "gs1c/eitherL/raw/nixpkgs/a1" = "S";
        "gs1c/eitherL/raw/nixpkgs/a2" = "R";
        "gs1c/eitherR/defineType/nixpkgs/a1" = "S";
        "gs1c/eitherR/defineType/nixpkgs/a2" = "R";
        "gs1c/eitherR/mkOptionType/nixpkgs/a1" = "S";
        "gs1c/eitherR/mkOptionType/nixpkgs/a2" = "R";
        "gs1c/eitherR/raw/nixpkgs/a1" = "S";
        "gs1c/eitherR/raw/nixpkgs/a2" = "R";
        "gs1c/listOf/defineType/nixpkgs/a1" = "S";
        "gs1c/listOf/defineType/nixpkgs/a2" = "R";
        "gs1c/listOf/mkOptionType/nixpkgs/a1" = "S";
        "gs1c/listOf/mkOptionType/nixpkgs/a2" = "R";
        "gs1c/listOf/raw/nixpkgs/a1" = "S";
        "gs1c/listOf/raw/nixpkgs/a2" = "R";
        "gs1c/nullOr/defineType/nixpkgs/a1" = "S";
        "gs1c/nullOr/defineType/nixpkgs/a2" = "R";
        "gs1c/nullOr/mkOptionType/nixpkgs/a1" = "S";
        "gs1c/nullOr/mkOptionType/nixpkgs/a2" = "R";
        "gs1c/nullOr/raw/nixpkgs/a1" = "S";
        "gs1c/nullOr/raw/nixpkgs/a2" = "R";
        "ns1c/eitherL/defineType/nixpkgs/a1" = "S";
        "ns1c/eitherL/defineType/nixpkgs/a2" = "R";
        "ns1c/eitherL/mkOptionType/nixpkgs/a1" = "S";
        "ns1c/eitherL/mkOptionType/nixpkgs/a2" = "R";
        "ns1c/eitherL/raw/nixpkgs/a1" = "S";
        "ns1c/eitherL/raw/nixpkgs/a2" = "R";
        "ns1c/eitherR/defineType/nixpkgs/a1" = "S";
        "ns1c/eitherR/defineType/nixpkgs/a2" = "R";
        "ns1c/eitherR/mkOptionType/nixpkgs/a1" = "S";
        "ns1c/eitherR/mkOptionType/nixpkgs/a2" = "R";
        "ns1c/eitherR/raw/nixpkgs/a1" = "S";
        "ns1c/eitherR/raw/nixpkgs/a2" = "R";
        "ns1c/listOf/defineType/nixpkgs/a1" = "S";
        "ns1c/listOf/defineType/nixpkgs/a2" = "R";
        "ns1c/listOf/mkOptionType/nixpkgs/a1" = "S";
        "ns1c/listOf/mkOptionType/nixpkgs/a2" = "R";
        "ns1c/listOf/raw/nixpkgs/a1" = "S";
        "ns1c/listOf/raw/nixpkgs/a2" = "R";
        "ns1c/nullOr/defineType/nixpkgs/a1" = "S";
        "ns1c/nullOr/defineType/nixpkgs/a2" = "R";
        "ns1c/nullOr/mkOptionType/nixpkgs/a1" = "S";
        "ns1c/nullOr/mkOptionType/nixpkgs/a2" = "R";
        "ns1c/nullOr/raw/nixpkgs/a1" = "S";
        "ns1c/nullOr/raw/nixpkgs/a2" = "R";
      };
    };
    # `defineType` over a stock copy stating `verify` returns the record closed under its rebuilds, its own check stating
    # the coherence the copy declared: inside a union nixpkgs' `lib.evalModules` refuses it where it refuses the copy raw.
    # At the root nixpkgs reads the record's rebuild, which keeps gen's carriage, so the door is stricter there than raw
    # and never serves where raw refuses; in gen's engine every route reads as raw does.
    # Red: with `defineType` routing a stock record to `rebuildClosed` alone, each base's `defineType/npU/nixpkgs/a1`
    # serves.
    test-define-type-over-a-stock-copy = {
      expr = grid [ "seg" "ten" "tns" "bns" ] [ "raw" "defineType" ] [ "root" "npU" ] bothEngines ns3;
      expected = {
        "bns/defineType/npU/gen/a1" = "S";
        "bns/defineType/npU/gen/a2" = "R";
        "bns/defineType/npU/gen/a3" = "R";
        "bns/defineType/npU/nixpkgs/a1" = "R";
        "bns/defineType/npU/nixpkgs/a2" = "R";
        "bns/defineType/npU/nixpkgs/a3" = "R";
        "bns/defineType/root/gen/a1" = "S";
        "bns/defineType/root/gen/a2" = "R";
        "bns/defineType/root/gen/a3" = "R";
        "bns/defineType/root/nixpkgs/a1" = "S";
        "bns/defineType/root/nixpkgs/a2" = "R";
        "bns/defineType/root/nixpkgs/a3" = "R";
        "bns/raw/npU/gen/a1" = "S";
        "bns/raw/npU/gen/a2" = "R";
        "bns/raw/npU/gen/a3" = "R";
        "bns/raw/npU/nixpkgs/a1" = "R";
        "bns/raw/npU/nixpkgs/a2" = "R";
        "bns/raw/npU/nixpkgs/a3" = "R";
        "bns/raw/root/gen/a1" = "S";
        "bns/raw/root/gen/a2" = "R";
        "bns/raw/root/gen/a3" = "R";
        "bns/raw/root/nixpkgs/a1" = "S";
        "bns/raw/root/nixpkgs/a2" = "S";
        "bns/raw/root/nixpkgs/a3" = "S";
        "seg/defineType/npU/gen/a1" = "R";
        "seg/defineType/npU/gen/a2" = "R";
        "seg/defineType/npU/gen/a3" = "R";
        "seg/defineType/npU/nixpkgs/a1" = "R";
        "seg/defineType/npU/nixpkgs/a2" = "R";
        "seg/defineType/npU/nixpkgs/a3" = "R";
        "seg/defineType/root/gen/a1" = "R";
        "seg/defineType/root/gen/a2" = "R";
        "seg/defineType/root/gen/a3" = "R";
        "seg/defineType/root/nixpkgs/a1" = "R";
        "seg/defineType/root/nixpkgs/a2" = "R";
        "seg/defineType/root/nixpkgs/a3" = "R";
        "seg/raw/npU/gen/a1" = "R";
        "seg/raw/npU/gen/a2" = "R";
        "seg/raw/npU/gen/a3" = "R";
        "seg/raw/npU/nixpkgs/a1" = "R";
        "seg/raw/npU/nixpkgs/a2" = "R";
        "seg/raw/npU/nixpkgs/a3" = "R";
        "seg/raw/root/gen/a1" = "R";
        "seg/raw/root/gen/a2" = "R";
        "seg/raw/root/gen/a3" = "R";
        "seg/raw/root/nixpkgs/a1" = "R";
        "seg/raw/root/nixpkgs/a2" = "R";
        "seg/raw/root/nixpkgs/a3" = "R";
        "ten/defineType/npU/gen/a1" = "S";
        "ten/defineType/npU/gen/a2" = "R";
        "ten/defineType/npU/gen/a3" = "R";
        "ten/defineType/npU/nixpkgs/a1" = "R";
        "ten/defineType/npU/nixpkgs/a2" = "R";
        "ten/defineType/npU/nixpkgs/a3" = "R";
        "ten/defineType/root/gen/a1" = "S";
        "ten/defineType/root/gen/a2" = "R";
        "ten/defineType/root/gen/a3" = "R";
        "ten/defineType/root/nixpkgs/a1" = "S";
        "ten/defineType/root/nixpkgs/a2" = "R";
        "ten/defineType/root/nixpkgs/a3" = "R";
        "ten/raw/npU/gen/a1" = "S";
        "ten/raw/npU/gen/a2" = "R";
        "ten/raw/npU/gen/a3" = "R";
        "ten/raw/npU/nixpkgs/a1" = "R";
        "ten/raw/npU/nixpkgs/a2" = "R";
        "ten/raw/npU/nixpkgs/a3" = "R";
        "ten/raw/root/gen/a1" = "S";
        "ten/raw/root/gen/a2" = "R";
        "ten/raw/root/gen/a3" = "R";
        "ten/raw/root/nixpkgs/a1" = "S";
        "ten/raw/root/nixpkgs/a2" = "S";
        "ten/raw/root/nixpkgs/a3" = "S";
        "tns/defineType/npU/gen/a1" = "S";
        "tns/defineType/npU/gen/a2" = "R";
        "tns/defineType/npU/gen/a3" = "R";
        "tns/defineType/npU/nixpkgs/a1" = "R";
        "tns/defineType/npU/nixpkgs/a2" = "R";
        "tns/defineType/npU/nixpkgs/a3" = "R";
        "tns/defineType/root/gen/a1" = "S";
        "tns/defineType/root/gen/a2" = "R";
        "tns/defineType/root/gen/a3" = "R";
        "tns/defineType/root/nixpkgs/a1" = "S";
        "tns/defineType/root/nixpkgs/a2" = "R";
        "tns/defineType/root/nixpkgs/a3" = "R";
        "tns/raw/npU/gen/a1" = "S";
        "tns/raw/npU/gen/a2" = "R";
        "tns/raw/npU/gen/a3" = "R";
        "tns/raw/npU/nixpkgs/a1" = "R";
        "tns/raw/npU/nixpkgs/a2" = "R";
        "tns/raw/npU/nixpkgs/a3" = "R";
        "tns/raw/root/gen/a1" = "S";
        "tns/raw/root/gen/a2" = "R";
        "tns/raw/root/gen/a3" = "R";
        "tns/raw/root/nixpkgs/a1" = "S";
        "tns/raw/root/nixpkgs/a2" = "S";
        "tns/raw/root/nixpkgs/a3" = "S";
      };
    };
    # The same over a stock copy at the other union read positions: the stock `either` with the door on the right, and
    # `oneOf`. Red: with `defineType` routing a stock record to `rebuildClosed` alone, each base's
    # `defineType/{npL,oneOf}/nixpkgs/a1` serves.
    test-define-type-over-a-stock-copy-at-every-union-read = {
      expr = grid [ "ten" "tns" "bns" ] [ "raw" "defineType" ] [ "npL" "oneOf" ] bothEngines ns3;
      expected = {
        "bns/defineType/npL/gen/a1" = "S";
        "bns/defineType/npL/gen/a2" = "R";
        "bns/defineType/npL/gen/a3" = "R";
        "bns/defineType/npL/nixpkgs/a1" = "R";
        "bns/defineType/npL/nixpkgs/a2" = "R";
        "bns/defineType/npL/nixpkgs/a3" = "R";
        "bns/defineType/oneOf/gen/a1" = "S";
        "bns/defineType/oneOf/gen/a2" = "R";
        "bns/defineType/oneOf/gen/a3" = "R";
        "bns/defineType/oneOf/nixpkgs/a1" = "R";
        "bns/defineType/oneOf/nixpkgs/a2" = "R";
        "bns/defineType/oneOf/nixpkgs/a3" = "R";
        "bns/raw/npL/gen/a1" = "S";
        "bns/raw/npL/gen/a2" = "R";
        "bns/raw/npL/gen/a3" = "R";
        "bns/raw/npL/nixpkgs/a1" = "R";
        "bns/raw/npL/nixpkgs/a2" = "R";
        "bns/raw/npL/nixpkgs/a3" = "R";
        "bns/raw/oneOf/gen/a1" = "S";
        "bns/raw/oneOf/gen/a2" = "R";
        "bns/raw/oneOf/gen/a3" = "R";
        "bns/raw/oneOf/nixpkgs/a1" = "R";
        "bns/raw/oneOf/nixpkgs/a2" = "R";
        "bns/raw/oneOf/nixpkgs/a3" = "R";
        "ten/defineType/npL/gen/a1" = "S";
        "ten/defineType/npL/gen/a2" = "R";
        "ten/defineType/npL/gen/a3" = "R";
        "ten/defineType/npL/nixpkgs/a1" = "R";
        "ten/defineType/npL/nixpkgs/a2" = "R";
        "ten/defineType/npL/nixpkgs/a3" = "R";
        "ten/defineType/oneOf/gen/a1" = "S";
        "ten/defineType/oneOf/gen/a2" = "R";
        "ten/defineType/oneOf/gen/a3" = "R";
        "ten/defineType/oneOf/nixpkgs/a1" = "R";
        "ten/defineType/oneOf/nixpkgs/a2" = "R";
        "ten/defineType/oneOf/nixpkgs/a3" = "R";
        "ten/raw/npL/gen/a1" = "S";
        "ten/raw/npL/gen/a2" = "R";
        "ten/raw/npL/gen/a3" = "R";
        "ten/raw/npL/nixpkgs/a1" = "R";
        "ten/raw/npL/nixpkgs/a2" = "R";
        "ten/raw/npL/nixpkgs/a3" = "R";
        "ten/raw/oneOf/gen/a1" = "S";
        "ten/raw/oneOf/gen/a2" = "R";
        "ten/raw/oneOf/gen/a3" = "R";
        "ten/raw/oneOf/nixpkgs/a1" = "R";
        "ten/raw/oneOf/nixpkgs/a2" = "R";
        "ten/raw/oneOf/nixpkgs/a3" = "R";
        "tns/defineType/npL/gen/a1" = "S";
        "tns/defineType/npL/gen/a2" = "R";
        "tns/defineType/npL/gen/a3" = "R";
        "tns/defineType/npL/nixpkgs/a1" = "R";
        "tns/defineType/npL/nixpkgs/a2" = "R";
        "tns/defineType/npL/nixpkgs/a3" = "R";
        "tns/defineType/oneOf/gen/a1" = "S";
        "tns/defineType/oneOf/gen/a2" = "R";
        "tns/defineType/oneOf/gen/a3" = "R";
        "tns/defineType/oneOf/nixpkgs/a1" = "R";
        "tns/defineType/oneOf/nixpkgs/a2" = "R";
        "tns/defineType/oneOf/nixpkgs/a3" = "R";
        "tns/raw/npL/gen/a1" = "S";
        "tns/raw/npL/gen/a2" = "R";
        "tns/raw/npL/gen/a3" = "R";
        "tns/raw/npL/nixpkgs/a1" = "R";
        "tns/raw/npL/nixpkgs/a2" = "R";
        "tns/raw/npL/nixpkgs/a3" = "R";
        "tns/raw/oneOf/gen/a1" = "S";
        "tns/raw/oneOf/gen/a2" = "R";
        "tns/raw/oneOf/gen/a3" = "R";
        "tns/raw/oneOf/nixpkgs/a1" = "R";
        "tns/raw/oneOf/nixpkgs/a2" = "R";
        "tns/raw/oneOf/nixpkgs/a3" = "R";
      };
    };
    # `defineType` over its own return over a stock copy reads as the single door: inside a union nixpkgs refuses it where it
    # refuses the copy raw (`ten/raw` rows, pinned above). Red: with `defineType` routing a stock record to
    # `rebuildClosed` alone, `ten/redoor/{npU,npL,oneOf}/nixpkgs/a1` serve.
    test-define-type-over-a-door-over-a-stock-copy = {
      expr = grid [ "ten" ] [ "redoor" ] [ "root" "npU" "npL" "oneOf" ] bothEngines ns3;
      expected = {
        "ten/redoor/npL/gen/a1" = "S";
        "ten/redoor/npL/gen/a2" = "R";
        "ten/redoor/npL/gen/a3" = "R";
        "ten/redoor/npL/nixpkgs/a1" = "R";
        "ten/redoor/npL/nixpkgs/a2" = "R";
        "ten/redoor/npL/nixpkgs/a3" = "R";
        "ten/redoor/npU/gen/a1" = "S";
        "ten/redoor/npU/gen/a2" = "R";
        "ten/redoor/npU/gen/a3" = "R";
        "ten/redoor/npU/nixpkgs/a1" = "R";
        "ten/redoor/npU/nixpkgs/a2" = "R";
        "ten/redoor/npU/nixpkgs/a3" = "R";
        "ten/redoor/oneOf/gen/a1" = "S";
        "ten/redoor/oneOf/gen/a2" = "R";
        "ten/redoor/oneOf/gen/a3" = "R";
        "ten/redoor/oneOf/nixpkgs/a1" = "R";
        "ten/redoor/oneOf/nixpkgs/a2" = "R";
        "ten/redoor/oneOf/nixpkgs/a3" = "R";
        "ten/redoor/root/gen/a1" = "S";
        "ten/redoor/root/gen/a2" = "R";
        "ten/redoor/root/gen/a3" = "R";
        "ten/redoor/root/nixpkgs/a1" = "S";
        "ten/redoor/root/nixpkgs/a2" = "R";
        "ten/redoor/root/nixpkgs/a3" = "R";
      };
    };
    # `defineType` over a stock copy stating an empty module set: nixpkgs reads the top mark inside a union and refuses the
    # door where it refuses the copy raw. Red: with `defineType` routing a stock record to `rebuildClosed` alone,
    # `topread/defineType/npU/nixpkgs/a1` serves and `topreadE/defineType/{npU,npL,oneOf}/nixpkgs` serve their value.
    test-define-type-over-a-stock-copy-stating-no-module-set = {
      expr =
        grid [ "topread" ] [ "raw" "defineType" ] [ "root" "npU" ] bothEngines ns3
        // grid [ "topreadE" ] [ "raw" "defineType" ] [ "root" "npU" "npL" "oneOf" ] bothEngines ns3;
      expected = {
        "topread/defineType/npU/gen/a1" = "S";
        "topread/defineType/npU/gen/a2" = "R";
        "topread/defineType/npU/gen/a3" = "R";
        "topread/defineType/npU/nixpkgs/a1" = "R";
        "topread/defineType/npU/nixpkgs/a2" = "R";
        "topread/defineType/npU/nixpkgs/a3" = "R";
        "topread/defineType/root/gen/a1" = "S";
        "topread/defineType/root/gen/a2" = "R";
        "topread/defineType/root/gen/a3" = "R";
        "topread/defineType/root/nixpkgs/a1" = "R";
        "topread/defineType/root/nixpkgs/a2" = "R";
        "topread/defineType/root/nixpkgs/a3" = "R";
        "topread/raw/npU/gen/a1" = "S";
        "topread/raw/npU/gen/a2" = "R";
        "topread/raw/npU/gen/a3" = "R";
        "topread/raw/npU/nixpkgs/a1" = "R";
        "topread/raw/npU/nixpkgs/a2" = "R";
        "topread/raw/npU/nixpkgs/a3" = "R";
        "topread/raw/root/gen/a1" = "S";
        "topread/raw/root/gen/a2" = "R";
        "topread/raw/root/gen/a3" = "R";
        "topread/raw/root/nixpkgs/a1" = "R";
        "topread/raw/root/nixpkgs/a2" = "R";
        "topread/raw/root/nixpkgs/a3" = "R";
        "topreadE/defineType/npL/gen/a1" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/defineType/npL/gen/a2" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/defineType/npL/gen/a3" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/defineType/npL/nixpkgs/a1" = "R";
        "topreadE/defineType/npL/nixpkgs/a2" = "R";
        "topreadE/defineType/npL/nixpkgs/a3" = "R";
        "topreadE/defineType/npU/gen/a1" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/defineType/npU/gen/a2" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/defineType/npU/gen/a3" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/defineType/npU/nixpkgs/a1" = "R";
        "topreadE/defineType/npU/nixpkgs/a2" = "R";
        "topreadE/defineType/npU/nixpkgs/a3" = "R";
        "topreadE/defineType/oneOf/gen/a1" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/defineType/oneOf/gen/a2" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/defineType/oneOf/gen/a3" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/defineType/oneOf/nixpkgs/a1" = "R";
        "topreadE/defineType/oneOf/nixpkgs/a2" = "R";
        "topreadE/defineType/oneOf/nixpkgs/a3" = "R";
        "topreadE/defineType/root/gen/a1" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/defineType/root/gen/a2" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/defineType/root/gen/a3" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/defineType/root/nixpkgs/a1" = "S";
        "topreadE/defineType/root/nixpkgs/a2" = "S";
        "topreadE/defineType/root/nixpkgs/a3" = "S";
        "topreadE/raw/npL/gen/a1" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/raw/npL/gen/a2" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/raw/npL/gen/a3" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/raw/npL/nixpkgs/a1" = "R";
        "topreadE/raw/npL/nixpkgs/a2" = "R";
        "topreadE/raw/npL/nixpkgs/a3" = "R";
        "topreadE/raw/npU/gen/a1" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/raw/npU/gen/a2" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/raw/npU/gen/a3" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/raw/npU/nixpkgs/a1" = "R";
        "topreadE/raw/npU/nixpkgs/a2" = "R";
        "topreadE/raw/npU/nixpkgs/a3" = "R";
        "topreadE/raw/oneOf/gen/a1" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/raw/oneOf/gen/a2" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/raw/oneOf/gen/a3" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/raw/oneOf/nixpkgs/a1" = "R";
        "topreadE/raw/oneOf/nixpkgs/a2" = "R";
        "topreadE/raw/oneOf/nixpkgs/a3" = "R";
        "topreadE/raw/root/gen/a1" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/raw/root/gen/a2" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/raw/root/gen/a3" = "{\"n\":{\"a\":0,\"b\":0}}";
        "topreadE/raw/root/nixpkgs/a1" = "S";
        "topreadE/raw/root/nixpkgs/a2" = "S";
        "topreadE/raw/root/nixpkgs/a3" = "S";
      };
    };
    # The mark a stock copy's door states is the one nixpkgs reads off the copy raw: the copy's declared incoherence, never
    # gen's coherent mark. Red: with `defineType` routing a stock record to `rebuildClosed` alone, each door's mark is true.
    test-define-type-over-a-stock-copy-states-the-copy-s-mark = {
      expr = {
        "bns/defineType" = mark (gt.defineType (copy bases.bns.c));
        "bns/raw" = mark (copy bases.bns.c);
        "ten/defineType" = mark (gt.defineType (copy bases.ten.c));
        "ten/raw" = mark (copy bases.ten.c);
        "ten/redoor" = mark (routes.redoor (copy bases.ten.c));
        "tns/defineType" = mark (gt.defineType (copy bases.tns.c));
        "tns/raw" = mark (copy bases.tns.c);
      };
      expected = {
        "bns/defineType" = false;
        "bns/raw" = false;
        "ten/defineType" = false;
        "ten/raw" = false;
        "ten/redoor" = false;
        "tns/defineType" = false;
        "tns/raw" = false;
      };
    };
    # OPEN: `defineType` over a check-only copy (no `verify`) of a stock container of a gen submodule: inside a union
    # nixpkgs' `lib.evalModules` serves where the copy raw is refused. Its return keeps gen's constant coherence: gen's
    # engine hands such a copy to the stock union's own merge, which reads that mark, so stating the declared mark here
    # would refuse gen-engine rows the copy raw serves. An open parity defect under ADR-0039's parity-defect rule, pinned
    # as it reads.
    test-open-define-type-over-a-check-only-copy = {
      expr = gridBy checkOnly [ "ten" ] [ "raw" "defineType" ] [ "root" "npU" ] bothEngines ns3;
      expected = {
        "ten/defineType/npU/gen/a1" = "S";
        "ten/defineType/npU/gen/a2" = "S";
        "ten/defineType/npU/gen/a3" = "R";
        "ten/defineType/npU/nixpkgs/a1" = "S";
        "ten/defineType/npU/nixpkgs/a2" = "S";
        "ten/defineType/npU/nixpkgs/a3" = "R";
        "ten/defineType/root/gen/a1" = "S";
        "ten/defineType/root/gen/a2" = "S";
        "ten/defineType/root/gen/a3" = "R";
        "ten/defineType/root/nixpkgs/a1" = "S";
        "ten/defineType/root/nixpkgs/a2" = "S";
        "ten/defineType/root/nixpkgs/a3" = "R";
        "ten/raw/npU/gen/a1" = "S";
        "ten/raw/npU/gen/a2" = "S";
        "ten/raw/npU/gen/a3" = "R";
        "ten/raw/npU/nixpkgs/a1" = "R";
        "ten/raw/npU/nixpkgs/a2" = "R";
        "ten/raw/npU/nixpkgs/a3" = "R";
        "ten/raw/root/gen/a1" = "S";
        "ten/raw/root/gen/a2" = "S";
        "ten/raw/root/gen/a3" = "R";
        "ten/raw/root/nixpkgs/a1" = "S";
        "ten/raw/root/nixpkgs/a2" = "S";
        "ten/raw/root/nixpkgs/a3" = "S";
      };
    };
    # `mkOptionType` over a check-only copy of a stock host of `deriveType`'s return of a stock copy: the door returns the
    # host closed under its rebuilds (the derivation below states its declared incoherence), and every route reads as the
    # host raw. Pinned as it reads.
    test-mk-option-type-over-a-check-only-host-of-a-derivation = {
      expr = gridBy checkOnly [ "h3" ] [ "raw" "mkOptionType" ] [ "npU" ] bothEngines ns3;
      expected = {
        "h3/mkOptionType/npU/gen/a1" = "S";
        "h3/mkOptionType/npU/gen/a2" = "R";
        "h3/mkOptionType/npU/gen/a3" = "R";
        "h3/mkOptionType/npU/nixpkgs/a1" = "R";
        "h3/mkOptionType/npU/nixpkgs/a2" = "R";
        "h3/mkOptionType/npU/nixpkgs/a3" = "R";
        "h3/raw/npU/gen/a1" = "S";
        "h3/raw/npU/gen/a2" = "R";
        "h3/raw/npU/gen/a3" = "R";
        "h3/raw/npU/nixpkgs/a1" = "R";
        "h3/raw/npU/nixpkgs/a2" = "R";
        "h3/raw/npU/nixpkgs/a3" = "R";
      };
    };
    # `defineType` over a copy of a gen container stating gen's relation and no check witness: gen-owned, so `defineType`
    # returns it closed under its rebuilds with its mark as it was. Pinned as it reads.
    test-define-type-over-a-gen-owned-copy-stating-no-witness = {
      expr = grid [ "gnw" ] [ "raw" "defineType" ] [ "npU" ] bothEngines ns3;
      expected = {
        "gnw/defineType/npU/gen/a1" = "S";
        "gnw/defineType/npU/gen/a2" = "R";
        "gnw/defineType/npU/gen/a3" = "R";
        "gnw/defineType/npU/nixpkgs/a1" = "S";
        "gnw/defineType/npU/nixpkgs/a2" = "R";
        "gnw/defineType/npU/nixpkgs/a3" = "R";
        "gnw/raw/npU/gen/a1" = "S";
        "gnw/raw/npU/gen/a2" = "R";
        "gnw/raw/npU/gen/a3" = "R";
        "gnw/raw/npU/nixpkgs/a1" = "S";
        "gnw/raw/npU/nixpkgs/a2" = "S";
        "gnw/raw/npU/nixpkgs/a3" = "R";
      };
    };
    # `defineType` over a copy of a v2 gen container stating gen's relation and no check witness: gen-owned, so its mark
    # is kept as it was, and nixpkgs' union serves a1. Red: with the router sending a gen-owned record to
    # `rebuildClosed.top`, its v2 copy's mark turns false and nixpkgs' union refuses a1 at npU and npL.
    test-define-type-over-a-gen-owned-v2-copy-stating-no-witness = {
      expr = grid [ "gnn" ] [ "defineType" ] [ "npU" "npL" ] bothEngines ns3;
      expected = {
        "gnn/defineType/npL/gen/a1" = "S";
        "gnn/defineType/npL/gen/a2" = "R";
        "gnn/defineType/npL/gen/a3" = "R";
        "gnn/defineType/npL/nixpkgs/a1" = "S";
        "gnn/defineType/npL/nixpkgs/a2" = "R";
        "gnn/defineType/npL/nixpkgs/a3" = "R";
        "gnn/defineType/npU/gen/a1" = "S";
        "gnn/defineType/npU/gen/a2" = "R";
        "gnn/defineType/npU/gen/a3" = "R";
        "gnn/defineType/npU/nixpkgs/a1" = "S";
        "gnn/defineType/npU/nixpkgs/a2" = "R";
        "gnn/defineType/npU/nixpkgs/a3" = "R";
      };
    };
    # OPEN: a door over a copy of a gen container with no module set serves the admitted definition in nixpkgs'
    # `lib.evalModules` where the copy raw is refused; an open parity defect under ADR-0039's parity-defect rule, pinned as
    # it reads.
    test-open-gen-owned-no-module-set = {
      expr =
        grid [ "gei" "gni" ] [ "raw" "mkOptionType" "defineType" ] [ "root" "npU" ] [ "nixpkgs" ]
          ns3;
      expected = {
        "gei/defineType/npU/nixpkgs/a1" = "S";
        "gei/defineType/npU/nixpkgs/a2" = "R";
        "gei/defineType/npU/nixpkgs/a3" = "R";
        "gei/defineType/root/nixpkgs/a1" = "S";
        "gei/defineType/root/nixpkgs/a2" = "R";
        "gei/defineType/root/nixpkgs/a3" = "R";
        "gei/mkOptionType/npU/nixpkgs/a1" = "S";
        "gei/mkOptionType/npU/nixpkgs/a2" = "R";
        "gei/mkOptionType/npU/nixpkgs/a3" = "R";
        "gei/mkOptionType/root/nixpkgs/a1" = "S";
        "gei/mkOptionType/root/nixpkgs/a2" = "R";
        "gei/mkOptionType/root/nixpkgs/a3" = "R";
        "gei/raw/npU/nixpkgs/a1" = "R";
        "gei/raw/npU/nixpkgs/a2" = "R";
        "gei/raw/npU/nixpkgs/a3" = "R";
        "gei/raw/root/nixpkgs/a1" = "R";
        "gei/raw/root/nixpkgs/a2" = "R";
        "gei/raw/root/nixpkgs/a3" = "R";
        "gni/defineType/npU/nixpkgs/a1" = "S";
        "gni/defineType/npU/nixpkgs/a2" = "R";
        "gni/defineType/npU/nixpkgs/a3" = "R";
        "gni/defineType/root/nixpkgs/a1" = "S";
        "gni/defineType/root/nixpkgs/a2" = "R";
        "gni/defineType/root/nixpkgs/a3" = "R";
        "gni/mkOptionType/npU/nixpkgs/a1" = "S";
        "gni/mkOptionType/npU/nixpkgs/a2" = "R";
        "gni/mkOptionType/npU/nixpkgs/a3" = "R";
        "gni/mkOptionType/root/nixpkgs/a1" = "S";
        "gni/mkOptionType/root/nixpkgs/a2" = "R";
        "gni/mkOptionType/root/nixpkgs/a3" = "R";
        "gni/raw/npU/nixpkgs/a1" = "R";
        "gni/raw/npU/nixpkgs/a2" = "R";
        "gni/raw/npU/nixpkgs/a3" = "R";
        "gni/raw/root/nixpkgs/a1" = "R";
        "gni/raw/root/nixpkgs/a2" = "R";
        "gni/raw/root/nixpkgs/a3" = "R";
      };
    };
    # OPEN: `deriveType` and the doors over a copy of a gen container of a submodule serve in nixpkgs' `lib.evalModules`
    # where the copy raw is refused; an open parity defect under ADR-0039's parity-defect rule, pinned as it reads.
    test-open-gen-owned-container-copy = {
      expr = grid [
        "ns1c"
        "gs1c"
        "nse"
        "gse"
      ] [ "raw" "derive" "mkOptionType" "defineType" ] [ "root" "npU" "npL" ] [ "nixpkgs" ] [ 1 ];
      expected = {
        "gs1c/defineType/npL/nixpkgs/a1" = "S";
        "gs1c/defineType/npU/nixpkgs/a1" = "S";
        "gs1c/defineType/root/nixpkgs/a1" = "S";
        "gs1c/derive/npL/nixpkgs/a1" = "S";
        "gs1c/derive/npU/nixpkgs/a1" = "S";
        "gs1c/derive/root/nixpkgs/a1" = "S";
        "gs1c/mkOptionType/npL/nixpkgs/a1" = "S";
        "gs1c/mkOptionType/npU/nixpkgs/a1" = "S";
        "gs1c/mkOptionType/root/nixpkgs/a1" = "S";
        "gs1c/raw/npL/nixpkgs/a1" = "R";
        "gs1c/raw/npU/nixpkgs/a1" = "R";
        "gs1c/raw/root/nixpkgs/a1" = "S";
        "gse/defineType/npL/nixpkgs/a1" = "S";
        "gse/defineType/npU/nixpkgs/a1" = "S";
        "gse/defineType/root/nixpkgs/a1" = "S";
        "gse/derive/npL/nixpkgs/a1" = "S";
        "gse/derive/npU/nixpkgs/a1" = "S";
        "gse/derive/root/nixpkgs/a1" = "S";
        "gse/mkOptionType/npL/nixpkgs/a1" = "S";
        "gse/mkOptionType/npU/nixpkgs/a1" = "S";
        "gse/mkOptionType/root/nixpkgs/a1" = "S";
        "gse/raw/npL/nixpkgs/a1" = "R";
        "gse/raw/npU/nixpkgs/a1" = "R";
        "gse/raw/root/nixpkgs/a1" = "R";
        "ns1c/defineType/npL/nixpkgs/a1" = "S";
        "ns1c/defineType/npU/nixpkgs/a1" = "S";
        "ns1c/defineType/root/nixpkgs/a1" = "S";
        "ns1c/derive/npL/nixpkgs/a1" = "S";
        "ns1c/derive/npU/nixpkgs/a1" = "S";
        "ns1c/derive/root/nixpkgs/a1" = "S";
        "ns1c/mkOptionType/npL/nixpkgs/a1" = "S";
        "ns1c/mkOptionType/npU/nixpkgs/a1" = "S";
        "ns1c/mkOptionType/root/nixpkgs/a1" = "S";
        "ns1c/raw/npL/nixpkgs/a1" = "R";
        "ns1c/raw/npU/nixpkgs/a1" = "R";
        "ns1c/raw/root/nixpkgs/a1" = "S";
        "nse/defineType/npL/nixpkgs/a1" = "S";
        "nse/defineType/npU/nixpkgs/a1" = "S";
        "nse/defineType/root/nixpkgs/a1" = "S";
        "nse/derive/npL/nixpkgs/a1" = "R";
        "nse/derive/npU/nixpkgs/a1" = "R";
        "nse/derive/root/nixpkgs/a1" = "R";
        "nse/mkOptionType/npL/nixpkgs/a1" = "S";
        "nse/mkOptionType/npU/nixpkgs/a1" = "S";
        "nse/mkOptionType/root/nixpkgs/a1" = "S";
        "nse/raw/npL/nixpkgs/a1" = "R";
        "nse/raw/npU/nixpkgs/a1" = "R";
        "nse/raw/root/nixpkgs/a1" = "R";
      };
    };
    # OPEN: a caller's copy over `deriveType`'s return of a stock copy states gen's relation by inheritance and is gen-owned:
    # inside a union it serves on every gen route where nixpkgs refuses it raw; an open parity defect under ADR-0039's
    # parity-defect rule, pinned as it reads.
    test-open-copy-over-a-stock-derivation = {
      expr = grid [ "p2" ] [ "raw" "derive" "mkOptionType" "defineType" ] [ "root" "npU" ] bothEngines [
        1
      ];
      expected = {
        "p2/defineType/npU/gen/a1" = "S";
        "p2/defineType/npU/nixpkgs/a1" = "S";
        "p2/defineType/root/gen/a1" = "S";
        "p2/defineType/root/nixpkgs/a1" = "S";
        "p2/derive/npU/gen/a1" = "S";
        "p2/derive/npU/nixpkgs/a1" = "S";
        "p2/derive/root/gen/a1" = "S";
        "p2/derive/root/nixpkgs/a1" = "S";
        "p2/mkOptionType/npU/gen/a1" = "S";
        "p2/mkOptionType/npU/nixpkgs/a1" = "S";
        "p2/mkOptionType/root/gen/a1" = "S";
        "p2/mkOptionType/root/nixpkgs/a1" = "S";
        "p2/raw/npU/gen/a1" = "S";
        "p2/raw/npU/nixpkgs/a1" = "R";
        "p2/raw/root/gen/a1" = "S";
        "p2/raw/root/nixpkgs/a1" = "S";
      };
    };
    # OPEN: a second gen door over `deriveType`'s return of a stock copy (`deriveType`, a verify copy through
    # `mkOptionType`, `defineType`) publishes gen's coherent mark again, so inside a union it serves in nixpkgs'
    # `lib.evalModules` where the copy raw is refused; an open parity defect under ADR-0039's parity-defect rule, pinned as
    # it reads.
    test-open-second-gen-door = {
      expr = second [ "derive" "verifyCopy" "defineType" ] [ "npU" ] bothEngines ns3;
      expected = {
        "defineType/npU/gen/a1" = "S";
        "defineType/npU/gen/a2" = "R";
        "defineType/npU/gen/a3" = "R";
        "defineType/npU/nixpkgs/a1" = "S";
        "defineType/npU/nixpkgs/a2" = "R";
        "defineType/npU/nixpkgs/a3" = "R";
        "derive/npU/gen/a1" = "S";
        "derive/npU/gen/a2" = "R";
        "derive/npU/gen/a3" = "R";
        "derive/npU/nixpkgs/a1" = "S";
        "derive/npU/nixpkgs/a2" = "R";
        "derive/npU/nixpkgs/a3" = "R";
        "verifyCopy/npU/gen/a1" = "S";
        "verifyCopy/npU/gen/a2" = "R";
        "verifyCopy/npU/gen/a3" = "R";
        "verifyCopy/npU/nixpkgs/a1" = "S";
        "verifyCopy/npU/nixpkgs/a2" = "R";
        "verifyCopy/npU/nixpkgs/a3" = "R";
      };
    };
  };
}
