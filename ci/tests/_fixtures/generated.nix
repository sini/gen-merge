# Seeded generator + signature-preserving shrinker over Gen-own types, nested property
# wrappers, and evalModuleTree (G29), wired through gen-differential (gd.mkRun & gd.register).
{
  lib,
  genMerge,
  evalRequest,
  differential,
  seed0 ? 1,
  count ? 80,
  foreignCount ? 10,
}:
let
  gd = differential;

  # ── Deterministic LCG (reused from merge-core fuzz-lib.nix / fuzz2.nix) ─────────────────────
  next =
    s:
    let
      x = s * 1103515245 + 12345;
    in
    builtins.bitAnd x 2147483647;
  pick =
    s: xs:
    let
      idx = builtins.bitAnd (s / 65536) 32767;
      len = builtins.length xs;
    in
    builtins.elemAt xs (idx - (idx / len) * len);
  rnd = s: n: pick s (builtins.genList (i: i) n);

  # ── Vocabulary adapters (consumer test boundary) ────────────────────────────────────────────
  vocabOf = isGen: s: {
    inherit (s)
      mkOption
      mkMerge
      mkIf
      mkForce
      mkDefault
      mkOverride
      mkBefore
      mkAfter
      mkOrder
      ;
    types = if isGen then s.types // { enum = vals: s.types.enum "g29-enum" vals; } else s.types;
  };

  vocabForeign = s: (vocabOf false s) // { types = lib.types; };

  renderVocab = {
    mkOverride = p: c: {
      _op = "mkOverride";
      p = p;
      c = c;
    };
    mkForce = c: {
      _op = "mkForce";
      c = c;
    };
    mkDefault = c: {
      _op = "mkDefault";
      c = c;
    };
    mkMerge = cs: {
      _op = "mkMerge";
      cs = cs;
    };
    mkIf = b: c: {
      _op = "mkIf";
      b = b;
      c = c;
    };
    mkOrder = p: c: {
      _op = "mkOrder";
      p = p;
      c = c;
    };
    mkBefore = c: {
      _op = "mkBefore";
      c = c;
    };
    mkAfter = c: {
      _op = "mkAfter";
      c = c;
    };
    mkOption = o: removeAttrs o [ "type" ];
    types = lib.types;
  };

  # ── Value & property-nest generators ────────────────────────────────────────────────────────
  leafVal =
    kind: s:
    let
      a = next s;
      b = next a;
      c = pick a [
        "a"
        "b"
        "c"
      ];
      d = pick b [
        "a"
        "b"
        "c"
      ];
    in
    {
      s = b;
      v =
        {
          list =
            if rnd b 4 == 0 then
              [ ]
            else if rnd b 4 == 1 then
              [
                c
                d
              ]
            else
              [ c ];
          str = pick a [
            "a"
            "a"
            "b"
          ];
          bool = rnd a 2 == 0;
          int = pick a [
            1
            1
            2
          ];
          enum = pick a [
            "a"
            "b"
            "c"
          ];
          any = pick a [
            [ c ]
            { x = 1; }
            { y = [ c ]; }
            {
              x = 1;
              z.w = [ d ];
            }
          ];
        }
        .${kind};
    };

  # Recurse on `x` for mkForce/mkDefault so doubled overrides (MF-2 shape) are generated
  wrapO =
    ord: depth: base: s:
    let
      a = next s;
      r = rnd a 10;
      x = wrapO ord (depth - 1) base a;
      y = wrapO ord (depth - 1) base x.s;
      b = base a;
    in
    if depth == 0 || r < 3 then
      b
    else if r == 3 then
      {
        s = x.s;
        v = l: l.mkForce (x.v l);
      }
    else if r == 4 then
      {
        s = x.s;
        v = l: l.mkDefault (x.v l);
      }
    else if r == 5 then
      {
        s = y.s;
        v =
          l:
          l.mkMerge [
            (x.v l)
            (y.v l)
          ];
      }
    else if r == 6 then
      {
        s = x.s;
        v = l: l.mkIf (rnd (next x.s) 3 != 0) (x.v l);
      }
    else if r == 7 && ord then
      {
        s = b.s;
        v = l: l.mkBefore (b.v l);
      }
    else if r == 8 && ord then
      {
        s = b.s;
        v = l: l.mkForce (l.mkAfter (b.v l));
      }
    else if ord then
      {
        s = b.s;
        v =
          l:
          l.mkOrder (pick (next b.s) [
            400
            700
            1000
            1200
          ]) (b.v l);
      }
    else
      {
        s = b.s;
        v =
          l:
          l.mkOverride (pick (next b.s) [
            40
            90
            900
            1500
          ]) (b.v l);
      };

  leafG =
    kind: s:
    let
      x = leafVal kind s;
    in
    {
      inherit (x) s;
      v = _: x.v;
    };

  attrsGO =
    o: el: s:
    let
      a = next s;
      x = wrapO o 2 el a;
      y = wrapO o 2 el x.s;
      k = pick a [
        "p"
        "q"
      ];
    in
    {
      s = y.s;
      v =
        l:
        if rnd a 3 == 0 then
          {
            p = x.v l;
            q = y.v l;
          }
        else
          { ${k} = x.v l; };
    };

  subG =
    s:
    let
      a = next s;
      x = wrapO true 2 (leafG "list") a;
      y = wrapO true 2 (leafG "str") x.s;
      z = wrapO true 1 (leafG "list") y.s;
      r = rnd a 4;
    in
    {
      s = z.s;
      v =
        l:
        if r == 0 then
          { xs = x.v l; }
        else if r == 1 then
          { s = y.v l; }
        else if r == 2 then
          {
            xs = x.v l;
            s = y.v l;
          }
        else
          {
            xs = x.v l;
            free = z.v l;
          };
    };

  subT =
    l:
    l.types.submodule {
      freeformType = l.types.attrsOf (l.types.listOf l.types.str);
      options = {
        xs = l.mkOption {
          type = l.types.listOf l.types.str;
          default = [ "d" ];
        };
        s = l.mkOption {
          type = l.types.str;
          default = "ds";
        };
      };
    };

  shapes = [
    {
      n = "int";
      t = l: l.types.int;
      g = leafG "int";
    }
    {
      n = "str";
      t = l: l.types.str;
      g = leafG "str";
    }
    {
      n = "bool";
      t = l: l.types.bool;
      g = leafG "bool";
    }
    {
      n = "enum";
      t =
        l:
        l.types.enum [
          "a"
          "b"
          "c"
        ];
      g = leafG "enum";
    }
    {
      n = "listOf";
      t = l: l.types.listOf l.types.str;
      g = leafG "list";
    }
    {
      n = "nullOr";
      t = l: l.types.nullOr (l.types.listOf l.types.str);
      g =
        s:
        let
          x = leafG "list" s;
        in
        {
          s = next x.s;
          v = l: if rnd x.s 5 == 0 then null else x.v l;
        };
    }
    {
      n = "either";
      t = l: l.types.either l.types.str (l.types.listOf l.types.str);
      g = s: if rnd (next s) 3 == 0 then leafG "str" (next s) else leafG "list" (next s);
    }
    {
      n = "oneOf";
      t =
        l:
        l.types.oneOf [
          l.types.str
          l.types.int
        ];
      g = s: if rnd (next s) 2 == 0 then leafG "str" (next s) else leafG "int" (next s);
    }
    {
      n = "attrsOfList";
      t = l: l.types.attrsOf (l.types.listOf l.types.str);
      g = attrsGO true (leafG "list");
    }
    {
      n = "lazyAttrs";
      t = l: l.types.lazyAttrsOf (l.types.listOf l.types.str);
      g = attrsGO true (leafG "list");
    }
    {
      n = "submodule";
      t = subT;
      g = subG;
      sub = true;
    }
    {
      n = "anything";
      t = l: l.types.anything;
      g = leafG "any";
    }
    {
      n = "untyped";
      t = null;
      g = leafG "list";
    }
  ];

  node =
    kids: s:
    let
      r =
        builtins.foldl'
          (
            acc: k:
            let
              x = kids.${k} acc.s;
            in
            {
              s = next x.s;
              m = acc.m // (if rnd (next x.s) 2 == 0 then { ${k} = x.v; } else { });
            }
          )
          {
            s = next s;
            m = { };
          }
          (builtins.attrNames kids);
    in
    {
      inherit (r) s;
      v = l: builtins.mapAttrs (_: f: f l) r.m;
    };
  W = b: wrapO false 2 b;
  WL = wrapO true 2 (leafG "list");
  treeN = W (node {
    t = WL;
    f1 = WL;
    g = W (node {
      x = WL;
      h = W (node {
        y = WL;
      });
    });
  });

  mkShapeSpec =
    i:
    let
      s0 = next (next (i * 7919 + 13));
      sh = pick s0 shapes;
      s1 = next s0;
      nm = 1 + rnd s1 4;
      defs =
        builtins.foldl'
          (
            acc: _:
            let
              x = wrapO (!(sh ? sub)) 3 sh.g acc.s;
              r = rnd (next x.s) 5;
            in
            {
              s = next (next x.s);
              vs = acc.vs ++ [
                (
                  l:
                  let
                    d = {
                      o = x.v l;
                    };
                  in
                  if r == 0 then
                    {
                      config = l.mkForce (
                        l.mkMerge [
                          d
                          d
                        ]
                      );
                    }
                  else if r == 1 then
                    {
                      config = l.mkIf true (
                        l.mkMerge [
                          d
                          d
                        ]
                      );
                    }
                  else if r == 2 then
                    {
                      imports = [ d ];
                      config = l.mkDefault d;
                    }
                  else
                    d
                )
              ];
            }
          )
          {
            s = s1;
            vs = [ ];
          }
          (builtins.genList (x: x) nm);
      hasDef = rnd (next s1) 2 == 0;
      declMod = l: {
        options.o = l.mkOption (
          (if sh.t == null then { } else { type = sh.t l; })
          // (
            if
              hasDef
              && builtins.elem sh.n [
                "listOf"
                "nullOr"
              ]
            then
              { default = [ "dflt" ]; }
            else
              { }
          )
        );
      };
    in
    {
      inherit i declMod;
      defVs = defs.vs;
      shape = sh.n;
      tree = false;
      obsPath = [
        "config"
        "o"
      ];
    };

  mkTreeSpec =
    i:
    let
      s1 = next (next (i * 7919 + 13));
      nm = 1 + rnd s1 4;
      defs =
        builtins.foldl'
          (
            acc: _:
            let
              x = treeN acc.s;
            in
            {
              s = next (next x.s);
              vs = acc.vs ++ [ (l: { config = x.v l; }) ];
            }
          )
          {
            s = s1;
            vs = [ ];
          }
          (builtins.genList (x: x) nm);
      ls = l: l.types.listOf l.types.str;
      op = l: d: l.mkOption ({ type = ls l; } // (if d then { default = [ "d" ]; } else { }));
      declMod = l: {
        freeformType = l.types.attrsOf (ls l);
        options.t = op l true;
        options.g.x = op l (rnd s1 2 == 0);
        options.g.h.y = op l true;
      };
    in
    {
      inherit i declMod;
      defVs = defs.vs;
      shape = "evalModuleTree-nested";
      tree = true;
      obsPath = [ "config" ];
    };

  mkSpec = i: if (i - (i / 4) * 4) == 3 then mkTreeSpec i else mkShapeSpec i;

  mkCleanArm =
    name: vocab: evalFn:
    gd.mkArm {
      inherit name vocab;
      eval = req: {
        config = builtins.removeAttrs (evalFn { inherit (req) modules; }).config [ "_module" ];
      };
    };

  referenceArm = mkCleanArm "nixpkgs" (vocabOf false lib) lib.evalModules;

  seam = gd.mkSeam {
    name = "gen-merge-generated-surface";
    referenceBody = {
      name = "nixpkgs";
      vocab = vocabOf false lib;
      evalModules = lib.evalModules;
    };
    install =
      impl:
      mkCleanArm "${impl.name}@surface" (vocabOf (impl.name != "nixpkgs") impl.vocab) impl.evalModules;
  };

  subjectHead = gd.mkSubject {
    reference = referenceArm;
    inherit seam;
    candidate = seam.install {
      name = "gen-merge";
      vocab = genMerge;
      evalModules = evalRequest;
    };
    claim = "G29 Face 1: bounded seeded generator over Gen-own types and nested wrappers";
  };

  subjectForeign = gd.mkSubject {
    reference = referenceArm;
    seam = gd.mkSeam {
      name = "gen-merge-generated-foreign";
      referenceBody = {
        name = "nixpkgs";
        vocab = vocabForeign lib;
        evalModules = lib.evalModules;
      };
      install = impl: mkCleanArm "${impl.name}@foreign" (vocabForeign impl.vocab) impl.evalModules;
    };
    candidate = mkCleanArm "gen-merge@foreign" (vocabForeign genMerge) evalRequest;
    claim = "G29 Face 2: bounded seeded generator with nixpkgs types through foreign boundary";
  };

  # Per-ID exact known divergence register entries for den-hoag-h76uk (NOT a broad allowlist)
  h76ukById = {
    "54" = {
      shape = "anything";
      kind = "value-mismatch";
      register = [
        (gd.register.mkEntry {
          path = [ "length" ];
          values = {
            reference = 1;
            candidate = 4;
          };
          ruling = "known divergence den-hoag-h76uk (case 54): types.anything concatenates equal lists";
        })
      ];
    };
    "73" = {
      shape = "anything";
      kind = "value-mismatch";
      register = [
        (gd.register.mkEntry {
          path = [
            "z"
            "w"
            "length"
          ];
          values = {
            reference = 1;
            candidate = 2;
          };
          ruling = "known divergence den-hoag-h76uk (case 73): types.anything concatenates equal lists";
        })
      ];
    };
  };

  evalThroughGd =
    subject: specs:
    let
      valFixtures = builtins.listToAttrs (
        map (sp: {
          name = "c${toString sp.i}";
          value = gd.mkFixture {
            comparison = "value";
            observables = {
              o = gd.observables.at sp.obsPath;
            };
            modules = l: [ (sp.declMod l) ] ++ map (v: v l) sp.defVs;
          };
        }) specs
      );
      thrFixtures = builtins.listToAttrs (
        map (sp: {
          name = "c${toString sp.i}";
          value = gd.mkFixture {
            comparison = "throws";
            observables = {
              o = gd.observables.at sp.obsPath;
            };
            modules = l: [ (sp.declMod l) ] ++ map (v: v l) sp.defVs;
          };
        }) specs
      );
      vRun = gd.mkRun {
        inherit subject;
        fixtures = valFixtures;
      };
      tRun = gd.mkRun {
        inherit subject;
        fixtures = thrFixtures;
      };
    in
    map (
      sp:
      let
        k = "c${toString sp.i}";
        vc = vRun.cells.${k}.o.candidate;
        tc = tRun.cells.${k}.o.candidate;
        idOk = vRun.cells.${k}.o.identity.green || tRun.cells.${k}.o.identity.green;
        kind =
          if vc.bothEvaluated && vc.green then
            "match-value"
          else if vc.bothEvaluated && !vc.green then
            "value-mismatch"
          else if tc.bothRefused == true then
            "match-refusal"
          else
            "refusal-mismatch";
      in
      {
        inherit (sp) i shape tree;
        inherit kind idOk;
        same = kind == "match-value" || kind == "match-refusal";
        divergences = vc.divergences;
        spec = sp;
      }
    ) specs;

  shrinkWithGd =
    subject: sp: origRow:
    let
      origPaths = map (d: d.path) origRow.divergences;
      evalDefs =
        ds:
        builtins.head (
          evalThroughGd subject [
            (sp // { defVs = ds; })
          ]
        );
      preserves =
        ds:
        let
          r = evalDefs ds;
        in
        r.kind == origRow.kind && (map (d: d.path) r.divergences) == origPaths;
      step =
        xs: idx:
        if idx >= builtins.length xs then
          xs
        else
          let
            cand =
              (builtins.genList (k: builtins.elemAt xs k) idx)
              ++ (builtins.genList (k: builtins.elemAt xs (idx + 1 + k)) (builtins.length xs - idx - 1));
          in
          if builtins.length cand >= 1 && preserves cand then step cand idx else step xs (idx + 1);
      shrunkDefs = step sp.defVs 0;
      reEval = evalDefs shrunkDefs;
      evalSide =
        arm: ds:
        let
          mods = l: [ (sp.declMod l) ] ++ map (v: v l) ds;
          res = builtins.tryEval (
            let
              raw = arm.eval { modules = mods arm.vocab; };
              val = gd.observables.at sp.obsPath raw;
            in
            builtins.deepSeq val val
          );
        in
        if res.success then
          {
            outcome = "value";
            value = res.value;
          }
        else
          { outcome = "refusal"; };
    in
    {
      inherit (sp) i shape;
      originalModuleCount = builtins.length sp.defVs + 1;
      shrunkModuleCount = builtins.length shrunkDefs + 1;
      shrunkKind = reEval.kind;
      candidateOutcome = evalSide subject.candidate shrunkDefs;
      referenceOutcome = evalSide subject.reference shrunkDefs;
      shrunkDefsRendered = map (d: d renderVocab) shrunkDefs;
    };

  face1Specs = builtins.genList (k: mkSpec (seed0 + k)) count;
  face1Rows = evalThroughGd subjectHead face1Specs;
  face2Rows = evalThroughGd subjectForeign (builtins.genList (k: mkSpec (seed0 + k)) foreignCount);

  face1Failures = builtins.filter (r: !r.same) face1Rows;
  # Per-ID exact h76uk register check: another case cannot substitute, and a refusal-mismatch cannot slip under []
  h76ukApplied = map (
    r:
    let
      k = toString r.i;
      exp = if h76ukById ? ${k} then h76ukById.${k} else null;
      reg =
        if exp == null then
          {
            discharged = false;
            unregistered = r.divergences;
            missing = [ ];
            registered = [ ];
          }
        else
          gd.register.apply {
            register = exp.register;
            divergences = r.divergences;
          };
    in
    {
      inherit (r) i shape kind;
      shapeMatches = exp != null && r.shape == exp.shape;
      kindMatches = exp != null && r.kind == exp.kind;
      inherit (reg)
        discharged
        unregistered
        missing
        registered
        ;
    }
  ) face1Failures;

  firstFail = if face1Failures == [ ] then null else builtins.head face1Failures;
  shrunk = if firstFail == null then null else shrinkWithGd subjectHead firstFail.spec firstFail;
in
{
  inherit
    face1Specs
    face1Rows
    face2Rows
    face1Failures
    h76ukApplied
    shrunk
    ;
}
