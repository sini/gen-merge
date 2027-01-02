# THE PER-PROCESS CELLS — fixtures whose verdict is a PROCESS EXIT, one fixture per process.
#
# WHY THESE CANNOT BE SUITE CELLS. The subject cell observes `infinite recursion encountered`,
# which aborts the evaluator: `tryEval` does not catch it, so there is no message a suite cell
# could read and no boolean it could return. The assertion IS the exit status and the channel it
# died on, read by the runner in `tests-process.nix`, which evaluates each arm in its OWN process.
#
# Wiring: each dependency through its own `lib/` entry with explicit arguments, the way
# `../lib/default.nix`'s formals name them. Sources arrive as ARGUMENTS rather than through
# `fetchTree` because the runner evaluates inside the build sandbox, where fetching is impossible.
#
# The two ADMITTED-AS-nta-CHILDREN cells (`nta-extra-modules`, `nta-aspect-module`)
# relocated to gen-aspects' own `ci/` (ADR-0037): they drove gen-schema
# and gen-aspects as CI-only VALUES here, which closed a cycle in the test graph once Unit 2
# published gen-aspects to main. gen-aspects' graph already carries gen-merge and gen-schema, so
# they keep their coverage there with no CI-only pin at all.
{
  arm,
  libSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genTypesSrc,
  genAlgebraSrc,
  genMemoSrc,
  genScopeSrc,
  # A trace label generated fresh per run by the runner, which counts its lines on stderr.
  label ? "",
  nixpkgsSrc ? null,
  # The value-chain cells' length, set by the runner per evaluator family; unset, those cells throw.
  chainK ? "",
}:
let
  prelude = import "${genPreludeSrc}/lib";
  identity = import "${genIdentitySrc}/lib";
  algebra = import "${genAlgebraSrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  m = import libSrc {
    inherit prelude;
    types = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
    memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
    scope = import "${genScopeSrc}/lib" {
      inherit
        algebra
        graph
        identity
        prelude
        ;
    };
  };
  opt = m.mkOption {
    type = m.types.str;
    default = "d";
  };
  on = m.mkOption {
    type = m.types.str;
    default = "on";
  };
  eval = modules: m.evalModuleTree { } modules;
  # `nullOr^chainK int` holding `defs`, read as whether it serves: `false` is a catchable refusal.
  nullorRefuseGen =
    defs:
    let
      nest = n: if n == 0 then m.types.int else m.types.nullOr (nest (n - 1));
      v =
        (eval (
          [ { options.s = m.mkOption { type = nest (builtins.fromJSON chainK); }; } ]
          ++ map (d: { s = d; }) defs
        )).config.s;
    in
    (builtins.tryEval (builtins.deepSeq v v)).success;
  nullorRefuseNixpkgs =
    defs:
    let
      np = import "${nixpkgsSrc}/lib";
      nest = n: if n == 0 then np.types.int else np.types.nullOr (nest (n - 1));
      v =
        (np.evalModules {
          modules = [
            { options.s = np.mkOption { type = nest (builtins.fromJSON chainK); }; }
          ]
          ++ map (d: { config.s = d; }) defs;
        }).config.s;
    in
    (builtins.tryEval (builtins.deepSeq v v)).success;
  # `nullOr^chainK int` holding `defs`, with the leaf type forced before the chain is read: the leaf's first force
  # no longer sits under the chain's bottom hop, so a leaf refusal's depth over the serve is its own tail.
  nullorTailGen =
    defs:
    let
      nest = n: if n == 0 then m.types.int else m.types.nullOr (nest (n - 1));
    in
    (eval (
      [
        { options.s = m.mkOption { type = builtins.seq m.types.int (nest (builtins.fromJSON chainK)); }; }
      ]
      ++ map (d: { s = d; }) defs
    )).config.s;
  # The left-nested union chain L(chainK), L(0) = int and L(n) = either L(n − 1) int, holding `defs`: `oneOf`'s
  # shape, where every member choice asks the nested union's head judgement.
  eitherChainGen =
    defs:
    let
      nest = n: if n == 0 then m.types.int else m.types.either (nest (n - 1)) m.types.int;
    in
    (eval (
      [ { options.s = m.mkOption { type = nest (builtins.fromJSON chainK); }; } ]
      ++ map (d: { s = d; }) defs
    )).config.s;
  eitherChainNixpkgs =
    defs:
    let
      np = import "${nixpkgsSrc}/lib";
      nest = n: if n == 0 then np.types.int else np.types.either (nest (n - 1)) np.types.int;
    in
    (np.evalModules {
      modules = [
        { options.s = np.mkOption { type = nest (builtins.fromJSON chainK); }; }
      ]
      ++ map (d: { config.s = d; }) defs;
    }).config.s;
  # `chainK` instances of a gen submodule under a stock freeform `attrsOf (oneOf …)` of `members` members, read whole.
  freeformQuestion =
    members:
    let
      np = import "${nixpkgsSrc}/lib";
      n = builtins.fromJSON chainK;
      type = np.types.attrsOf (
        np.types.oneOf (
          builtins.genList (i: np.types.enum [ "m${toString i}" ]) (members - 1) ++ [ np.types.int ]
        )
      );
      v =
        (eval [
          { options.o = m.mkOption { type = m.types.attrsOf (m.types.submodule { freeformType = type; }); }; }
          {
            o = builtins.listToAttrs (
              builtins.genList (i: {
                name = "k${toString i}";
                value.a = i;
              }) n
            );
          }
        ]).config.o;
    in
    builtins.deepSeq v (builtins.length (builtins.attrNames v));
  # `chainK` unions around `int`, nested to one side or built by `oneOf`, holding `defs`; every other member is `str`.
  unionChoice =
    shape: defs:
    let
      t = m.types;
      members = builtins.genList (_: t.str) (builtins.fromJSON chainK);
    in
    (eval (
      [
        {
          options.s = m.mkOption {
            type =
              if shape == "left" then
                builtins.foldl' t.either t.int members
              else if shape == "right" then
                builtins.foldl' (below: member: t.either member below) t.int members
              else
                t.oneOf ([ t.int ] ++ members);
          };
        }
      ]
      ++ map (d: { s = d; }) defs
    )).config.s;
  # whether a value serves: `false` is a catchable refusal
  serves = v: (builtins.tryEval (builtins.deepSeq v v)).success;
  # k options p1 … pk at the root or under `q` (a group with no definitions), p_i's default reading p_(i-1)
  # under d held frames; each hop is a direct selection, so the chain holds only the engine's frames per hop
  valueChain =
    group: d: k:
    let
      np = import "${nixpkgsSrc}/lib";
      nm = i: "p${toString i}";
      held =
        x:
        let
          f = n: if n == 0 then x else f (n - 1) && true;
        in
        f d;
      opt =
        default:
        np.mkOption {
          type = np.types.int;
          inherit default;
        };
      root = [
        { options.${nm 0} = opt 0; }
      ]
      ++ map (
        i:
        { config, ... }:
        {
          options.${nm i} = opt (if held (config.${nm (i - 1)} >= 0) then i else -1);
        }
      ) (np.range 1 k);
      nest = [
        { options.q.${nm 0} = opt 0; }
      ]
      ++ map (
        i:
        { config, ... }:
        {
          options.q.${nm i} = opt (if held (config.q.${nm (i - 1)} >= 0) then i else -1);
        }
      ) (np.range 1 k);
    in
    if group then (eval nest).config.q.${nm k} else (eval root).config.${nm k};
  # k options `np.either np.str (np.either np.str leaf)`, `leaf` an ad-hoc `// { check }` copy of a gen container over a
  # gen submodule: an incoherent v2 member stating a module set, the only member of the union `adHocChecked` could
  # catch, and it exempts it
  eitherGateModset =
    k:
    let
      np = (import "${nixpkgsSrc}/lib").types;
      sub = {
        key = "either-gate-modset-sub";
        options.a = m.mkOption {
          type = np.int;
          default = 0;
        };
      };
      leaf0 = m.types.nullOr (m.types.submodule sub);
      leaf = leaf0 // {
        check = v: leaf0.check v && (!(builtins.isAttrs v) || (v.a or 0) != 2);
      };
      ks = builtins.genList (i: "o${toString i}") k;
      cfg =
        (eval [
          {
            options = builtins.listToAttrs (
              map (n: {
                name = n;
                value = m.mkOption { type = np.either np.str (np.either np.str leaf); };
              }) ks
            );
          }
          {
            config = builtins.listToAttrs (
              map (n: {
                name = n;
                value = {
                  a = 1;
                };
              }) ks
            );
          }
        ]).config;
    in
    builtins.foldl' (s: n: s + cfg.${n}.a) 0 ks;
  # `<name>:<q>` read off the child `x` of an `attrsOf (submodule …)` whose second module is `extra`.
  nameAt =
    extra:
    (eval [
      {
        options.s = m.mkOption {
          type = m.types.attrsOf (
            m.types.submodule [
              (
                { name, q, ... }:
                {
                  options.a = m.mkOption {
                    type = m.types.str;
                    default = "${name}:${q}";
                  };
                }
              )
              extra
            ]
          );
        };
      }
      { s.x = { }; }
    ]).config.s.x.a;

  # THE SPY: the same library over an evaluator whose `eval` traces `label`,
  # so the label's count on stderr is the number of independent gen-scope evaluations.
  scope = import "${genScopeSrc}/lib" {
    inherit
      algebra
      graph
      identity
      prelude
      ;
  };
  spied = import libSrc {
    inherit prelude;
    types = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
    memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
    scope = scope // {
      # A declaration-only evaluation (no `definitions`/`positions` attribute) is
      # ALSO traced `<label>-plain`, so a census can tell a standalone side-evaluation from one that
      # threads as a proper child carrying definitions (the same distinction `u2-probe.nix`, the
      # landing gate's own fixture, already draws). Additive: the bare `label` trace every existing
      # cell's `traced()` counts still fires exactly once per call, unconditionally.
      eval =
        o: attributes: s:
        builtins.trace label (
          if attributes ? definitions || attributes ? positions then
            scope.eval o attributes s
          else
            builtins.trace "${label}-plain" (scope.eval o attributes s)
        );
    };
  };
  st = spied.types;
  sub = st.submodule { options.x = spied.mkOption { type = st.int; }; };
  spiedAt =
    type: defs:
    (spied.evalModuleTree { } (
      [ { options.o = spied.mkOption { inherit type; }; } ] ++ map (d: { config.o = d; }) defs
    )).config.o;
  # U2-l: a module that traces `label` each time it is APPLIED, in a member's shared module set.
  tracedSub = st.submodule (
    _:
    builtins.trace label {
      options.x = spied.mkOption { type = st.int; };
    }
  );
  spiedCore = import "${libSrc}/modules.nix" {
    inherit prelude;
    priority = import "${libSrc}/priority.nix" { inherit prelude; };
    memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
    inherit scope;
    strategies = ct;
    types = genTypesLib;
    # The published leaves, the knot `lib/default.nix` ties as `completedLeaves`.
    leaves = spied.types;
  };
  genTypesLib = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
  # The core seam's own vocabulary, tied to it as `ci/flake.nix` ties `genMergeVocab`.
  ct = import "${libSrc}/types.nix" {
    inherit prelude;
    types = genTypesLib;
    core = spiedCore;
  };
  lazyUnionAt =
    defs:
    spiedCore.evalModuleTreeExposed {
      modules = [
        { options.o = spied.mkOption { type = ct.lazyAttrsOf (ct.either tracedSub st.str); }; }
      ]
      ++ map (d: { config.o = d; }) defs;
    };
  # `attrsOf (attrsOf sub)` with n modules each defining `o.a.k<i>`, so the inner
  # `attrsOf sub` at `o.a` is keyed over-approximately over n definitions with n distinct keys. The
  # whole value is forced; the cell answers its key count, n.
  # One level of n unkeyed modules before one keyed module; the served list is forced. The runner
  # reads the process's list bytes at three sizes.
  prefixKeyed =
    n:
    builtins.length
      (eval [
        {
          options.l = m.mkOption {
            type = m.types.listOf m.types.str;
            default = [ ];
          };
        }
        {
          imports = builtins.genList (i: { config.l = [ "v${toString i}" ]; }) n ++ [
            {
              key = "the-one-keyed";
              config.l = [ "k" ];
            }
          ];
        }
      ]).config.l;
  # A registry of n minted instances (each declares `id_hash`), one warm evaluation from its prior;
  # the result is forced, which reads both identity maps. The runner reads the process's set bytes at three sizes.
  identityWalk =
    n:
    let
      inst.options = {
        id_hash = m.mkOption { type = m.types.str; };
        addr = m.mkOption { type = m.types.str; };
      };
      base = [
        {
          options.hosts = m.mkOption { type = m.types.attrsOf (m.types.submodule inst); };
          options.nodeId = m.mkOption {
            type = m.types.str;
            default = "";
          };
        }
        {
          config.hosts = builtins.listToAttrs (
            builtins.genList (i: {
              name = "h${toString i}";
              value = {
                id_hash = "id${toString i}";
                addr = "a${toString i}";
              };
            }) n
          );
        }
      ];
      edit.config.nodeId = "node-1";
      warm = (eval base).warmDecision.next { editedModules = [ edit ]; } (base ++ [ edit ]);
    in
    builtins.deepSeq warm.config "${warm.warmDecision.mode}-${toString (builtins.length (builtins.attrNames warm.config.hosts))}";
  # The warm identity walk over a `listOf` registry of n minted instances, one warm evaluation from
  # its prior: the list limb of `identityWalk`.
  identityWalkList =
    n:
    let
      inst.options = {
        id_hash = m.mkOption { type = m.types.str; };
        addr = m.mkOption { type = m.types.str; };
      };
      base = [
        {
          options.hosts = m.mkOption { type = m.types.listOf (m.types.submodule inst); };
          options.nodeId = m.mkOption {
            type = m.types.str;
            default = "";
          };
        }
        {
          config.hosts = builtins.genList (i: {
            id_hash = "id${toString i}";
            addr = "a${toString i}";
          }) n;
        }
      ];
      edit.config.nodeId = "node-1";
      warm = (eval base).warmDecision.next { editedModules = [ edit ]; } (base ++ [ edit ]);
    in
    builtins.deepSeq warm.config "${warm.warmDecision.mode}-${toString (builtins.length warm.config.hosts)}";
  # A chain of k warm evaluations over a registry of 400 minted instances, each started from the one
  # before it, each edit appending to a list option disjoint from the registry.
  identityChain =
    k:
    let
      inst.options = {
        id_hash = m.mkOption { type = m.types.str; };
        addr = m.mkOption { type = m.types.str; };
      };
      base = [
        {
          options.hosts = m.mkOption { type = m.types.attrsOf (m.types.submodule inst); };
          options.notes = m.mkOption {
            type = m.types.listOf m.types.str;
            default = [ ];
          };
        }
        {
          config.hosts = builtins.listToAttrs (
            builtins.genList (i: {
              name = "h${toString i}";
              value = {
                id_hash = "id${toString i}";
                addr = "a${toString i}";
              };
            }) 400
          );
        }
      ];
      edit = i: { config.notes = [ "e${toString i}" ]; };
      step =
        acc: i:
        let
          e = acc.last.warmDecision.next { editedModules = [ (edit i) ]; } (
            base ++ builtins.genList (j: edit (j + 1)) i
          );
        in
        builtins.deepSeq e.config {
          last = e;
          modes = acc.modes ++ [ e.warmDecision.mode ];
        };
      chain = builtins.foldl' step {
        last = eval base;
        modes = [ ];
      } (builtins.genList (i: i + 1) k);
    in
    "${builtins.concatStringsSep "," chain.modes}-${toString (builtins.length chain.last.config.notes)}";
  keyWalkWide =
    n:
    let
      sub = m.types.submodule { options.x = m.mkOption { type = m.types.int; }; };
      c =
        (eval (
          [ { options.o = m.mkOption { type = m.types.attrsOf (m.types.attrsOf sub); }; } ]
          ++ builtins.genList (i: { config.o.a."k${toString i}".x = i; }) n
        )).config.o;
    in
    builtins.deepSeq c (builtins.length (builtins.attrNames c.a));
  # `n` options, each declared twice so that its type is a MET record (one per option), and
  # each defined; the served values are forced. `mode` picks the met record's producer: `val`, meetOf's
  # record over a foreign `addCheck`; `box`, a `listOf` over it; `s2`, meetOf's foreign-`verify` record;
  # `s3`, metWith's held record. The runner reads the process's thunks at n = 100 and 200.
  # A chain of `d` gen `listOf` over a submodule, its module set read off the outer type: the spine walks the chain,
  # and each gen container on it answers its own `getSubModules` once the rest of the chain is shown to bottom out,
  # so the walk is quadratic in the depth (`tests-process.nix` holds the bound).
  spineCost =
    d:
    let
      sub = m.types.submodule { options.a = m.mkOption { type = m.types.int; }; };
      nest = k: if k == 0 then sub else m.types.listOf (nest (k - 1));
    in
    builtins.length (nest d).getSubModules;
  # A chain of `n` levels with a stock option type stating no `verify` imported through the published `mkOptionType`
  # at EVERY level: `deep`, `attrsOf` nested; `union`, `either (import (attrsOf <below>)) int` nested; `hit`, M3's
  # witness host (`deriveType`'s return over a stock copy) at the bottom, read in nixpkgs' `lib.evalModules`, where
  # every import fires M3. Each import's `rebuildClosed.below` reads the verdicts its child import carries, so the walks
  # add a constant per level (`tests-process.nix` holds the bound). `deep` and `union` read 1; `hit` reads 0 (refused).
  importChainCost =
    shape: n:
    let
      np = (import "${nixpkgsSrc}/lib").types;
      nl = import "${nixpkgsSrc}/lib";
      imp = m.mkOptionType;
      val = d: if d == 0 then 1 else { k = val (d - 1); };
      one = t: [
        { options.x = m.mkOption { type = t; }; }
        { config.x = val n; }
      ];
      deep = d: if d == 0 then np.int else imp (np.attrsOf (deep (d - 1)));
      union = d: if d == 0 then np.int else np.either (imp (np.attrsOf (union (d - 1)))) np.int;
      gs = m.types.submodule {
        key = "import-chain-cost-gs";
        options.a = m.mkOption {
          type = m.types.int;
          default = 0;
        };
        options.b = m.mkOption {
          type = m.types.int;
          default = 0;
        };
      };
      hasN =
        k: v:
        v == k
        || builtins.isAttrs v && builtins.any (hasN k) (builtins.attrValues v)
        || builtins.isList v && builtins.any (hasN k) v;
      # a caller's copy: its check is a plain function, so the door states it incoherent
      copy =
        t:
        t
        // {
          check = v: t.check v && !(hasN 3 v);
          verify = v: if hasN 2 v then "import-chain-cost: verify rejects 2" else null;
        };
      host = imp (np.either (m.types.deriveType { } "import-chain-cost" (copy (np.attrsOf gs))) np.int);
      hit = d: if d == 0 then host else imp (np.attrsOf (hit (d - 1)));
      wv = d: if d == 0 then { n.a = 1; } else { k = wv (d - 1); };
      config = c: builtins.deepSeq c 1;
    in
    if shape == "hit" then
      let
        ev =
          (nl.evalModules {
            modules = [
              { options.x = nl.mkOption { type = hit n; }; }
              { x = wv n; }
            ];
          }).config.x;
      in
      if (builtins.tryEval (builtins.deepSeq ev ev)).success then 1 else 0
    else
      config (m.evalModuleTree { } (one (if shape == "deep" then deep n else union n))).config;

  # n options of a nixpkgs container chain eight levels deep over a gen submodule, each defined at full depth and read
  # whole: U1 is `uniq (lazyAttrsOf^8 sub)` (lazy levels), U2 is `coercedTo str (attrsOf^8 (listOf sub))` (strict levels
  # over a list level). Each level's `canNest` is read off the FACTS its parent level holds, so the foreign suffix is
  # walked once per chain; a walk per level costs quadratically in the depth. The runner reads the thunks one option adds.
  foreignShareCost =
    shape: n:
    let
      nl = import "${nixpkgsSrc}/lib";
      np = nl.types;
      sub = m.types.submodule {
        options.x = m.mkOption {
          type = m.types.int;
          default = 1;
        };
      };
      pow =
        k: f: x:
        if k == 0 then x else f (pow (k - 1) f x);
      wrap = v: { a = v; };
      type =
        if shape == "U1" then
          np.uniq (pow 8 np.lazyAttrsOf sub)
        else
          np.coercedTo np.str (s: { }) (pow 8 np.attrsOf (np.listOf sub));
      def = if shape == "U1" then pow 8 wrap { x = 7; } else pow 8 wrap [ { x = 7; } ];
      leaf =
        v:
        if shape == "U1" then
          (pow 8 (f: w: f w.a) (w: w) v).x
        else
          (builtins.head (pow 8 (f: w: f w.a) (w: w) v)).x;
      names = builtins.genList (i: "o${toString i}") n;
      cfg =
        (eval [
          {
            options = builtins.listToAttrs (map (k: nl.nameValuePair k (m.mkOption { inherit type; })) names);
          }
          { config = builtins.listToAttrs (map (k: nl.nameValuePair k def) names); }
        ]).config;
      vs = map (k: cfg.${k}) names;
    in
    builtins.deepSeq vs (builtins.foldl' (s: v: s + leaf v) 0 vs);
  graphCost =
    removal: n:
    let
      decl.options.x = m.mkOption {
        type = m.types.listOf m.types.str;
        default = [ ];
      };
      mods = [
        decl
      ]
      ++ builtins.genList (i: { x = [ "m${toString i}" ]; }) n
      ++ [ (if removal then { disabledModules = [ { key = ":anon-2"; } ]; } else { }) ];
    in
    builtins.length (builtins.filter (g: g.disabled) (m.evalModuleTree { } mods).graph);
  # n option groups (`g<i>`), each holding one leaf `x`, one declaring module, every leaf's served `loc` read and no
  # declaring site read: the served tree forces each group and reads none of its sites. The runner reads the
  # process's thunks at n = 100 and 400.
  servedGroupCost =
    n:
    let
      names = builtins.genList (i: "g${toString i}") n;
      o =
        (eval [
          {
            _file = "decl.nix";
            options = builtins.listToAttrs (
              map (k: {
                name = k;
                value.x = opt;
              }) names
            );
          }
        ]).options;
      locs = builtins.concatMap (k: o.${k}.x.loc) names;
    in
    builtins.deepSeq locs n;
  # n options one module declares at depth d (`p0` … `p<d-1>` . `o<i>`), every option's served `declarations` read:
  # each leaf's sites are the trie node the served tree descends (`serveOptions`), never a walk from the trie's root.
  # The runner reads the process's calls and thunks at n = 100 and 400, at d = 2 and 12.
  declSitesCost =
    d: n:
    let
      spine = builtins.genList (i: "p${toString i}") d;
      names = builtins.genList (i: "o${toString i}") n;
      nest = ks: v: if ks == [ ] then v else { ${builtins.head ks} = nest (builtins.tail ks) v; };
      grp =
        builtins.foldl' (o: k: o.${k})
          (eval [
            {
              _file = "decl.nix";
              options = nest spine (
                builtins.listToAttrs (
                  map (k: {
                    name = k;
                    value = opt;
                  }) names
                )
              );
            }
          ]).options
          spine;
      files = builtins.concatMap (k: grp.${k}.declarations) names;
    in
    builtins.deepSeq files (builtins.length files);
  # n keys of a DECLARED `lazyAttrsOf (listOf submodule)` option, each defined only under `mkIf false`, every key read:
  # each read is the element's empty value, asked of the evaluation's accessor (`evAt`'s container half).
  # The runner reads the process's thunks at n = 100 and 400.
  emptyReadCost =
    n:
    let
      sub = m.types.submodule {
        options.a = m.mkOption {
          type = m.types.str;
          default = "x";
        };
      };
      keys = builtins.genList (i: "k${toString i}") n;
      o =
        (eval [
          { options.o = m.mkOption { type = m.types.lazyAttrsOf (m.types.listOf sub); }; }
          {
            config.o = builtins.listToAttrs (
              map (k: {
                name = k;
                value = m.mkIf false [ ];
              }) keys
            );
          }
        ]).config.o;
    in
    builtins.length (builtins.filter (k: o.${k} == [ ]) keys);
  # n key pairs of nixpkgs' `attrListOf` over a passing `addCheck` on a gen submodule, at depth d (1, 2 or 4, the
  # levels below it nixpkgs `listOf`s), each key defined twice: two entries at one loc, so every element is read
  # through the shared-loc arm and folded by the host's child (`entriesRead`, `childFold`), where the check owed at
  # its position is found by walking the chain. The runner reads the process's thunks at n = 100 and 300.
  # n options declared through the closed-set declaration fold, every value forced: `single`, one declaring tree
  # beside a module that only defines, so each option has one declaring tree, and the guard's copy of it is the
  # body's; `multi`, two trees of n options each sharing group `s`, folded with no per-tree copy at the level they
  # share. The runner reads the process's allocated bytes at n = 100 and 400.
  declShareCost =
    shape: n:
    let
      decls =
        p:
        builtins.listToAttrs (
          builtins.genList (i: {
            name = "${p}${toString i}";
            value = opt;
          }) n
        );
      c =
        (eval (
          if shape == "single" then
            [
              { options.s = decls "o"; }
              { config.s.o0 = "x"; }
            ]
          else
            [
              { options.s = decls "p"; }
              { options.s = decls "q"; }
            ]
        )).config;
    in
    builtins.length (builtins.attrNames (builtins.deepSeq c c).s);
  childFoldCost =
    d: n:
    let
      np = (import "${nixpkgsSrc}/lib").types;
      sub = m.types.submodule {
        options.a = m.mkOption {
          type = m.types.str;
          default = "x";
        };
      };
      wrap = k: el: if k == 0 then el else np.listOf (wrap (k - 1) el);
      leaf = k: v: if k == 0 then v else [ (leaf (k - 1) v) ];
      v = leaf (d - 1) { a = "y"; };
      o =
        (eval [
          { options.o = m.mkOption { type = np.attrListOf (wrap (d - 1) (np.addCheck sub (_: true))); }; }
          {
            config.o = builtins.concatMap (
              i:
              let
                e = {
                  "k${toString i}" = v;
                };
              in
              [
                e
                e
              ]
            ) (builtins.genList (i: i) n);
          }
        ]).config.o;
    in
    builtins.length (builtins.deepSeq o o);
  # n positioned children of an `attrsOf` submodule, each reading one site that re-evaluates its published
  # module set: its `moduleType` reused as an option type, `extendModules`, or
  # `moduleType.emptyValue`. On gen's engine, or on nixpkgs' (the reference arm), over one construction.
  reuseCost =
    gen: site: n:
    let
      L = if gen then m else import "${nixpkgsSrc}/lib";
      typeMod =
        { moduleType, extendModules, ... }:
        {
          _file = "type.nix";
          options = {
            v = L.mkOption { default = 1; };
            again = L.mkOption {
              type = moduleType;
              default = { };
            };
            extN = L.mkOption { default = (extendModules { modules = [ { _file = "ext.nix"; } ]; }).config.v; };
            emptyV = L.mkOption { default = moduleType.emptyValue.value.v; };
          };
        };
      mods = [
        {
          _file = "decl.nix";
          options.xs = L.mkOption {
            type = L.types.attrsOf (L.types.submodule [ typeMod ]);
            default = { };
          };
        }
        {
          _file = "cfg.nix";
          config.xs = builtins.listToAttrs (
            builtins.genList (i: {
              name = "c${toString i}";
              value.v = i;
            }) n
          );
        }
      ];
      r = if gen then m.evalModuleTree { } mods else L.evalModules { modules = mods; };
      read = c: if site == "again" then c.again.v else c.${site};
    in
    builtins.foldl' (a: c: a + read c) 0 (builtins.attrValues r.config.xs);
  # One option defined through a stock nixpkgs rename, whose alias leaf runs the staged declaration
  # passes, or defined directly, which runs none.
  stagedCost =
    renamed:
    let
      nl = import "${nixpkgsSrc}/lib";
    in
    (eval (
      [ { options.new = m.mkOption { type = m.types.int; }; } ]
      ++ (
        if renamed then
          [
            (nl.mkRenamedOptionModule [ "old" ] [ "new" ])
            { old = 3; }
          ]
        else
          [ { new = 3; } ]
      )
    )).config.new;
  # ONE OPTION REDECLARED THROUGH THE `mkOptionType` DOOR (ADR-0039 THE MEET, ADR-0032): `n` declarations, each its own
  # `m.mkOptionType` call over nixpkgs' `int` (`plain`) or `enum` (`enum`, the first declaration `[ "a" "c" ]` less "a" by
  # `addCheck`, the rest `[ "b" ]`), or over gen's own `int` (`gen`, records stating `verify`), and one definition every
  # check admits, forced. Each call mints a distinct value, so the fold's debt grows one form per declaration, which every
  # later step owes.
  doorRedeclared =
    shape: n:
    let
      np = (import "${nixpkgsSrc}/lib").types;
      ty =
        i:
        if shape == "enum" then
          (
            if i == 0 then
              np.addCheck (np.enum [
                "a"
                "c"
              ]) (v: v != "a")
            else
              np.enum [ "b" ]
          )
        else if shape == "gen" then
          m.types.int
        else
          np.int;
      v =
        (eval (
          builtins.genList (i: { options.o = m.mkOption { type = m.mkOptionType (ty i); }; }) n
          ++ [ { config.o = if shape == "enum" then "b" else 2; } ]
        )).config.o;
    in
    builtins.deepSeq v v;
  # how often the door's declared checks run: `n` declarations, each its own check closure tracing the runner's label;
  # `pat` draws the declarations from shared records (a record reused is one value, owed once), else each is its own
  doorOwedCount =
    pat:
    let
      np = (import "${nixpkgsSrc}/lib").types;
      rec' = _: m.mkOptionType (np.addCheck np.int (v: builtins.trace label (builtins.isInt v)));
      recs = builtins.genList rec' (builtins.foldl' (a: b: if b > a then b else a) 0 pat);
      v =
        (eval (
          map (r: { options.o = m.mkOption { type = builtins.elemAt recs (r - 1); }; }) pat
          ++ [ { config.o = 2; } ]
        )).config.o;
    in
    builtins.deepSeq v v;
  metCost =
    mode: n:
    let
      nl = import "${nixpkgsSrc}/lib";
      np = nl.types;
      t = m.types;
      even = v: builtins.bitAnd v 1 == 0;
      attrsInt = np.attrsOf np.int;
      evenFold = m.mkOptionType (
        let
          self = nl.mkOptionType {
            name = "evenFold";
            check = {
              __functor = _: builtins.isInt;
              isV2MergeCoherent = true;
            };
            merge =
              loc: defs:
              let
                v = nl.mergeEqualOption loc defs;
              in
              if even v then v else throw "odd";
            functor = np.defaultFunctor "evenFold" // {
              type = _: self;
              payload = { };
              binOp = _a: _b: { };
            };
            typeMerge = f: if f.name == "int" || f.name == "evenFold" then np.int else null;
          };
        in
        self
      );
      decl = {
        val = [
          (np.addCheck t.int even)
          t.int
        ];
        box = [
          (t.listOf (np.addCheck t.int even))
          (t.listOf t.int)
        ];
        s2 = [
          (
            attrsInt
            // {
              verify = v: if builtins.all (x: x < 10) (builtins.attrValues v) then null else "rejected";
            }
          )
          attrsInt
        ];
        s3 = [
          evenFold
          t.int
        ];
      };
      v =
        {
          val = 2;
          box = [ 2 ];
          s2.a = 2;
          s3 = 2;
        }
        .${mode};
      names = builtins.genList (i: "o${toString i}") n;
      e = eval (
        map (ty: {
          options = builtins.listToAttrs (
            map (k: {
              name = k;
              value = m.mkOption { type = ty; };
            }) names
          );
        }) decl.${mode}
        ++ [
          {
            config = builtins.listToAttrs (
              map (k: {
                name = k;
                value = v;
              }) names
            );
          }
        ]
      );
      vals = map (k: e.config.${k}) names;
    in
    builtins.deepSeq vals (builtins.length vals);
  # n options of one type whose fold the engine guards by comparing the record's `admits` and fold with its
  # completion's, each declared once and defined inside the type, every option's value forced through the shape's
  # projection (a type-valued option is not deep-forced through its cyclic `completed`).
  witnessedFoldCost =
    shape: n:
    let
      np = (import "${nixpkgsSrc}/lib").types;
      t = m.types;
      id = v: v;
      shapes = {
        # the declared option's fold (`mergeOptionWith`)
        decl-attrs = {
          ty = t.attrs;
          v.a = 1;
          show = id;
        };
        decl-deferredModule = {
          ty = t.deferredModule;
          v = { };
          show = builtins.typeOf;
        };
        decl-optionType = {
          ty = t.optionType;
          v = t.int;
          show = v: v.name;
        };
        # an element's fold (`mergeDefsWith`)
        attrsOf-attrs = {
          ty = t.attrsOf t.attrs;
          v.k.a = 1;
          show = id;
        };
        # a partial container's element fold (`mergeDefsPartial`), its elements forced
        partialAttrsOf-attrs = {
          ty = m.partialAttrsOf t.attrs;
          v.k.a = 1;
          show = id;
        };
        # one door-imported type, bound once
        door-shared = {
          ty = m.mkOptionType np.int;
          v = 1;
          show = id;
        };
      };
      s = shapes.${shape};
      names = builtins.genList (i: "o${toString i}") n;
      e = eval [
        {
          options = builtins.listToAttrs (
            map (k: {
              name = k;
              value = m.mkOption { type = s.ty; };
            }) names
          );
        }
        {
          config = builtins.listToAttrs (
            map (k: {
              name = k;
              value = s.v;
            }) names
          );
        }
      ];
      vals = map (k: s.show e.config.${k}) names;
    in
    builtins.deepSeq vals (builtins.length vals);
  # one option declared twice, gen's containers `k` deep around the first declaration and nixpkgs' around the second:
  # two plain containers of entries, or a collection its entries can read for the second
  collectionJoinCost =
    form: k:
    let
      t = m.types;
      nl = import "${nixpkgsSrc}/lib";
      np = nl.types;
      deep =
        n: f: x:
        if n == 0 then x else f (deep (n - 1) f x);
      entry =
        name:
        t.submodule {
          options.${name} = m.mkOption {
            type = t.int;
            default = 7;
          };
        };
      second =
        if form then
          t.collectionOf {
            args = own: { siblings = own; };
            finish = r: r;
          } (entry "n")
        else
          t.attrsOf (entry "n");
      r = eval [
        {
          options.o = m.mkOption {
            type = deep k t.attrsOf (np.attrsOf (np.submodule { options.w = nl.mkOption { default = 7; }; }));
          };
        }
        { options.o = m.mkOption { type = deep k np.attrsOf second; }; }
        { config.o = deep k (a: { inherit a; }) { c = { }; }; }
      ];
      c = (deep k (v: v.a) r.config.o).c;
    in
    c.n + c.w;
  childResult =
    r: key:
    (r._evaluation.get (scope.mintNtaId {
      host = "module-tree";
      name = "nested";
      group = "[\"o\"]";
      key = key;
    }) "result").config;

  # a module reading `f` of its arguments, deep-forced inside the evaluation, on the module system `M`
  # (gen-merge or nixpkgs' lib), read back as the option `r`
  mtEval =
    M: modules:
    if M ? evalModuleTree then M.evalModuleTree { } modules else M.evalModules { inherit modules; };
  mtRegress =
    M: f:
    (mtEval M [
      { options.a = M.mkOption { default = 1; }; }
      (
        { config, moduleType, ... }@a:
        {
          options.r = M.mkOption { default = (builtins.tryEval (builtins.deepSeq (f a) true)).success; };
        }
      )
    ]).config.r;
  mtDepth =
    M:
    let
      emptyOf = t: if M ? evalModuleTree then t.whenEmpty.value else t.emptyValue.value;
    in
    (mtEval M [
      (
        { moduleType, ... }:
        {
          options.d = M.mkOption {
            default =
              let
                r = builtins.tryEval (emptyOf moduleType).d;
              in
              if r.success then r.value + 1 else 0;
          };
        }
      )
    ]).config.d;
  # a module whose own `_module.check` is computed from its evaluation's `moduleType`, the rest of the set clean
  ownCheck =
    M: f:
    (mtEval M [
      { options.a = M.mkOption { default = 1; }; }
      ({ moduleType, ... }: { config._module.check = f moduleType; })
    ]).config.a;

  # The shared closure decision (lib/modules.nix, `removal.closure` over the guard's record): which collection
  # environments one evaluation walks, and how often each walk runs. `closureWalk` holds three shapes: a top-level
  # evaluation whose spine does not resolve (passes, unlocated), a nested tree whose child's spine does not resolve
  # (passes under a located root), and the same nested tree with no staged module.
  closureWalk =
    shape:
    let
      int = m.types.int;
      plain = {
        key = "plain";
        options.a = m.mkOption {
          type = int;
          default = 0;
        };
        config.b = 2;
        options.c = m.mkOption {
          type = int;
          default = 0;
        };
      };
      leaf = {
        key = "leaf";
        options.b = m.mkOption { type = int; };
      };
      imp = {
        key = "imp";
        imports = [ leaf ];
        config.a = 1;
      };
      staged =
        { options, ... }:
        {
          options.d =
            m.mkOption { default = 5; } // (if options.a.type != null then { type = options.a.type; } else { });
        };
      child =
        if shape == "nestedPlain" then
          [
            plain
            imp
          ]
        else
          [
            plain
            imp
            staged
          ];
      host = {
        options.sub = m.mkOption {
          type = m.types.submodule child;
          default = { };
        };
        config.sub.c = 4;
      };
      r = eval (
        if shape == "rootStaged" then
          [
            plain
            imp
            staged
          ]
        else
          [ host ]
      );
      v = if shape == "rootStaged" then r.config else r.config.sub;
    in
    builtins.deepSeq v v;
  # A module whose `disabledModules` PRESENCE shifts at pass >= 1, naming a traced keyed module, so the passes'
  # collections differ from the guard's by a removal; the value stratum's read of it recurses on every arm.
  closureRemovalShift =
    let
      int = m.types.int;
      plain = {
        key = "plain";
        options.a = m.mkOption {
          type = int;
          default = 0;
        };
        config.b = 2;
        options.c = m.mkOption {
          type = int;
          default = 0;
        };
      };
      imp = {
        key = "imp";
        imports = [
          {
            key = "leaf";
            options.b = m.mkOption { type = int; };
          }
        ];
        config.a = 1;
      };
      staged =
        { options, ... }:
        {
          options.d =
            m.mkOption { default = 5; } // (if options.a.type != null then { type = options.a.type; } else { });
        };
      spy =
        { ... }:
        builtins.trace label {
          key = "spy";
          config.c = 3;
        };
      disShift =
        { options, ... }:
        if (builtins.tryEval (options ? a)).value then { disabledModules = [ { key = "spy"; } ]; } else { };
      r = eval [
        plain
        imp
        staged
        spy
        disShift
      ];
    in
    builtins.deepSeq r.config r.config;
  contribution =
    hot: n:
    let
      footprints = builtins.genList (
        i:
        let
          a.path = [
            "x"
            (if hot then "all" else toString i)
          ];
          b.path = [ "x.y" ];
        in
        {
          footprint = [
            a
            b
            a
          ];
          value = throw "forced a module value";
        }
      ) n;
      inherit (import "${libSrc}/contribution-relation.nix" prelude footprints) entryNodes depMap;
    in
    builtins.hashString "sha256" (
      builtins.toJSON {
        nodes = map (e: e.id) entryNodes ++ builtins.attrNames depMap;
        dependencies = depMap;
      }
    );
  # THE BYTE INSTRUMENT'S OWN FIXTURES (den-hoag-trbso §3a.2), library-free so the instrument's properties do
  # not move with the library. `instrumentPlant k`: k forced list elements, each one Value cell and one list
  # slot. `instrumentSymbols k`: k attributes, each interning one fresh name, the letter s then the element's
  # index; no identifier in this file may be that name, or the cell's process has interned it before the fixture
  # runs. Each value is k.
  instrumentPlant = k: builtins.deepSeq (builtins.genList (i: i) k) k;
  instrumentSymbols =
    k:
    builtins.deepSeq (builtins.listToAttrs (
      builtins.genList (i: {
        name = "s" + toString i;
        value = i;
      }) k
    )) k;
  cells = {
    # A list of leaf values still asks whether the other union member
    # carries nested modules. Force every choice and check the answer.
    container-member =
      let
        n = builtins.fromJSON chainK;
        child = m.types.submodule {
          key = "container-member-child";
          options.x = opt;
        };
        item = m.types.either m.types.str (m.types.listOf child);
        values = builtins.genList (i: "p${toString i}") n;
        result =
          (eval [
            { options.items = m.mkOption { type = m.types.listOf item; }; }
            { items = values; }
          ]).config.items;
      in
      if result == values then n else throw "container-member: changed list";
    instrumentPlant-0 = instrumentPlant 0;
    instrumentPlant-1 = instrumentPlant 1;
    instrumentPlant-63 = instrumentPlant 63;
    instrumentPlant-64 = instrumentPlant 64;
    instrumentPlant-65 = instrumentPlant 65;
    instrumentPlant-128 = instrumentPlant 128;
    instrumentSymbols-0 = instrumentSymbols 0;
    instrumentSymbols-1 = instrumentSymbols 1;
    contribution-empty = contribution false 0;
    contribution-mixed-1024 = contribution false 1024;
    contribution-mixed-2048 = contribution false 2048;
    contribution-hot-1024 = contribution true 1024;
    contribution-hot-2048 = contribution true 2048;
    # The engine's own option names are read without evaluating a submodule (0),
    # where the same names read off a freeform submodule's `getSubOptions` evaluate it (the control).
    engine-option-names = builtins.deepSeq spied.engineOptionNames spied.engineOptionNames;
    engine-option-names-control =
      let
        names = t: builtins.attrNames (t.getSubOptions [ ]);
      in
      {
        submodule = names (st.submodule { });
        freeformSubmodule = names (st.submodule { freeformType = st.lazyAttrsOf st.raw; });
      };
    # U2-g: ONE evaluation, however many nested trees the value holds (each reads 1).
    one-eval-flat =
      (spied.evalModuleTree { } [
        {
          options.a = spied.mkOption { type = st.int; };
          config.a = 1;
        }
      ]).config.a;
    one-eval-sub-one = spiedAt sub [ { x = 2; } ];
    # nixpkgs' `extendModules` forces no fixpoint: an extension whose base is not read is ONE evaluation,
    # the extension's (the base is only extended, as nixpkgs' `submoduleWith` docs extend theirs). The
    # zero-evaluation base is `engine-option-names`' case, a value read without evaluating; the control
    # reads the base too, and counts both.
    one-eval-extend-only =
      (
        (spied.evalModuleTree { } [
          {
            options.a = spied.mkOption {
              type = st.int;
              default = 1;
            };
          }
        ]).extendModules
          { modules = [ { config.a = 7; } ]; }
      ).config.a;
    one-eval-extend-control =
      let
        base = spied.evalModuleTree { } [
          {
            options.a = spied.mkOption {
              type = st.int;
              default = 1;
            };
          }
        ];
      in
      base.config.a + (base.extendModules { modules = [ { config.a = 7; } ]; }).config.a;
    one-eval-attrs-two = spiedAt (st.attrsOf sub) [
      {
        a.x = 1;
        b.x = 2;
      }
    ];
    one-eval-list-two = spiedAt (st.listOf sub) [
      [
        { x = 1; }
        { x = 2; }
      ]
    ];
    one-eval-sub-empty = spiedAt (st.submodule {
      options.x = spied.mkOption {
        type = st.int;
        default = 0;
      };
    }) [ ];
    one-eval-deep =
      spiedAt (st.attrsOf (st.submodule { options.i = spied.mkOption { type = st.attrsOf sub; }; }))
        [
          { a.i.b.x = 5; }
        ];
    # U2-i: a stock nixpkgs `attrsOf` over a gen tree is re-homed where it is bound, so its elements
    # are children of the one evaluation too.
    one-eval-np-attrs = spiedAt ((import "${nixpkgsSrc}/lib").types.attrsOf sub) [
      {
        a.x = 1;
        b.x = 2;
      }
    ];
    # ONE `verify` copy of a nesting container, declared twice, threads as one
    # evaluation. Merging the two declarations compares them without their phrase, which for a nesting
    # type reads its own module set's declarations, so a declaration-only side evaluation costs nothing.
    one-eval-verify-shared =
      let
        T = spied.mkOptionType (st.nullOr sub // { verify = _: null; });
      in
      (spied.evalModuleTree { } [
        { options.o = spied.mkOption { type = T; }; }
        { options.o = spied.mkOption { type = T; }; }
        { config.o.x = 1; }
        { config.o = { }; }
      ]).config.o.x;
    # The spy's live control: two root evaluations read 2.
    one-eval-control-two-roots = (spiedAt sub [ { x = 1; } ]).x + (spiedAt sub [ { x = 2; } ]).x;
    # An evaluation's own type's empty value is that evaluation's on-demand
    # `type` child, so reading it is still ONE evaluation; the bridge's root would be a second.
    one-eval-own-type =
      (spied.evalModuleTree { } [
        {
          options.a = spied.mkOption {
            type = st.int;
            default = 1;
          };
        }
      ]).type.whenEmpty.value.a;
    # A module that deep-forces its own `moduleType` regresses
    # without end, since that type's empty value holds the module again, one level deeper, as
    # nixpkgs' each `base` does. It dies on the call-depth channel on both engines, and is never
    # cut short with a value (ADR-0033: divergence is inherited, never added).
    mt-regress-formal = mtRegress m (a: a.moduleType);
    mt-regress-formal-nixpkgs = mtRegress (import "${nixpkgsSrc}/lib") (a: a.moduleType);
    mt-regress-args = mtRegress m (a: a.config._module.args.moduleType);
    mt-regress-args-nixpkgs = mtRegress (import "${nixpkgsSrc}/lib") (
      a: a.config._module.args.moduleType
    );
    # an option whose default is one more than itself in its own moduleType's empty value: no depth
    # at which the regress is cut, so no value
    mt-regress-depth = mtDepth m;
    mt-regress-depth-nixpkgs = mtDepth (import "${nixpkgsSrc}/lib");
    # An evaluation's own type reads its freeform type through its base's refusal, as nixpkgs' `base._module`
    # does, so a `_module.check` computed from `moduleType.nestedTypes` or `moduleType.description` forces the
    # next level's check, and so on without end. It dies on the call-depth channel on both engines, where gen
    # served `1` while it read the freeform type past the check (ADR-0033: divergence is inherited, never added).
    own-check-reads-nested = ownCheck m (t: !(t.nestedTypes ? freeformType));
    own-check-reads-nested-nixpkgs = ownCheck (import "${nixpkgsSrc}/lib") (
      t: !(t.nestedTypes ? freeformType)
    );
    own-check-reads-desc = ownCheck m (t: t.description == "submodule");
    own-check-reads-desc-nixpkgs = ownCheck (import "${nixpkgsSrc}/lib") (
      t: t.description == "submodule"
    );
    # U2-l (gate O1): a candidate's `result` refuses before its member's modules are applied, so the
    # traced module is applied 0 times. The evaluation holds no SELECTED child of that member.
    candidate-modules =
      (builtins.tryEval (childResult (lazyUnionAt [ { foo = "s"; } ]) "[\"foo\"]")).success;
    # Its live control, a separate evaluation: the same member in a selected child applies it.
    candidate-modules-control = (childResult (lazyUnionAt [ { bar.x = 1; } ]) "[\"bar\"]").x;
    # One over-approximately keyed position collecting n definitions, each with its
    # own key. The runner reads its function calls at n = 100, 400, 1600.
    key-walk-wide-100 = keyWalkWide 100;
    key-walk-wide-400 = keyWalkWide 400;
    key-walk-wide-1600 = keyWalkWide 1600;
    # An unkeyed prefix before a level's one keyed entry, read by the runner as list bytes.
    prefix-keyed-500 = prefixKeyed 500;
    prefix-keyed-2000 = prefixKeyed 2000;
    prefix-keyed-8000 = prefixKeyed 8000;
    identity-walk-100 = identityWalk 100;
    identity-walk-400 = identityWalk 400;
    identity-walk-1600 = identityWalk 1600;
    # The list limb of the same walk, read by the runner as set bytes per instance.
    identity-walk-list-100 = identityWalkList 100;
    identity-walk-list-200 = identityWalkList 200;
    identity-walk-list-400 = identityWalkList 400;
    identity-walk-list-800 = identityWalkList 800;
    # A warm chain's cost, read by the runner as thunks per step.
    identity-chain-cost-1 = identityChain 1;
    identity-chain-cost-4 = identityChain 4;
    # A met record's cost, read by the runner as thunks per option.
    met-cost-val-100 = metCost "val" 100;
    met-cost-val-200 = metCost "val" 200;
    met-cost-box-100 = metCost "box" 100;
    met-cost-box-200 = metCost "box" 200;
    met-cost-s2-100 = metCost "s2" 100;
    met-cost-s2-200 = metCost "s2" 200;
    met-cost-s3-100 = metCost "s3" 100;
    met-cost-s3-200 = metCost "s3" 200;
    # A witnessed fold's cost, read by the runner as thunks per option.
    witnessed-fold-cost-decl-attrs-100 = witnessedFoldCost "decl-attrs" 100;
    witnessed-fold-cost-decl-attrs-200 = witnessedFoldCost "decl-attrs" 200;
    witnessed-fold-cost-decl-deferredModule-100 = witnessedFoldCost "decl-deferredModule" 100;
    witnessed-fold-cost-decl-deferredModule-200 = witnessedFoldCost "decl-deferredModule" 200;
    witnessed-fold-cost-decl-optionType-100 = witnessedFoldCost "decl-optionType" 100;
    witnessed-fold-cost-decl-optionType-200 = witnessedFoldCost "decl-optionType" 200;
    witnessed-fold-cost-attrsOf-attrs-100 = witnessedFoldCost "attrsOf-attrs" 100;
    witnessed-fold-cost-attrsOf-attrs-200 = witnessedFoldCost "attrsOf-attrs" 200;
    collection-join-cost-plain = collectionJoinCost false 10;
    collection-join-cost-form = collectionJoinCost true 10;
    collection-join-cost-shallow-plain = collectionJoinCost false 5;
    collection-join-cost-shallow-form = collectionJoinCost true 5;
    witnessed-fold-cost-partialAttrsOf-attrs-100 = witnessedFoldCost "partialAttrsOf-attrs" 100;
    witnessed-fold-cost-partialAttrsOf-attrs-200 = witnessedFoldCost "partialAttrsOf-attrs" 200;
    witnessed-fold-cost-door-shared-100 = witnessedFoldCost "door-shared" 100;
    witnessed-fold-cost-door-shared-200 = witnessedFoldCost "door-shared" 200;
    # The staged declaration passes' cost, read by the runner as the thunks the rename
    # adds over the direct definition.
    staged-cost-plain = stagedCost false;
    staged-cost-rename = stagedCost true;
    # the shared closure decision: walks per collection environment, and a removal shifting between passes
    closure-walk-rootStaged = closureWalk "rootStaged";
    closure-walk-nestedStaged = closureWalk "nestedStaged";
    closure-walk-nestedPlain = closureWalk "nestedPlain";
    closure-removal-shift = closureRemovalShift;
    # The spine's cost on a chain of `listOf` over a submodule, read by the runner as thunks between
    # depth 1 and 30.
    spine-cost-1 = spineCost 1;
    spine-cost-30 = spineCost 30;
    # A stock import at every level of a chain, read by the runner as thunks per level between n = 8 and 16.
    import-chain-cost-deep-8 = importChainCost "deep" 8;
    import-chain-cost-deep-16 = importChainCost "deep" 16;
    import-chain-cost-union-8 = importChainCost "union" 8;
    import-chain-cost-union-16 = importChainCost "union" 16;
    import-chain-cost-hit-8 = importChainCost "hit" 8;
    import-chain-cost-hit-16 = importChainCost "hit" 16;

    # The FACTS sharing down a foreign chain, read by the runner as the thunks one option adds at depth 8.
    foreign-share-cost-U1-1 = foreignShareCost "U1" 1;
    foreign-share-cost-U1-2 = foreignShareCost "U1" 2;
    foreign-share-cost-U1-4 = foreignShareCost "U1" 4;
    foreign-share-cost-U1-3 = foreignShareCost "U1" 3;
    foreign-share-cost-U2-1 = foreignShareCost "U2" 1;
    foreign-share-cost-U2-2 = foreignShareCost "U2" 2;
    foreign-share-cost-U2-4 = foreignShareCost "U2" 4;
    foreign-share-cost-U2-3 = foreignShareCost "U2" 3;
    # A module graph read over n anonymous modules, every node's `disabled` forced,
    # read by the runner as thunks per module: with no removal the key set is bound once per read, so
    # a node costs what it did before removal existed; with one, the marking is one walk.
    graph-cost-100 = graphCost false 100;
    graph-cost-400 = graphCost false 400;
    graph-cost-removal-100 = graphCost true 100;
    graph-cost-removal-400 = graphCost true 400;
    # A discharged read of a declared option's key, read by the runner as thunks per key.
    empty-read-cost-100 = emptyReadCost 100;
    empty-read-cost-400 = emptyReadCost 400;
    # A leaf's served declaring sites, read by the runner as calls and thunks per option at depth 2 and 12.
    decl-sites-cost-d2-100 = declSitesCost 2 100;
    decl-sites-cost-d2-400 = declSitesCost 2 400;
    decl-sites-cost-d12-100 = declSitesCost 12 100;
    decl-sites-cost-d12-400 = declSitesCost 12 400;
    # A served option group whose sites are never read, read by the runner as thunks per group.
    served-group-cost-100 = servedGroupCost 100;
    served-group-cost-400 = servedGroupCost 400;
    # A refined element read through the shared-loc arm, read by the runner as thunks per key pair at depth 1, 2
    # and 4.
    childfold-cost-d1-100 = childFoldCost 1 100;
    childfold-cost-d1-300 = childFoldCost 1 300;
    childfold-cost-d2-100 = childFoldCost 2 100;
    childfold-cost-d2-300 = childFoldCost 2 300;
    childfold-cost-d4-100 = childFoldCost 4 100;
    childfold-cost-d4-300 = childFoldCost 4 300;
    # The closed-set declaration fold's cost, read by the runner as bytes per option: one declaring tree, and two.
    decl-share-cost-single-100 = declShareCost "single" 100;
    decl-share-cost-single-400 = declShareCost "single" 400;
    decl-share-cost-multi-100 = declShareCost "multi" 100;
    decl-share-cost-multi-400 = declShareCost "multi" 400;
    # A re-evaluated published module set's cost, read by the runner as thunks per child on
    # gen's engine against nixpkgs'.
  }
  // builtins.listToAttrs (
    builtins.concatMap
      (
        site:
        builtins.concatMap
          (
            eng:
            map
              (n: {
                name = "reuse-cost-${site}-${eng}-${toString n}";
                value = reuseCost (eng == "gen") site n;
              })
              [
                100
                400
              ]
          )
          [
            "gen"
            "nixpkgs"
          ]
      )
      [
        "again"
        "extN"
        "emptyV"
      ]
  )
  // {
    # THE OUTER FIXPOINT. A PLAIN attrset — no formals, no `imports`, no
    # `__functor` — whose option KEY SET under `a` reads the evaluation's own `options` through
    # the lexical binding `r`. That is ADR-0033's in-flight clause read literally, reached through
    # a channel the guard's by-name refusal cannot see: the module is never applied, so no
    # poisoned argument is ever demanded. What the guard still guarantees is that NO VALUE is
    # produced — forcing the declaration spine closes the cycle and the evaluator dies. An
    # admission that skips the guard for a module with no formals answers `{ a.b = "d"; y = "on"; }`
    # here instead: "takes no arguments" is not "closed term", since a thunk's free variables are
    # invisible to any predicate over the module's shape.
    outer-options-read =
      let
        r = eval [
          {
            options.y = on;
            options.a = if r.options ? y then { b = opt; } else { };
          }
        ];
      in
      r.config;

    # The SAME clause in the in-module form: the guard is live in this library and refuses it BY
    # NAME. The positive twin of the death above, on the same runner and the same wiring.
    in-module-options-read =
      (eval [
        (
          { options, ... }:
          {
            options.y = on;
            options.a = if options ? y then { b = opt; } else { };
          }
        )
      ]).config;

    # The same outer fixpoint read at a stratum-2 position ADR-0033 admits — an option DEFAULT —
    # ANSWERS: the wiring evaluates, and the death above is the cycle, not the fixture.
    outer-default-read =
      let
        r = eval [
          {
            options.y = on;
            options.x = m.mkOption {
              type = m.types.str;
              default = r.config.y;
            };
          }
        ];
      in
      r.config.x;

    # nixpkgs' RENAMED-OPTION FAMILY under the guard's staged passes. A rename cycle
    # forced uncontained refuses on the guard's named channel: containment alone cannot tell a by-name
    # refusal from a cycle the passes certified. Its two neighbours are the stated prices, uncatchable
    # on purpose: a declaration reading a field its target does not carry dies as nixpkgs dies once
    # the view is real, and a module that catches a stamped-view refusal takes a leaf's shape at the
    # pass and a group's on the value side, where it reaches Nix's recursion abort (ADR-0008 §3).
    rename-cycle-read =
      let
        np = import "${nixpkgsSrc}/lib";
      in
      (eval [
        { options.a = np.mkOption { type = np.types.int; }; }
        (np.mkAliasOptionModule [ "b" ] [ "c" ])
        (np.mkAliasOptionModule [ "c" ] [ "b" ])
        { a = 1; }
      ]).config.a;
    leaf-reads-absent-field =
      let
        np = import "${nixpkgsSrc}/lib";
      in
      (eval [
        { options.a = np.mkOption { type = np.types.int; }; }
        (
          { options, ... }:
          {
            options.b =
              np.mkOption {
                type = np.types.int;
                default = 1;
              }
              // np.optionalAttrs (options.a.example == 0) { };
          }
        )
        { a = 1; }
      ]).config.b;
    # A declaration in a module not declared gen grammar is forced as nixpkgs' fold
    # forces it, so where nixpkgs' declaration aborts or diverges, so does gen-merge's (the outcome is
    # inherited, not added). A gen-typed declaration reading config whose read aborts:
    undeclared-gen-abort =
      let
        np = import "${nixpkgsSrc}/lib";
      in
      (eval [
        {
          options.v = np.mkOption {
            type = np.types.int;
            default = 0;
          };
        }
        (
          { config, ... }:
          {
            options.x =
              m.mkOption {
                type = m.types.int;
                default = 1;
              }
              // (if config.v >= 0 then abort "declaration aborted" else { });
          }
        )
        {
          options.y = np.mkOption {
            type = np.types.int;
            default = 3;
          };
        }
      ]).config.y;
    # a gen-typed declaration whose presence reads an ordinary option whose value is nixpkgs' own cycle
    undeclared-gen-diverges =
      let
        np = import "${nixpkgsSrc}/lib";
      in
      (eval [
        (
          { config, ... }:
          {
            options.c = np.mkOption {
              type = np.types.int;
              default = config.c + 1;
            };
          }
        )
        (
          { config, ... }:
          {
            options.g =
              m.mkOption {
                type = m.types.int;
                default = 1;
              }
              // np.optionalAttrs (config.c >= 0) { };
          }
        )
        {
          options.y = np.mkOption {
            type = np.types.int;
            default = 3;
          };
        }
      ]).config.y;
    # an unread pending declaration at the root, which nixpkgs' unmatched check forces, aborts
    unread-root-declaration-aborts =
      let
        np = import "${nixpkgsSrc}/lib";
      in
      (eval [
        {
          options.v = np.mkOption {
            type = np.types.int;
            default = 0;
          };
        }
        (
          { config, ... }:
          {
            options.x =
              np.mkOption { type = np.types.int; }
              // (if config.v >= 0 then abort "unread declaration aborted" else { });
          }
        )
        (
          { config, ... }:
          {
            options.z =
              np.mkOption { type = np.types.int; } // np.optionalAttrs (config.v >= 0) { default = 5; };
          }
        )
      ]).config.z;
    # A chain of k value reads, each option's default reading the previous one under
    # d held frames, at the root or in a group with no definitions. k is the runner's: gen-merge's own ceiling
    # on the evaluator family it invokes (`chainK`), a ratchet on gen's frames per hop.
    value-chain-root = valueChain false 100 (builtins.fromJSON chainK);
    value-chain-group = valueChain true 100 (builtins.fromJSON chainK);
    value-chain-group-unheld = valueChain true 0 (builtins.fromJSON chainK);
    # FINITE PARITY EVIDENCE: `nullOr^k int` holding 5, served, on gen and on nixpkgs at the
    # runner's one common k (`chainK`), a length nixpkgs serves on every family. The ceilings themselves are
    # evidence, never a cell.
    nullor-chain-gen =
      let
        nest = n: if n == 0 then m.types.int else m.types.nullOr (nest (n - 1));
      in
      (eval [
        { options.s = m.mkOption { type = nest (builtins.fromJSON chainK); }; }
        { s = 5; }
      ]).config.s;
    # THE LEAF'S FIRST FORCE: `nullOr^chainK int`, `int` first demanded at the chain's bottom, holding 5 (served) and
    # holding "s" (refused catchably: `false`); the runner's `nullor-first-force` block bounds each one's max-call-depth.
    nullor-first-force-serve-gen =
      let
        nest = n: if n == 0 then m.types.int else m.types.nullOr (nest (n - 1));
      in
      (eval [
        { options.s = m.mkOption { type = nest (builtins.fromJSON chainK); }; }
        { s = 5; }
      ]).config.s;
    nullor-first-force-refuse-gen = nullorRefuseGen [ "s" ];
    nullor-chain-nixpkgs =
      let
        np = import "${nixpkgsSrc}/lib";
        nest = n: if n == 0 then np.types.int else np.types.nullOr (nest (n - 1));
      in
      (np.evalModules {
        modules = [
          { options.s = np.mkOption { type = nest (builtins.fromJSON chainK); }; }
          { config.s = 5; }
        ];
      }).config.s;
    # The same chain through the CALLED fold (the published `mergeDefs`), the arm `evalModuleTree` takes only
    # for a short chain, beside nixpkgs' `mergeDefinitions`.
    nullor-chain-called-gen =
      let
        nest = n: if n == 0 then m.types.int else m.types.nullOr (nest (n - 1));
      in
      m.mergeDefs [ "s" ] (nest (builtins.fromJSON chainK)) [
        {
          file = "f";
          value = 5;
        }
      ];
    nullor-chain-called-nixpkgs =
      let
        np = import "${nixpkgsSrc}/lib";
        nest = n: if n == 0 then np.types.int else np.types.nullOr (nest (n - 1));
      in
      (np.modules.mergeDefinitions [ "s" ] (nest (builtins.fromJSON chainK)) [
        {
          file = "f";
          value = 5;
        }
      ]).mergedValue;
    # FINITE PARITY EVIDENCE: `nullOr^k int` holding the string "s", and holding the conflicting definitions 5, 5, 6,
    # is REFUSED CATCHABLY (`tryEval` reads false) on gen and on nixpkgs at the same k. The refusal forces the leaf's
    # `loc` at full depth, so a select chained per link aborts there on Determinate (max-call-depth) where nixpkgs
    # still refuses.
    nullor-chain-refuse-gen = nullorRefuseGen [ "s" ];
    nullor-chain-refuse-nixpkgs = nullorRefuseNixpkgs [ "s" ];
    nullor-chain-conflict-gen = nullorRefuseGen [
      5
      5
      6
    ];
    nullor-chain-conflict-nixpkgs = nullorRefuseNixpkgs [
      5
      5
      6
    ];
    # REFUSAL-TAIL EVIDENCE: `nullOr^k int` with its leaf pre-forced (`nullorTailGen`) holding "s" is refused
    # catchably, and holding 5 serves 5, at the runner's k under a max-call-depth set per family: the depth admits
    # the refusal with its option path rendered in `showOption`'s own frame, and refuses it rendered through calls
    # below that frame (on Lix, where the refusal sat at its floor before, the depth is a no-rise pin).
    nullor-tail-serve-gen = nullorTailGen [ 5 ];
    nullor-tail-refuse-gen = serves (nullorTailGen [ "s" ]);
    # ONE CHOICE PER POSITION: a union hands the choice made below it up, so each layer adds the same work however deep
    # the chain is. The runner holds the increments equal.
    # THE FREEFORM SITE'S QUESTION, `chainK` instances of a gen submodule whose freeform type is a stock map of a
    # `oneOf` that owes nothing, at three widths. The runner holds the cost of an instance linear in the members.
    freeform-question-4 = freeformQuestion 4;
    freeform-question-8 = freeformQuestion 8;
    freeform-question-12 = freeformQuestion 12;
    union-choice-left = unionChoice "left" [ 5 ];
    union-choice-right = unionChoice "right" [ 5 ];
    union-choice-oneof = unionChoice "oneof" [ 5 ];
    union-choice-left-several = unionChoice "left" [
      5
      5
    ];
    union-choice-right-several = unionChoice "right" [
      5
      5
    ];
    # PER-HOP FRAME EVIDENCE: `L(k)` (`eitherChainGen`) holding 5 serves 5, and holding "s" or the conflict 5, 5, 6 is
    # refused catchably, on gen and on nixpkgs, at the runner's k under a max-call-depth the runner sets per family
    # and side: the gen depth admits gen's own landed chain and refuses one more frame per hop; the nixpkgs depth admits
    # nixpkgs' own chain.
    either-chain-serve-gen = eitherChainGen [ 5 ];
    either-chain-serve-nixpkgs = eitherChainNixpkgs [ 5 ];
    either-chain-refuse-gen = serves (eitherChainGen [ "s" ]);
    either-chain-refuse-nixpkgs = serves (eitherChainNixpkgs [ "s" ]);
    either-chain-conflict-gen = serves (eitherChainGen [
      5
      5
      6
    ]);
    either-chain-conflict-nixpkgs = serves (eitherChainNixpkgs [
      5
      5
      6
    ]);
    catch-group =
      let
        np = import "${nixpkgsSrc}/lib";
      in
      (eval [
        { options.a = np.mkOption { type = np.types.int; }; }
        (
          { options, ... }:
          {
            options.b =
              if (builtins.tryEval options.a.isDefined).success then
                {
                  x = np.mkOption {
                    type = np.types.int;
                    default = 3;
                  };
                }
              else
                np.mkOption {
                  type = np.types.int;
                  default = 4;
                }
                // np.optionalAttrs (options.a.type != null) { };
          }
        )
        { a = 1; }
      ]).config.b;

    # THE CYCLE CLOSED THROUGH A FOREIGN RECORD'S `description`:
    # the docs phrase's one argued exception. A gen container composes a foreign member's STATED
    # phrase, and when the foreign phrase is itself built from the gen type's `description` (a gen
    # cycle through a nixpkgs composer), or diverges in nixpkgs' own thunk (nixpkgs' self-referential
    # `valueType` under a gen container), the read dies in the infinite-recursion channel, as nixpkgs'
    # twin does on every arm. No construction decides it without changing an answer gen gives
    # correctly today; the README's "Known byte-mode boundaries" states the argument.
    phrase-cycle-gen-through-foreign =
      let
        np = (import "${nixpkgsSrc}/lib").types;
        vm = m.types.nullOr (np.listOf vm);
      in
      vm.description;
    phrase-cycle-foreign-under-gen =
      let
        np = (import "${nixpkgsSrc}/lib").types;
        nv = np.nullOr (
          np.oneOf [
            np.str
            (np.attrsOf nv)
            (np.listOf nv)
          ]
        );
      in
      (m.types.listOf nv).description;
    # The same exception closed through a CALLER's stated phrase: a derivation whose `fields' states
    # its base's `description' reads the phrase its own member renders, as a foreign composer does.
    phrase-cycle-stated-from-base =
      let
        d = m.types.deriveType { fields = b: { inherit (b) description; }; } "d" (
          m.types.either m.types.int (m.types.listOf d)
        );
      in
      d.description;
    # Its live control: the derivation stating nothing renders its base's phrase within the budget.
    phrase-cycle-stated-from-base-control =
      let
        d = m.types.deriveType { } "d" (m.types.either m.types.int (m.types.listOf d));
      in
      builtins.substring 0 40 d.description;
    # Their live control, same wiring: the same shapes over a foreign member that holds no cycle answer.
    phrase-cycle-control =
      let
        np = (import "${nixpkgsSrc}/lib").types;
      in
      (m.types.nullOr (np.listOf m.types.int)).description
      + " | "
      + (m.types.listOf (np.nullOr np.str)).description;

    # A FOREIGN KNOT CLOSED THROUGH A GEN DOOR: `r = door (F … r …)`, `F` a stock
    # foreign container and `door` `mkOptionType` or `deriveType`. The import decides at construction
    # whether the record is re-homed, a decision its key set states, by walking the elements, and the
    # walk reaches the value being constructed: the infinite-recursion channel, where nixpkgs' twin
    # constructs. No construction decides it without changing an answer gen gives today; the README's
    # "Known byte-mode boundaries" states the argument.
    foreign-knot-mkoptiontype =
      let
        np = (import "${nixpkgsSrc}/lib").types;
        r = m.mkOptionType (np.either np.int (np.listOf r));
      in
      r.check [
        1
        [ 2 ]
      ];
    foreign-knot-derivetype =
      let
        np = (import "${nixpkgsSrc}/lib").types;
        d = m.deriveType { } "d" (np.either np.int (np.listOf d));
      in
      d.check [
        1
        [ 2 ]
      ];
    # Their live control and the stated way out, same wiring: the knot closed on the foreign side and
    # carried through the door once constructs and serves nixpkgs' value.
    foreign-knot-crossed-once =
      let
        np = (import "${nixpkgsSrc}/lib").types;
        t = m.mkOptionType (
          let
            r = np.either np.int (np.listOf r);
          in
          r
        );
      in
      (eval [
        { options.s = m.mkOption { type = t; }; }
        {
          config.s = [
            1
            [ 2 ]
          ];
        }
      ]).config.s;

    # A SUBMODULE'S `name` RESOLVED AGAINST A KEY SET THAT READS IT: the position's
    # `name` is a definition beside the modules' own, so whether a module states `name` is decided
    # by the key set of their `_module.args`. A module whose key set depends on `name` closes that
    # cycle and dies in the infinite-recursion channel, as nixpkgs' `submoduleWith` does on the same
    # construction. When `name` was a `specialArgs` key outranking every definition, this was served.
    name-keyset-reads-name = nameAt (
      { name, ... }:
      {
        _module.args = if name == "x" then { q = "1"; } else { };
      }
    );
    # Its live control, same wiring: a `_module.args` VALUE read through `name` over a key set that
    # does not read it answers.
    name-keyset-control = nameAt (
      { name, ... }:
      {
        _module.args.q = name;
      }
    );

    # A TYPE THAT IS ITS OWN DERIVATION: `d = deriveType d { … }` states no
    # constructor between `d` and itself, so it denotes no type, and `deriveType` reading its base
    # at construction reads `d` while `d` is being built. Nix black-holes the thunk before any gen
    # code observes a value: the infinite-recursion channel, as nixpkgs' `d = d // { … }` does. The
    # README's "Known byte-mode boundaries" states the argument.
    cyclic-derive-self =
      let
        d = m.types.deriveType { } "d" d;
      in
      builtins.seq d true;
    # AN UNGUARDED (NON-CONTRACTIVE) CYCLE: `r = either int r` passes no
    # constructor that consumes the value, so `check` of a value outside `int` asks `r` the same
    # question again, without end: the call-depth channel, as nixpkgs' twin does.
    cyclic-unguarded =
      let
        r = m.types.either m.types.int r;
      in
      r.check "s";
    # Their live control, same wiring: a cycle closed through a container, inside a derivation, checks
    # a value in its domain and refuses one outside it.
    cyclic-guarded-control =
      let
        d = m.types.deriveType { } "d" (m.types.either m.types.int (m.types.listOf d));
      in
      [
        (d.check [
          1
          [ 2 ]
        ])
        (d.check "s")
      ];
    # ONE OPTION REDECLARED THROUGH THE `mkOptionType` DOOR: its cost at n = 16, 32, 64, and how often its checks run
    door-redeclared-plain-16 = doorRedeclared "plain" 16;
    door-redeclared-plain-32 = doorRedeclared "plain" 32;
    door-redeclared-plain-64 = doorRedeclared "plain" 64;
    door-redeclared-enum-16 = doorRedeclared "enum" 16;
    door-redeclared-enum-32 = doorRedeclared "enum" 32;
    door-redeclared-enum-64 = doorRedeclared "enum" 64;
    door-redeclared-gen-16 = doorRedeclared "gen" 16;
    door-redeclared-gen-32 = doorRedeclared "gen" 32;
    door-redeclared-gen-64 = doorRedeclared "gen" 64;
    door-owed-count-4 = doorOwedCount (builtins.genList (i: i + 1) 4);
    door-owed-count-8 = doorOwedCount (builtins.genList (i: i + 1) 8);
    door-owed-count-16 = doorOwedCount (builtins.genList (i: i + 1) 16);
    door-owed-share-1122 = doorOwedCount [
      1
      1
      2
      2
    ];
    door-owed-share-121212 = doorOwedCount [
      1
      2
      1
      2
      1
      2
    ];
    door-owed-share-1231234 = doorOwedCount [
      1
      2
      3
      1
      2
      3
      4
    ];
    door-owed-share-21111 = doorOwedCount [
      2
      1
      1
      1
      1
    ];
    # THE RE-HOMED EITHER'S COHERENCE GATE BUILDS NOTHING FOR A MODULE-SET MEMBER (ADR-0032)
    either-gate-modset-100 = eitherGateModset 100;
    either-gate-modset-200 = eitherGateModset 200;
  };
in
cells.${arm}
