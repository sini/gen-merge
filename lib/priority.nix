# Priority / property algebra — the byte-mode subset.
#
# Design spec §1 (priority handling) + §7 (the grepped subset). den + the gen corpus use only
# `mkDefault` / `mkForce` / `mkMerge` / `mkIf` (+ the implicit `mkOptionDefault` from a plain
# `default =`). We therefore implement ONE override rule — lowest priority-number wins, ties merge —
# over the four anchor constructors (all instances of the general `mkOverride N`) plus the two def
# combinators `mkMerge` / `mkIf`. The exotic named overrides are deliberately absent: zero uses
# across the surface (spec §7).
#
# ★ THE ORDER PASS IS NO LONGER ABSENT, and this header used to say the opposite. It said
# `mkOrder`/`mkBefore`/`mkAfter` were deliberately left out and that adding them later was
# demand-driven (phased-path §7 D3). THE DEMAND ARRIVED: a consumer told that its list-valued
# definitions accumulate across files asks next in what order, and nixpkgs' answer is `mkOrder`.
#
# ★★ AND THE MISSING PASS WAS A MISSING UNWRAP, so this closes a leak rather than only adding a
# feature. An order marker is an attrset carrying `_type`, so `isProperty` accepts it,
# `dischargeProperties` matches none of its three branches, and the `else` arm hands the WHOLE
# MARKER ATTRSET on as the value — nixpkgs' own `dischargeProperties` has no `"order"` branch
# either, because `sortProperties` is what unwraps it. With no such pass, a single `mkBefore "x"`
# reached a permissively-typed option as the literal
# `{ _type = "order"; priority = 500; content = "x"; }` (measured at this repo before the pass
# landed), and three order-marked list defs aborted uncatchably on `expected a list but found a set`.
#
# ★ THE `definition` RECORD WAS THE SAME LEAK. nixpkgs' `mkDefinition { file; value; }` is
# `{ _type = "definition"; file; value; }`, and nixpkgs reads it right after its own discharge
# (`mergeDefinitions`' `defsNormalized`): the record IS a definition, in its own file. Here the
# `else` arm handed it on as the value, and every fold re-paired the enclosing module's file. So
# discharge maps a definition to definitions (`dischargeIn`), with the record a terminal arm, and
# the file-pairing folds call it instead of pairing a file themselves.
#
# Priority numbers match nixpkgs exactly so a def carrying a nixpkgs-authored `mkForce`/`mkDefault`
# resolves identically:
#   bare def (unspecified) .......... 100   (defaultOverridePriority)
#   mkForce ......................... 50
#   mkOverride N .................... N
#   mkDefault ....................... 1000
#   mkOptionDefault (a `default =`) . 1500
{ prelude }:
let
  inherit (prelude)
    isAttrs
    concatMap
    foldl'
    filter
    map
    mapAttrs
    ;

  defaultPriority = 100;
  # The ORDER axis's default, and it is a DIFFERENT number line from `defaultPriority` above.
  # nixpkgs: mkBefore 500 < defaultOrderPriority 1000 < mkAfter 1500.
  defaultOrderPriority = 1000;

  # ── constructors ──────────────────────────────────────────────────────────
  mkOverride = priority: content: {
    _type = "override";
    inherit priority content;
  };
  mkOptionDefault = mkOverride 1500;
  mkDefault = mkOverride 1000;
  mkForce = mkOverride 50;

  mkMerge = contents: {
    _type = "merge";
    inherit contents;
  };
  liftPad = mkMerge [ ];

  mkIf = condition: content: {
    _type = "if";
    inherit condition content;
  };

  # The order constructors. gen-merge's property correspondence is TOTAL — it exports a constructor
  # for every `_type` it interprets — so interpreting `"order"` carries these with it rather than
  # leaving a property the engine can read and no consumer can write.
  mkOrder = priority: content: {
    _type = "order";
    inherit priority content;
  };
  mkBefore = mkOrder 500;
  mkAfter = mkOrder 1500;

  # nixpkgs' definition record, carried by the same TOTAL correspondence. nixpkgs destructures
  # `{ file, value, ... }`, which aborts uncatchably on any other shape; this refuses it by name.
  mkDefinition =
    args:
    if isAttrs args && args ? file && args ? value then
      args // { _type = "definition"; }
    else
      throw "gen-merge.mkDefinition: the argument is not `{ file; value; }', a definition's file and value";

  # `v ? _type` is total: on a value that is not an attribute set it answers false, on every evaluator, so the
  # presence test is the whole predicate and no `isAttrs` guard stands in front of it.
  isProperty = v: v ? _type;
  isOrderMarker = v: isAttrs v && (v._type or null) == "order" && v ? priority && v ? content;

  # A lift has no priority field. Both discharge paths keep it unranked until
  # provenance exposes the absent rank as null.
  # ── dischargeIn : a definition's file and (possibly-wrapped) value → [{ file; priority; value }] ──
  # Discharge maps a definition to definitions. Flattens mkMerge, resolves mkIf (false ⇒ contributes
  # nothing), and stamps mkOverride's priority onto every discharged sub-def. A property-free value
  # is a bare def at priority 100, in the enclosing `file`. A `definition` record is a definition in
  # its OWN file (`definitionOf`), so no fold pairs a file after a discharge.
  dischargeIn =
    file: v:
    # A property-free value, or a property this algebra does not interpret, is one bare def.
    if
      !(v ? _type)
      ||
        v._type != "merge"
        && v._type != "if"
        && v._type != "override"
        && !(v._type == "definition" && v ? file && v ? value)
    then
      [
        {
          inherit file;
          priority = defaultPriority;
          value = v;
        }
      ]
    else if v._type == "merge" then
      # `isLifted`, read inline: a call here would cost every merge record a call
      if v ? __lift && v ? __authored then
        let
          b = prelude.head v.contents;
          e = builtins.elemAt v.contents 1;
          plain = builtins.isList b;
        in
        (
          if !v.__authored then
            [ ]
          else if plain then
            [
              {
                inherit file;
                priority = defaultPriority;
                value = b;
              }
            ]
          else
            dischargeIn file b
        )
        ++ [
          {
            inherit file;

            __lift = true;
            value = (if plain then builtins.genList (_: liftPad) (builtins.length b) else [ ]) ++ e;
          }
        ]
      else
        concatMap (dischargeIn file) v.contents
    else if v._type == "if" then
      (
        if v.condition == true then
          dischargeIn file v.content
        else if v.condition == false then
          [ ]
        # nixpkgs `dischargeProperties`' refusal, verbatim, under the frame its `mergeDefinitions` puts around
        # each definition: a bare `if` on a non-Boolean is a type error, which `tryEval` cannot catch.
        else if file == null then
          throw "‘mkIf’ called with a non-Boolean condition"
        else
          builtins.addErrorContext "while evaluating definitions from `${toString file}':" (
            throw "‘mkIf’ called with a non-Boolean condition"
          )
      )
    else if v._type == "override" then
      # Stamp the override priority but keep `content` LAZY — do NOT recurse into it. nixpkgs
      # `dischargeProperties` never descends into an mkOverride's content (its override case is the
      # bare `[ def ]` fall-through); the priority is read off the wrapper and the value is forced
      # only if this def wins `filterOverrides`. Recursing here forced every override-wrapped def —
      # including a LOSING option default whose body throws (den's host `intoAttr` default
      # `{…}.${config.class}` for `class == "droid"`), which must be dropped, not evaluated.
      [
        {
          inherit file;
          inherit (v) priority;
          value = v.content;
        }
      ]
    else
      [ (definitionOf v) ];
  # A `definition` record (nixpkgs' `mkDefinition`) IS a definition: its own file, its own value, and
  # nothing below it is discharged but the one override level nixpkgs' `filterOverrides'` strips.
  definitionOf =
    v:
    if (v.value._type or null) == "override" then
      {
        inherit (v) file;
        inherit (v.value) priority;
        value = v.value.content;
      }
    else
      {
        inherit (v) file value;
        priority = defaultPriority;
      };
  # The value-only reading (`isDefinedValue`, lint) is the same body with no enclosing file: ONE
  # algebra, so the value path and the file-pairing folds cannot drift. Its cost is one `file` slot
  # per discharged definition (+16 B), which the hub bench reads below parity.
  dischargeProperties = dischargeIn null;

  # ── dischargePropertiesAt : the same discharge, each result carrying the PATH it was reached by ──
  # `[{ value; priority; path; }]`, where `path` is the steps from the definition value to `value`:
  # `"contents"` and the index for an `mkMerge`, `"content"` for an `mkIf` or an `mkOverride`. Every
  # step names a sub-value of the one before, so a path is an ADDRESS into the definition (the
  # nested-tree key walk's seeds), in the attribute-name / list-index steps
  # gen-scope's `walkAddress` reads.
  #
  # A `definition` record steps `"value"`, and `"value"` `"content"` when its one override level is
  # read, and its entry also carries the record's own `file` (`dischargeDefAt` prefers it).
  #
  # ★ A TWIN, NOT A GENERALISATION. `dischargeIn` above carries no path: one more binding in the
  # value fold is a thunk on every definition, and the hub bench's `wideFreeform` row has no
  # headroom for it. The two agree on values by a cell (`ci/tests/nesting-declaration.nix`,
  # `discharge-twin`, and `ci/tests/definition-record.nix` on records), not by sharing text.
  dischargePropertiesAt =
    let
      bare = path: v: [
        {
          priority = defaultPriority;
          value = v;
          inherit path;
        }
      ];
      go =
        path: v:
        if !(v ? _type) then
          bare path v
        else if v._type == "merge" && v ? __lift && v ? __authored then
          let
            b = prelude.head v.contents;
            e = builtins.elemAt v.contents 1;
            plain = builtins.isList b;
          in
          (
            if !v.__authored then
              [ ]
            else if plain then
              [
                {
                  priority = defaultPriority;
                  value = b;
                  inherit path;
                }
              ]
            else
              go (
                path
                ++ [
                  "contents"
                  0
                ]
              ) b
          )
          ++ [
            {

              __lift = true;
              value = (if plain then builtins.genList (_: liftPad) (builtins.length b) else [ ]) ++ e;
              path =
                if plain then
                  path
                else
                  path
                  ++ [
                    "contents"
                    1
                  ];
            }
          ]
        else if v._type == "merge" then
          prelude.concatLists (
            prelude.imap0 (
              i:
              go (
                path
                ++ [
                  "contents"
                  i
                ]
              )
            ) v.contents
          )
        else if v._type == "if" then
          (
            if v.condition == true then
              go (path ++ [ "content" ]) v.content
            else if v.condition == false then
              [ ]
            else
              throw "‘mkIf’ called with a non-Boolean condition"
          )
        else if v._type == "override" then
          [
            {
              inherit (v) priority;
              value = v.content;
              path = path ++ [ "content" ];
            }
          ]
        else if v._type == "definition" && v ? file && v ? value then
          [
            (
              definitionOf v
              // {
                path =
                  path
                  ++ (
                    if (v.value._type or null) == "override" then
                      [
                        "value"
                        "content"
                      ]
                    else
                      [ "value" ]
                  );
              }
            )
          ]
        else
          bare path v;
    in
    go [ ];
  # The addressed definitions of one definition `{ file; value; at; }`: each its own file (a
  # `definition` record's, else the enclosing one's) and its address from the group's list.
  dischargeDefAt =
    d:
    map (
      x:
      if x ? __lift then
        {
          file = x.file or d.file;
          inherit (x) value __lift;
          at = d.at ++ x.path;
        }
      else
        {
          file = x.file or d.file;
          inherit (x) value priority;
          at = d.at ++ x.path;
        }
    ) (dischargePropertiesAt d.value);

  # ── filterOverrides : keep only the defs of minimum priority-number (highest precedence) ──
  # nixpkgs' override pass. Ties (equal min priority) are all kept and merged downstream, in
  # stable list order (the order pass is intentionally omitted — spec §7).
  filterOverrides =
    defs:
    if defs == [ ] then
      [ ]
    # One definition: the min pass's one comparison is of its priority with itself, and the filter
    # keeps it exactly when that priority equals itself. Both are made here, in the same order, read in place.
    # Only the self-comparison needs an orderable fallback. [] < [] is false,
    # and no fallback enters the minimum or competes with an authored rank.
    else if prelude.length defs == 1 then
      if ((prelude.head defs).priority or [ ]) < ((prelude.head defs).priority or [ ]) then
        (
          if ((prelude.head defs).priority or null) == ((prelude.head defs).priority or null) then
            defs
          else
            [ ]
        )
      else if ((prelude.head defs).priority or null) == ((prelude.head defs).priority or null) then
        defs
      else
        [ ]
    else
      let
        # `priority` bound by the pattern: `d.priority` as `<`'s operand would be a thunk per definition
        # a lift role record is no candidate: the minimum ranges the authored definitions alone, and
        # with none it is the no-definition answer (`null`), never the role record's tier
        minPrio = foldl' (
          m:
          {
            priority ? null,
            ...
          }:
          if priority == null then
            m
          else if m == null || priority < m then
            priority
          else
            m
        ) null defs;
      in
      filter (d: d ? __lift || d.priority == minPrio) defs;

  # ── filterOverridesRich : the override pass exposing the selected priority alongside the winners ──
  # The nixpkgs `filterOverrides'` analogue (winners PLUS the `highestPrio` it resolved). The
  # provenance channel (lib/modules.nix) reads `highestPrio` for a loc's record `priority`. This is a
  # SEPARATE impl, NOT `filterOverrides = (filterOverridesRich defs).winners`: the value path (every
  # structural per-element merge, the freeform pass) calls `filterOverrides` per loc, and routing it
  # through the `{ winners; highestPrio }` wrapper would allocate a throwaway record per element —
  # measurably regressing the collection perf workloads. So `filterOverrides` keeps its direct,
  # allocation-free form and this rich variant is used only (lazily) where `highestPrio` is wanted.
  filterOverridesRich =
    defs:
    if defs == [ ] then
      {
        winners = [ ];
        highestPrio = null;
      }
    else
      let
        # `priority` bound by the pattern: `d.priority` as `<`'s operand would be a thunk per definition
        # a lift role record is no candidate: the minimum ranges the authored definitions alone, and
        # with none it is the no-definition answer (`null`), never the role record's tier
        minPrio = foldl' (
          m:
          {
            priority ? null,
            ...
          }:
          if priority == null then
            m
          else if m == null || priority < m then
            priority
          else
            m
        ) null defs;
      in
      {
        winners = filter (d: d ? __lift || d.priority == minPrio) defs;
        highestPrio = minPrio;
      };

  # ── sortProperties : the ORDER pass — strip the `mkOrder` wrapper, THEN sort ──
  # nixpkgs `lib/modules.nix` `sortProperties`. It runs LAST of the three passes, on the defs
  # `filterOverrides` kept, and it does two things in one step: unwrap every order marker to its
  # `content`, and stable-sort every def by its order priority.
  #
  # ★★★ `priority` IS OVERLOADED ACROSS TWO AXES AND THE FIELD NAME HIDES IT — this is the one
  # hazard in the pass. `dischargeProperties` above stamps the OVERRIDE priority (100 by default,
  # `mkForce` 50, …) onto EVERY def; the order axis is a different number line entirely
  # (`defaultOrderPriority` 1000, `mkBefore` 500, `mkAfter` 1500). nixpkgs' own `strip` OVERWRITES
  # `priority` with the order number and gets away with it only because the pass order is
  # discharge → filterOverrides → sortProperties: override filtering has already consumed the
  # override priority by the time the order priority lands on top of it.
  #
  # ★★ TWO CONSEQUENCES, AND THE SECOND IS WHAT DEFUSES THE FIRST:
  #   1. **Under nixpkgs' SHAPE the pass order is not negotiable.** Sorting before `filterOverrides`
  #      hands the override pass the ORDER numbers as if they were override numbers: it keeps only
  #      the minimum, one definition survives, and `mkBefore`/`mkAfter` silently become an override.
  #      Measured by seeding exactly that — nixpkgs' `strip` plus a reordered spine — against
  #      `mkBefore [a]` · `[b]` · `mkAfter [c]`, which collapses to `[ "b" ]`. No type catches it;
  #      the three-element ordering cell in ci/tests/parity-surface.nix is what does.
  #   2. **This impl does NOT overwrite `priority`, so the overload is gone rather than managed.**
  #      A VERBATIM port of nixpkgs' `strip`/`compare` is WRONG HERE anyway, because the two engines'
  #      inputs differ: nixpkgs' plain defs reach the pass UNSTAMPED, so
  #      `def.priority or defaultOrderPriority` correctly reads 1000 for them, while gen-merge's
  #      plain defs already carry the stamped override 100 — the same expression finds 100 and sorts
  #      every plain def BEFORE a `mkBefore`. Measured by seeding the verbatim port: `[ "b" "a" "c" ]`
  #      where nixpkgs gives `[ "a" "b" "c" ]`. The order key therefore rides its OWN field,
  #      `orderPriority`, and the override `priority` survives the pass untouched. The extra field is
  #      inert downstream — every consumer of a winner record projects `file`/`value` — and keeping
  #      it beats a second map over the defs to strip it.
  #      ★ SCOPED HONESTLY: because `priority` is left alone, this pass is in fact ROBUST to being
  #      run before `filterOverrides` — the seed in (1) reds only with nixpkgs' `strip` restored.
  #      It still runs LAST, both to stay readable against the nixpkgs spine it reproduces and
  #      because "read `priority` after the sort and it still means the override axis" is a property
  #      worth keeping true rather than one worth relying on nobody testing.
  #
  # `sort` is stable, so a marker-free def list (every key `defaultOrderPriority`) comes back in the
  # order it went in: on the fast path this pass is the identity permutation.
  sortProperties =
    let
      inherit (prelude) sort;
      sortProperties =
        defs:
        let
          strip =
            def:
            if isOrderMarker def.value then
              def
              // {
                value = def.value.content;
                orderPriority = def.value.priority;
                orderStated = true;
              }
            else
              def // { orderPriority = defaultOrderPriority; };
        in
        sort (a: b: a.orderPriority < b.orderPriority) (map strip defs);
    in
    sortProperties;

  # ── pushDownProperties : distribute a config-root property into its keys ──────
  # `config = mkIf c { a = 1; }` must behave as `{ a = mkIf c 1; }` (nixpkgs pushDownProperties):
  # the property is pushed to each key BEFORE per-option def collection. Returns a plain attrset
  # keyed by option name, each value possibly still property-wrapped (resolved later by discharge).
  # A property wrapping something that is not an attrset (`mkIf c true`) has no keys to distribute
  # into, so that value is returned as it stands (nixpkgs' `mapAttrsIfAttrs`), with any of its
  # conditions dropped, and the reader that expected definitions refuses it by name, naming the
  # module and the option path (`lib/modules.nix`, `mergeTree`).
  #
  # From the first override met, the properties on the way down compose into one `wrap`, outermost
  # first, and `wrap` is mapped onto each branch's own keys BEFORE the branches join (nixpkgs'
  # `concatMap` over `pushDownContent`). So `mkForce (mkMerge [ { x = a; } { x = b; } ])` pushes to
  # `x = mkMerge [ (mkForce a) (mkForce b) ]`, two definitions at 50, and never to
  # `x = mkForce (mkMerge [ a b ])`: discharge peels one override and would serve the merge marker
  # itself as the value. A condition with no override above it wraps the joined keys instead: discharge
  # descends a condition's content and a merge's contents alike, so `mkIf c (mkMerge [ a b ])` and
  # `mkMerge [ (mkIf c a) (mkIf c b) ]` discharge to the same definitions in the same order, and the join
  # builds one condition per key where distributing builds one per branch per key.
  pushDownProperties =
    v:
    if v ? _type then
      if v._type == "merge" then
        foldl' mergeConfigAttrs { } (map pushDownProperties v.contents)
      else if v._type == "if" then
        let
          c = pushDownProperties v.content;
        in
        if !(isAttrs c) then
          c
        else
          mapAttrs (_: content: {
            _type = "if";
            condition = v.condition;
            inherit content;
          }) c
      else if v._type == "override" then
        let
          wrapOf = u: if u._type == "if" then mkIf u.condition else mkOverride u.priority;
          go =
            wrap: u:
            if u ? _type && u._type == "merge" then
              foldl' mergeConfigAttrs { } (map (go wrap) u.contents)
            else if u ? _type && (u._type == "if" || u._type == "override") then
              let
                inner = wrapOf u;
              in
              go (x: wrap (inner x)) u.content
            else if isAttrs u then
              mapAttrs (_: wrap) u
            else
              u;
        in
        go (mkOverride v.priority) v.content
      else
        v
    else
      v;

  # Combine two config attrsets; a key present in both becomes an mkMerge of the two. An operand that
  # is not an attrset is the join's result as it stands (the first one met), for the reader that
  # expected definitions to refuse by name.
  mergeConfigAttrs =
    a: b:
    if !(isAttrs a) then
      a
    else if !(isAttrs b) then
      b
    # The fold's `{ }` seed joins to `b` itself, no copy; `{ }` on the left, as `==` reads its left operand's `type`.
    else if { } == a then
      b
    else
      a
      // mapAttrs (
        k: bv:
        if a ? ${k} then
          mkMerge [
            a.${k}
            bv
          ]
        else
          bv
      ) b;

  # ── THE BAND A CONTRIBUTOR'S OWN EVALUATION RESOLVED A LEAF AT (ADR-0029) ──
  # Contributor-local resolution: each contributor resolves its own leaves, and a leaf MOVES only
  # at the band its own priority pass selected. The thresholds are the owner's ruling verbatim, on
  # the number line above: force < 100 ≤ set < 1000 ≤ default < 1500 ≤ unset. `unset` moves nothing:
  # at 1500 and above the only surviving definitions are option defaults (`mkOptionDefault`, a
  # declared `default =`), which the receiver's own declaration supplies.
  priorityBand =
    p:
    if !builtins.isInt p then
      throw "gen-merge.priorityBand: the priority is a ${builtins.typeOf p}, not an override number"
    else if p < 100 then
      "force"
    else if p < 1000 then
      "set"
    else if p < 1500 then
      "default"
    else
      "unset";

  # `bandedLeaves scope result`: per leaf of one `evalModuleTree` result, the record its
  # contributor moves or the record of why it moves nothing. An attrset mirroring `provenance`, so it
  # is LAZY PER LOC: the walk decides leafness from the declaration (`result.options`) and never
  # forces a declared leaf's record to build the tree. Reading one leaf costs what reading its
  # `provenance` costs: one discharge and one priority pass over that leaf's definitions, forced to
  # WHNF. It never forces the merged value, and a `value` field is read only when it is demanded.
  # The key set costs what `provenance`'s own does.
  #
  # CLASSIFIED BEFORE THE PRIORITY IS READ, because two states carry `priority = null`:
  #   · a leaf with no declaration is freeform, classified by its record's `priorityState`: `observed`
  #     carries the number its own fold selected and bands as below, `noDefinition` and `unobservable`
  #     carry `priority = null` ⇒ unset;
  #   · `defs = [ ]` is a declared leaf nobody defined, with or without an empty value ⇒ unset;
  #   · otherwise the priority is a number, and `priorityBand` decides.
  # An error raised while a leaf's definitions are collected PROPAGATES from its record. It is never
  # read as "no definition": the engine publishes a record for an undefined leaf, so no `tryEval`
  # stands between the two (lib/modules.nix `mergeOptionWith`).
  #
  # `scope` IS THE CALLER'S. An `evalModuleTree` result carries no contributor identity, so the
  # scope is stamped here, once per call, onto every record. Every other field of a record is read
  # from THIS `result` alone (`priority`, `winners` and `defaulted` from its `provenance`, `value`
  # from its `config`), so a record never mixes two evaluations. Whether `scope` names the
  # contributor that `result` was evaluated for is decided where the caller pairs them, and nothing
  # here can see that pairing.
  #
  # `loc` is the path within `config` (and within `provenance`), relative to any `prefix`.
  #
  # Two positional operands, configuration first: the scope is stamped, the
  # result is the subject read, so `bandedLeaves scope` maps over one contributor's results.
  bandedLeaves =
    scope: result:
    let
      # A freeform leaf is classified by the state its record publishes: an observed priority bands as a declared
      # leaf's does, a key with no surviving definition moves nothing, and a fold whose selection gen cannot
      # observe is UNOBSERVABLE (`unset: freeform`), never read as empty.
      freeformLeaf =
        loc: p:
        if p.priorityState == "observed" then
          leaf loc p
        else if p.priorityState == "noDefinition" then
          {
            inherit scope loc;
            reason = "unset: no definition";
          }
        else
          {
            inherit scope loc;
            reason = "unset: freeform";
          };
      # Never classified through `winners`: its order pass forces each winning VALUE to WHNF
      # (the order marker test), so a declared `default = throw …` would fire. `defs` and `priority` force
      # only the definitions' wrappers.
      leaf =
        loc: p:
        if p.defs == [ ] then
          {
            inherit scope loc;
            reason = "unset: no definition";
          }
        else
          let
            band = priorityBand p.priority;
          in
          if band == "unset" then
            {
              inherit scope loc;
              reason = "unset: default-only";
              inherit (p) priority defaulted;
            }
          else
            {
              inherit scope loc band;
              inherit (p) priority winners;
              value = prelude.getAttrByPath loc result.config;
            };
      # A declared node is a leaf iff its declaration is; a node with no declaration is freeform,
      # where a leaf record is the one whose `winners` is `null` (a freeform GROUP holding a key
      # named `winners` holds an attrset there, never null).
      walk =
        opts: loc:
        mapAttrs (
          n: p:
          let
            at = loc ++ [ n ];
            decl = opts.${n} or null;
          in
          if decl != null && (decl._type or null) == "option" then
            leaf at p
          else if decl == null && (p.winners or { }) == null then
            freeformLeaf at p
          else
            walk (if decl == null then { } else decl) at p
        );
    in
    if !builtins.isString scope then
      throw "gen-merge.bandedLeaves: `scope' is a ${builtins.typeOf scope}, not the contributor's scope id"
    else if
      !(builtins.isAttrs result && result ? options && result ? provenance && result ? config)
    then
      throw "gen-merge.bandedLeaves: `result' is not an `evalModuleTree' result (it needs `options', `provenance' and `config')"
    else
      walk result.options [ ] result.provenance;
in
{
  liftedMerge = authored: base: extra: {
    _type = "merge";
    contents = [
      base
      extra
    ];
    __lift = true;
    __authored = authored;
  };
  # the lift role is read off the record discharge itself consumes (a `_type = "merge"` record that
  # `liftedMerge` built), never off a user value's keys
  isLifted = v: (v._type or null) == "merge" && v ? __lift && v ? __authored;
  inherit
    priorityBand
    bandedLeaves
    mkOverride
    mkOptionDefault
    mkDefault
    mkForce
    mkMerge
    mkIf
    mkOrder
    mkBefore
    mkAfter
    mkDefinition
    isProperty
    isOrderMarker
    dischargeProperties
    dischargePropertiesAt
    dischargeIn
    dischargeDefAt
    liftPad
    filterOverrides
    filterOverridesRich
    sortProperties
    pushDownProperties
    defaultPriority
    defaultOrderPriority
    ;
}
