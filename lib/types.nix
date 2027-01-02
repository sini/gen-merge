# Structural merge-strategy types (spec §2 + §4).
#
# These are the MERGE half — the types that own how their defs combine. Each carries a `.mergeDefs
# loc defs`. Leaf CHECKING types (str/int/bool/enum/path/…) come from gen-types (injected), NOT here
# — gen-merge answers "how do defs combine?", gen-types answers "is v well-typed?" (spec §4). `raw`
# and `anything` live here because they are defined by their MERGE behavior (one-def / recursive),
# not by a value predicate.
#
# ★★★ THE VOCABULARY UTTERS NO FOREIGN CONSTANT. What a type says about itself it says in gen's own
# words — `verify`/`admits` for its domain, `mergeDefs` for its fold, `typeMergeRel` for whether two
# of them merge, `carries`/`recarry` for what it wraps, `substructure` for what it declares,
# `whenEmpty` for what it is worth when nobody defined it. The nixpkgs `optionType` protocol — its
# fourteen field names, its payload spellings, its `option-type` tag — lives in ONE unit,
# `lib/interface.nix`, and a type acquires it only by being exported through that boundary. A foreign
# name appearing in this file is the boundary leaking, and `ci/tests/interface.nix` is what says so.
{
  prelude,
  core,
  # The leaf vocabulary (gen-types), for its exported identity half (`mkIdentity`). A vocabulary
  # publishing none leaves every composite here unminted.
  types,
}:
let
  inherit (prelude)
    isList
    isAttrs
    concatMap
    concatLists
    concatStringsSep
    map
    attrNames
    elemAt
    listToAttrs
    foldl'
    optional
    filter
    head
    length
    all
    imap0
    ;
  inherit (core)
    noCheckForDocsModule
    calledNestingRefusal
    mergeDefs
    mergeDefsThreaded
    mergeDefsResolved
    slotsDiffer
    isDefinedBy
    showOption
    defsAsModules
    isModuleValue
    refusingOutside
    interface
    ;

  # the leaf vocabulary's witness declaration, bound once so a composite states it as a variable (no thunk)
  typeWitness = types.typeWitness or null;

  emptySet = {
    value = { };
  };

  # mkOption — a plain descriptor; evalModuleTree reads .type/.default/.apply/.readOnly. Identity
  # (tagged) so the gen-aspects/gen-schema re-host is a `lib.mkOption` → `mkOption` rename.
  mkOption = descriptor: descriptor // { _type = "option"; };

  # ── the gen-native type constructor ─────────────────────────────────────────────────────────────
  # A gen type IS its record. `mkType` adds the one thing every type owes and most do not state — a
  # TYPE-MERGE RELATION — and enforces the one thing a wrapping type may not inherit.
  #
  # THE DEFAULT RELATION IS THE NULLARY ONE: a type with no parameters merges with a same-named
  # partner and refuses everything else. That is right for a type that takes no parameters and WRONG
  # for one that does — two `attrsOf` over different element types would report "mergeable" and
  # silently keep the first — so every parameterised constructor below states its own.
  #
  # ── the sub-protocol is a REQUIRED FORMAL of a wrapping type, not a default ─────────────────────
  # A leaf's answers are that it declares nothing, has NO module-set concept (which is what `null`
  # says, and the only thing it says — a module set that exists and is empty reports `[ ]`), and has
  # nothing to rebuild. They are wrong for every type that wraps another, and a wrapping type left on
  # them reports "declares nothing" indistinguishably from a type that genuinely declares nothing — a
  # consumer reflecting a declared surface off it then fails CLOSED and silently. A default cannot be
  # right for both, so a type that CARRIES something answers all three itself or is refused here, by
  # name. The missing declaration is the design choice; making the field required makes it total.
  #
  # THE DOMAIN IS WHAT THE TYPE CARRIES — a property of the constructor, read off the record, not of
  # any measurement. Two ways a record says it carries something: a `carries` role (an element type,
  # a union's members, a module set) or a substructure that names a module set. Everything else is
  # outside BY THE DOMAIN rather than by a carve-out:
  #   · a leaf carries neither;
  #   · `either`/`oneOf` carry MEMBERS, and they introduce no path level, so `{ }` is their correct
  #     `declares` answer — which they state, rather than inherit;
  #   · `deferredModule` carries a module set, and that set is EMPTY. gen-merge ships no
  #     `deferredModuleWith`/`staticModules`, so it is empty BY CONSTRUCTION rather than by
  #     omission — a fact to report (`[ ]`), not an absence (`null`). It is therefore IN this domain
  #     by the module-set arm and answers all three itself, below.
  #
  # `||` short-circuits, and the order is load-bearing: a container's module set IS its element's, so
  # reading it to decide the domain would force the element type at construction. A `carries` role is
  # settled before that read happens.
  subFormals = [
    "declares"
    "modules"
    "rebuild"
  ];

  # A partner's name, for a refusal — `interface.nameOf`, the one reader every refusal in this library
  # names an operand through, so it is total over anything that can arrive as a merge operand.
  #
  # ★ A REFUSAL'S REASON IS A NOUN PHRASE NAMING THE PAIR, never a sentence repeating the verdict.
  # The relation's reason is read back at the declaration site, which has already said "declared with
  # types that do not merge" before it opens the parenthesis; a reason that says so again produces
  # `types that do not merge (types do not merge: …)`. So every refusal below names the two operands
  # and, where there is one, the DISCRIMINATING FACT — which is the part the reader does not already
  # have from the sentence around it.
  inherit (interface) nameOf keyOf;
  # `self` is what this type's own default relation answers WITH — the value a caller actually holds.
  # It is threaded rather than closed over locally because a type built through `defineType` is used
  # in its EXPORTED form, and a relation answering with the un-exported twin would hand a consumer a
  # merged type its foreign engine cannot read. One knot, tied where the two forms are made.
  mkTypeWith = mkTypeIn null;
  # `row`: the `interface.embeddings` row the constructor states for this type (`defineEmbedded`).
  mkTypeIn =
    row: self: t:
    # ★ THE PATH EVERY CONSTRUCTOR TAKES ALLOCATES NOTHING HERE. The refusal's
    # test reads the record directly and its list is built only to be named, and a record stating its
    # relation is returned before the leaf relation is bound: only a record stating none reads it.
    if
      (t ? carries || ((t.substructure or { }).modules or null) != null)
      && !(
        all (f: (t.substructure or { }) ? ${f}) subFormals
        && (!(t ? carries) || t ? recarry || t ? retainedRelation)
      )
    then
      let
        missingSub = filter (f: !((t.substructure or { }) ? ${f})) subFormals;
        # ★ `recarry` IS OWED BY A TYPE THAT DECLARES A ROLE, and it is the last carried-role formal that
        # was left un-total. The boundary reads it to rebuild this type over another payload wherever it
        # DERIVES the relation, so a carrying record without one that is not answered for otherwise
        # constructs, exports, and then detonates with a bare missing-attribute error the moment a
        # foreign engine applies the functor — an interpreter error naming neither the type nor the
        # field, which is the exact shape making every other formal here required was meant to remove.
        #
        # SCOPED TO THE ROLE, not to carrying in general: `deferredModule` carries a module set through
        # its substructure without declaring a role, so it has no payload to be rebuilt over and owes
        # none. The domain is what the record SAYS it carries, as everywhere else in this check.
        #
        # AND SCOPED TO A REBUILD THIS BOUNDARY ACTUALLY PERFORMS. `recarry' is owed because the export
        # half rebuilds the type over another payload to derive a relation for it. A record that came
        # in STATING its own relation is answered by that instead and is never rebuilt that way, so it
        # owes nothing. `retainedRelation' is gen's own word for that fact and its PRESENCE is the
        # whole question — this file asks what the record says about itself in this library's
        # vocabulary, and the shape of what was retained stays behind the boundary, where it belongs.
        missingRecarry =
          if t ? carries && !(t ? recarry) && !(t ? retainedRelation) then [ "recarry" ] else [ ];
        missing = missingSub ++ missingRecarry;
      in
      throw (
        "gen-merge: the structural type `${nameOf t}' carries a parameter but does not supply "
        + concatStringsSep ", " (map (f: "`${f}'") missing)
        + "; a type that carries something answers for it rather than inheriting a leaf's answers"
      )
    else
    # a record already stating its relation is completed as it is, never copied: a copy would fail
    # the completion stamp the export reads a leaf row through (`interface.embedsOf`)
    if t ? typeMergeRel then
      t
    else
      let
        name = t.name or "raw";
        # THE LEAF RELATION. A gen partner is asked first and with no binding (the embedding is a fact
        # about a FOREIGN partner, and a gen x gen redeclaration, the fan-in of one loc, pays nothing for
        # it): the same key answers `self`. A RAW foreign partner is joined in its own published functor,
        # so the declared type is the partner's record in both orders:
        #  - keyed under an embedding with parameters (`path`, `pathLike`; `interface.embeddings`): in
        #    the partner's relation over the embedding (`interface.joinCarriedInStatedRelation`);
        #  - keyed under an embedding with none (`string`): as a leaf at the embedding's name;
        #  - keyed under an embedding with type-valued parameters (`number`): in the partner's union
        #    relation, rebuilt from its functor (`interface.joinInRebuiltPartner`);
        #  - of the same key (as `elementRel`'s carve-out): as a leaf, and a declined join answers `self`,
        #    EXCEPT for a partner stating a payload (`interface.statesPayload`), which is refused AS THE
        #    DECIDER only (`vetoes = false`, read by `lib/modules.nix` `declaredPair`): nixpkgs' default
        #    relation, which the twin states, asserts two leaves agree on a payload, so the twin refuses it
        #    where the twin decides; where the partner decides, its OWN relation answers, as nixpkgs lets
        #    it. `self` would drop the partner's check unsaid (ADR-0025 item 1). The other declines (a
        #    functor with no `type` or no `binOp`, a join that renames) keep `self`: nixpkgs' twin serves
        #    those pairs where it decides without aborting, and a refusal there would regress a serve
        #    (ADR-0039's serve half).
        # A declined embedding join is REFUSED, never `self`: the partner's own check would be dropped
        # unsaid (ADR-0025 item 1), so the table cannot widen the same-key fallback's reach.
        # A partner of another key is refused AS THE DECIDER only where it is foreign: always for a raw
        # partner, and for a partner stating a relation where it carries `retainedRelation` (its author's).
        # That is the twin's own answer where the twin decides. A gen-native partner of another key keeps
        # the veto, held while this relation, deciding, keys such a partner by type name.
        # gen's own partner is a gen record with NO retained relation; a nixpkgs leaf through a
        # `mkOptionType` door retains its author's relation and is joined here as its raw form is.
        nullaryRel = {
          exact = true;
          __functor =
            _: other:
            if isAttrs other && other ? typeMergeRel && !(other ? retainedRelation) then
              if (keyOf other) == name then
                { merged = self; }
              else
                {
                  refused = "`${nameOf t}' and `${nameOf other}'";
                  vetoes = !(other ? retainedRelation);
                }
            else
              let
                # the row this type's constructor stated, never one its name collides with
                e = row;
                embedKey = isAttrs other && interface.keyedUnderEmbedding e other;
                sameKey = isAttrs other && (keyOf other) == name;
                carriedJoin = interface.joinCarriedInStatedRelation {
                  inherit name self;
                  embedding = e;
                  role = null;
                  carried = null;
                } other;
                leafJoin = interface.joinLeafInStatedRelation {
                  inherit name self;
                  embedding = e;
                } other;
                # a join with a raw foreign partner: the step meets it (`lib/modules.nix` `mergeTypesBy`)
                meet = j: {
                  merged = j;
                  meets = true;
                };
                ownJoin = interface.joinInPartnerRelation self other;
              in
              # a row whose parameters are TYPES (`number` is `either int float`) is joined in the
              # partner's UNION relation, as gen `either`'s carve-out joins it; asked before `e ? params`,
              # which a members row also answers (`interface.rowOver`) and whose data join aborts on it
              if embedKey && e ? members then
                let
                  unionJoin = interface.joinInRebuiltPartner {
                    role = "alternatives";
                    inherit self;
                  } other;
                in
                if unionJoin != null then
                  meet unionJoin
                else
                  {
                    refused = "`${nameOf t}' and an `${e.name}' partner whose members are not this type's embedding";
                  }
              else if embedKey && e ? params then
                if carriedJoin != null then
                  meet carriedJoin
                else
                  { refused = "`${nameOf t}' and a `${e.name}' partner whose payload is not this type's embedding"; }
              else if embedKey && !sameKey then
                if leafJoin != null then
                  meet leafJoin
                else
                  { refused = "`${nameOf t}' and a `${e.name}' partner whose relation declines the join"; }
              else if sameKey && interface.statesPayload other && ownJoin != null then
                meet ownJoin // { twinRefuses = true; }
              else if sameKey && interface.statesPayload other then
                {
                  refused = "`${nameOf t}' and a `${name}' partner stating a payload, which a leaf does not";
                  vetoes = false;
                }
              else if sameKey then
                meet (if leafJoin == null then self else leafJoin)
              else
                {
                  refused = "`${nameOf t}' and `${nameOf other}'";
                  vetoes = false;
                };
        };
      in
      t
      // {
        typeMergeRel = nullaryRel;
      };

  # The gen record alone, answering with itself. This is the substrate vocabulary with nothing of the
  # foreign protocol on it, and it is what the boundary is handed.
  mkType =
    t:
    let
      self = mkTypeWith self t;
    in
    self;

  # defineType — the gen record AND its expression in the foreign protocol, as one value.
  #
  # ★ THIS IS THE CROSSING SITE, AND THERE IS ONE OF IT. Every type this library constructs is built
  # here, so "which values carry the foreign protocol, and where did they acquire it" has a
  # one-line answer instead of a survey. THAT THE SAME VALUE CARRIES BOTH IS FORCED, not convenient:
  # the published `types` namespace is the drop-in a foreign module system mounts, and the type a
  # consumer writes there is handed to this library's own fold as readily as to a foreign one. What
  # the boundary buys is not that the two vocabularies live in different values — it is that only ONE
  # unit knows how to get from the first to the second, and that everything above states itself in
  # the first alone.
  #
  # ★ COMPLETION IS IDEMPOTENT. A record this crossing already completed, and that is still the record
  # it completed (its completion stamp holds), is returned as it is: re-completing it would re-derive
  # its protocol from the gen datum alone, and lose what only its constructor states (its
  # `interface.embeddings` row: `defineType (attrsOf int)` would publish `attrsOf`, not `attrsWith`).
  # The presence test comes first, so a record not yet completed (every
  # constructor's, every per-instance descriptor's) pays one attribute test; and the stamp, a cell-wise
  # comparison of the whole record, is asked only of a record publishing a row's functor name
  # (`interface.completedUnderRow`), since a record completed under no row loses nothing by being
  # re-completed: asked of every completed record, it cost the hub bench's `aspects` row +1,299
  # thunks per instance (gen-aspects re-completes `//` copies of its submodules).
  defineType =
    t:
    if t ? _type && interface.completedUnderRow t then
      t
    else
      let
        # ★ A RECORD STATING ITS RELATION AND OWING NO REFUSAL IS EXPORTED AS ITSELF: `mkTypeIn` returns
        # it unchanged, so handing it there costs an argument thunk per construction and decides nothing.
        # The test is `mkTypeIn`'s refusal predicate stated verbatim, not bound: a
        # binding costs a load thunk and a call environment per construction. Every other record,
        # refusal included, takes `mkTypeIn` unchanged. `defineEmbedded` below takes the same path.
        exported =
          if
            t ? typeMergeRel
            && !(
              (t ? carries || ((t.substructure or { }).modules or null) != null)
              && !(
                all (f: (t.substructure or { }) ? ${f}) subFormals
                && (!(t ? carries) || t ? recarry || t ? retainedRelation)
              )
            )
          then
            interface.exportType (core.readsMintedNode exported t)
          else
            interface.exportType (mkTypeWith exported (core.readsMintedNode exported t));
      in
      exported;
  # The same crossing for a type an `interface.embeddings` row stands for, the row stated by the
  # gen-merge constructor building it (`attrsOf`, `lazyAttrsOf`, `deferredModule`, and the leaf
  # vocabulary's completion, `default.nix` `completedLeaves`). The published `defineType` states none,
  # so no caller-written record reaches a row. It is `defineType`'s twin rather than
  # its general case because `defineType` runs per instance (gen-schema's per-instance
  # `mkOptionType`), and threading a `null` row through it costs every instance an environment;
  # for the same reason the row is applied once per constructor, never per construction. Not
  # published: `default.nix` keeps it out of `types`.
  defineEmbedded =
    row:
    let
      exportRow = interface.exportTypeWith row;
      typeRow = mkTypeIn row;
    in
    t:
    let
      exported =
        if
          t ? typeMergeRel
          && !(
            (t ? carries || ((t.substructure or { }).modules or null) != null)
            && !(
              all (f: (t.substructure or { }) ? ${f}) subFormals
              && (!(t ? carries) || t ? recarry || t ? retainedRelation)
            )
          )
        then
          exportRow (core.readsMintedNode exported t)
        else
          exportRow (typeRow exported (core.readsMintedNode exported t));
    in
    exported;

  # ── A COMPOSITE'S IDENTITY ──────────────────────────────────────────────────
  # `identified ctor members mkArgs sealed t` is the source record `t` carrying the identity fields
  # built by the leaf vocabulary's exported identity half (gen-types `mkIdentity`, ADR-0034's
  # per-component clause): a mark over the constructor and one tag per component, and `__sealed`
  # beside it. So a composite is minted whatever its components' regimes, and two constructions of
  # one composite over one component are one type, directly and after transport through `anything`
  # (which carries a `__mint` carrier whole). The constructor is spelled in THIS library's namespace,
  # `gen-merge.<name>`: gen-types' own `listOf`/`attrsOf` mint over the same argument shape, and they
  # fold differently (a concatenation here, the leaf fold there), so one spelling would decide two
  # types one. The fields are lazy, so a declaration that is never compared mints nothing.
  #
  # ★ EACH FIELD IS A SELECTION, NEVER `t // ids`. A `//` forces the identity half's own record, and
  # every binding of its `let` with it, at every construction; a selection leaves it unentered until a
  # field is read. Measured on the hub bench's `aspects` workload (2805 constructions, no mint
  # forced): `t // ids` cost about 22 thunks per construction, the selections about 10.
  #
  # `__typeSelf` is the completion stamp's slot: the export ties it to the record it completes (gen-types
  # `completedType`, `lib/interface.nix` `exportType`), so a `//` copy of a composite is refused at
  # `typeEq` as a copy of a leaf is.
  #
  # ★ IDENTITY AND VALUE ARE TWO QUESTIONS. These fields answer the first: one submodule binding
  # declared twice IS one type (`typeEq` `true`). A redeclaration's VALUE is the second, and it stays
  # the constructor's own relation, never "same type, so merge to the partner": a submodule's relation
  # unions the two module sets, which is not idempotent, so one binding declared twice evaluates its
  # module set twice, as nixpkgs `lib.evalModules` does (a doubled list option reads `[ 1 1 ]` there
  # and here). Merging to the partner served `[ 1 ]`, a value nixpkgs never produces (ADR-0039).
  #
  # A constructor another library states (`mkSubmodule`'s `stated`) arrives qualified,
  # `<library>.<name>`, and keeps that spelling: it is that library's construction, and spelling it
  # `gen-merge.` would decide it one with a gen-merge constructor of the same tail. Decided inside the
  # lazy identity half, so a construction pays nothing for it until its mint is read.
  identified =
    ctor: members: mkArgs: sealed: t:
    if types ? mkIdentity then
      let
        ids = types.mkIdentity (
          if builtins.match "[^.]*" ctor == null then ctor else "gen-merge.${ctor}"
        ) members mkArgs sealed (t.name or ctor);
      in
      t
      // {
        __mint = ids.__mint;
        __payload = ids.__payload;
        __sealed = ids.__sealed;
        ${if members == [ ] then null else "__okAt"} = ids.__okAt;
        __typeSelf = null;
        ${if types ? typeWitness then "__witness" else null} = typeWitness;
      }
    else
      t;

  # mkOptionType — the (loc,defs) custom-merge escape hatch (spec §1 item 6). Its descriptor is
  # written in the FOREIGN protocol's words (`check`, `merge`, `emptyValue`, …) because that is what
  # a nixpkgs `mkOptionType` drop-in means, so it is exactly a round trip through the boundary: the
  # descriptor comes IN through the import environment, acquires the relation every gen type owes,
  # and goes back OUT through the export environment. Consumers write
  # `mkOptionType { name = "aspect"; merge = loc: defs: …; }` and get a type that both gen-merge
  # (dispatches on `.mergeDefs`) and nixpkgs (reads the full protocol) accept. A descriptor stating
  # no fold gets the constructor's default, as nixpkgs' does (`importDescriptor`). A descriptor
  # stating no relation gets `sealedRel` below: one construction redeclared merges, two
  # constructions of one name are refused, and the name alone never decides it.
  mkOptionType =
    descriptor:
    let
      answer = interface.importDescriptor descriptor;
      imported = answer.imported;
      # A descriptor stating no relation gets this one. Its `check` is a caller's
      # function, so it is SEALED (ADR-0034): the name alone cannot say two of them are one type, and
      # merging on it let the later declaration win with its own check. A same-named partner merges
      # only when it is this construction — decided by the reified value under Nix `==`, over
      # `closuresFirst`'s subject so the comparison terminates on two constructions — and every other
      # one is refused by name. A `//` derivation of a built record is a different value, and refuses.
      sealedRel =
        self: other:
        if !(isAttrs other) || (keyOf other) != keyOf imported then
          { refused = "`${nameOf imported}' and `${nameOf other}'"; }
        else if interface.closuresFirst [ other ] other == interface.closuresFirst [ self ] self then
          { merged = self; }
        else
          {
            refused = "`${nameOf imported}' and `${nameOf other}', two separately constructed `mkOptionType' types of one name whose checks are caller-supplied functions and cannot be compared";
          };
      exported = defineType (
        imported
        // {
          typeMergeRel =
            imported.typeMergeRel or {
              exact = true;
              __functor = _: sealedRel exported;
            };
          # the import door strips the check-witness pair as protocol names; a rewriting descriptor's
          # pair is carried past it, so the completion re-ties no witness it did not derive
          ${if interface.rewroteCheck descriptor then "check" else null} = descriptor.check;
          ${if interface.rewroteCheck descriptor then "_checkWitness" else null} =
            (interface.normalizeRewrittenCheck descriptor)._checkWitness;
        }
      );
    in
    if answer ? refused then
      throw answer.refused
    # A stock foreign container crosses as gen's own, already built.
    else if answer ? rehomed then
      answer.rehomed
    else
      exported;

  # deriveType — a type DERIVED from a completed one: the base's behaviour, a delta of metadata, and an
  # identity of its own.
  #
  #   deriveType base {
  #     id = "<string>";        # REQUIRED: the derivation's merge identity, and its functor name
  #     key = <plain data>;     # default null: content two derivations of one `id' must agree on, `=='
  #     fields = b: { … };      # default `_: { }': metadata, as a function of the base it is applied to
  #     name = "<string>";      # default the base's: the value vocabulary its messages speak
  #     description = "<string>";
  #     mint = { minted = …; }; # default per component: an identity the CALLER minted
  #   }
  #
  # ★★ WHY `base // Δ` IS NOT A DERIVATION. A completed type is a FIXPOINT: `defineType` ties the knot
  # once, and every answer that refers back to the type — its relation, `typeMerge`, `functor.type` —
  # is closed over that knot, while every answer that rebuilds it (`recarry`, `substructure.rebuild`,
  # `withArgs`) is closed over its constructor. `//` changes the record and leaves each of them
  # answering for the base: the derivation merges with itself to its base, rebuilds to its base, and
  # mints as its base, while its check and fold stay right, so nothing a value reaches says so. This
  # is the delta applied AFTER the fixpoint. Bracha & Cook 1990 §2.1 ("incremental derivation", the
  # inheritance operator `C = Δ(P) ⊕ P') gives the delta parametric in the parent, which is why
  # `fields` takes the base; that `self` is then re-bound is Cook 1989's account, which that paper
  # defers to and which is cited, not read — the ground here is this file's own knot (`mkTypeWith`'s
  # `self`) and the cells measuring it. So the derivation is built as `mkOptionType` and every
  # parametric leaf build theirs: a SOURCE record overridden first, then completed through
  # `defineType`. No protocol field is written here; the export derives all of them again.
  #
  # The source is the base with `interface.deriveClasses`' derived, tied, identity and datum fields
  # cut; its behaviour crosses unread. A base that is not gen's own record (a foreign type, or a gen
  # one whose `check` a wrapper rewrote) is read through the import boundary first, as `mkOptionType`
  # reads one. The tied fields are stated again, each the base's answer lifted through the derivation
  # (`recarry c' is the derivation over `base.recarry c', a natural map):
  #   · the RELATION merges only a derivation of the same `id' and `key', and answers the base pair's
  #     own join, re-derived. It asks `mergeTypes' — the one dispatch, so a foreign base merges through
  #     the boundary's arm — and never answers with this declaration's own value. Metadata is
  #     left-biased: `key' is the whole of what separates two derivations of one `id'.
  #   · IDENTITY is never the base's (ADR-0034). With no `mint' it is minted PER COMPONENT through the
  #     injected leaf vocabulary's identity half (`identified'): the `id' and the
  #     `key' inert, the base by its mark, or sealed where it carries none or a wrapper rewrote its
  #     `check'. So a derivation is the same type everywhere whenever its arguments are (unless the base is a
  #     witnessed rewrite of `check', whose derivations are COMPARED, ADR-0034), and gen-merge
  #     still mints nothing itself — the one minting authority is gen-identity, behind gen-types. A
  #     caller that minted one passes it and keeps that meaning: it owes a preimage covering the `id',
  #     the `key' and the base's identity, and one omitting the `key' mints two derivations as one.
  #
  # ★ ITS COST IS ONE COMPLETION PER LIFT: a merge, a `recarry' or a rebuild of a derivation
  # re-completes it through `defineType', so a fold over N derivation levels pays N completions and
  # N relation frames, the price gen-schema's `refined' pays for its own lifted relation today.
  #
  # ★ THE PUBLISHED DOOR IS OPTIONS FIRST, then the `id`, then the base:
  # `deriveType { key = …; } "tagged" str`. The options are closed and refused by name at
  # `deriveType opts`; `id` is required, so it is a positional operand, configuration before the
  # base the derivation is taken from. A lift re-derives through the core with the spec it holds.
  deriveType =
    let
      deriveTypeOptions = [
        "key"
        "fields"
        "mint"
        "name"
        "description"
      ];
    in
    prelude.door
      {
        name = "gen-merge.deriveType";
        optional = deriveTypeOptions;
      }
      (
        o: id: base:
        (
          if
            base ? substructure.modules
            && (base ? substructure.forward || interface.sameValue.modules base == null)
            || !(base ? substructure) && interface.isOptionType base
          then
            interface.sameValue.dropped base
          else
            (r: r)
        )
          (
            interface.rebuildClosed.imported base (
              # a stock-owned base states its own coherence through the door; a gen-owned one takes `door` unchanged
              (
                if base ? typeMergeRel then interface.rebuildClosed.door else interface.rebuildClosed.declared base
              )
                (
                  # a gen record whose check a caller rewrote since its completion is closed over it before it is derived from
                  # (`interface.rebuildClosed.own`), as `defineType` closes one
                  deriveTypeCore (
                    if
                      base ? typeMergeRel
                      && interface.rewroteCheck base
                      && !(
                        builtins.isFunction (base.__typeSelf or null) && interface.departsOnlyOutside { check = null; } base
                      )
                    then
                      (b: interface.rebuildClosed.own b b) (interface.normalizeRewrittenCheck base)
                    else
                      base
                  ) (o // { inherit id; })
                )
            )
          )
      );
  deriveTypeCore =
    base: spec:
    let
      classes = interface.deriveClasses;
      id = spec.id or null;
      key = spec.key or null;
      fields = spec.fields or (_: { });
      gen =
        if base ? typeMergeRel && !(interface.rewroteCheck base) then
          base
        else
          let
            answer = interface.importType base;
          in
          if answer ? refused then
            throw answer.refused
          # The import re-homes a stock container and hands a `verify` overlay back unhomed, so the
          # definition would be served unevaluated: the overlay rides on the re-home of the record under
          # it, as the record's `check` does
          else if answer ? rehomed && !(answer.imported ? typeMergeRel) && base ? verify then
            (interface.importType (builtins.removeAttrs base [ "verify" ])).imported
            // {
              inherit (base) verify;
            }
          else
            answer.imported;
      delta = fields gen;
      # Cut from the source: everything but its behaviour. A delta may restate only the name-carried.
      cut = classes.derived ++ classes.tied ++ classes.identity ++ classes.datum;
      fixed = filter (n: !(builtins.elem n interface.exportClasses.nameCarried)) cut ++ classes.behaviour;
      # A witnessed rewrite of the base's `check` is its STATED domain, not this boundary's output
      # (the export keeps it as it keeps its own): the pair crosses the cut.
      stated =
        if interface.rewroteCheck gen || gen ? _checkWitness && (gen ? split || gen ? choose) then
          [
            "check"
            "_checkWitness"
          ]
        else
          [ ];
      notMetadata = filter (n: builtins.elem n fixed) (attrNames delta);
      holdsType =
        v:
        if isAttrs v then
          interface.isOptionType v || v ? typeMergeRel || builtins.any holdsType (builtins.attrValues v)
        else
          isList v && builtins.any holdsType v;
      defect =
        if !(interface.isOptionType base) then
          if interface.typeDefect base != null then
            interface.typeDefect base
          else
            "has not been completed (it states no foreign protocol; build it through `defineType' first)"
        else
          interface.typeDefect base;
      named = "`deriveType' over `${nameOf base}'";
      lift = b: deriveTypeCore b spec;
      relation = {
        exact = true;
        __functor =
          _: other:
          let
            theirs = other.__derivation;
            partner =
              if isAttrs other && other ? __derivation then
                "the derivation `${theirs.id}' of `${nameOf theirs.base}'"
              else
                "`${nameOf other}'";
            pair = "the derivation `${id}' of `${nameOf base}' and ${partner}";
          in
          if !(isAttrs other) || keyOf other != "derivation:${id}" then
            { refused = pair; }
          else if theirs.key != key then
            { refused = "${pair}, whose keys differ"; }
          else
            let
              joined = core.mergeTypesWithin base theirs.base;
              cause = core.mergeTypesReasonWithin base theirs.base;
            in
            if joined == null then
              { refused = "${pair}, whose bases do not merge${if cause == null then "" else ": ${cause}"}"; }
            else
              { merged = lift joined; };
      };
      sealed = {
        unmintable = {
          ctor = id;
          reason = "the derivation `${id}' of `${nameOf base}' states no minted identity (pass `mint' to `deriveType')";
        };
      };
      # A caller's mint keeps its meaning; with none the derivation is identified per component.
      # `__sealed` is TOTAL on both arms: a caller's mint claims an identity over the whole
      # derivation, so it states no sealed component, and gen-types' `idOf` reads it directly.
      callerMint = spec ? mint || !(types ? mkIdentity && types ? typeEq);
      mint = spec.mint or sealed;
      identify =
        if callerMint then
          r:
          r
          // {
            __mint = mint;
            __sealed = { };
          }
        else
          identified "deriveType" [ base ] (tags: {
            inherit id key;
            base = head tags;
          }) [ ];
      sub = gen.substructure or null;
    in
    if defect != null then
      throw "gen-merge: ${named}: the base ${defect}"
    else if !(builtins.isString id) then
      throw "gen-merge: ${named} states no string `id'; a derivation's merge identity is the string it names"
    # A base carrying a parameter under its author's own relation (`retainedRelation`: a foreign container or module
    # set the import keeps as itself) states no `recarry`, and a derivation's join and rebuild are lifts of its base's
    # own, so it is refused by name, naming the door that serves it (README, `deriveType`, costs and residues).
    else if gen ? carries && !(gen ? recarry) then
      throw "gen-merge: ${named} as `${id}': the base carries a parameter under its author's own relation (a foreign container or module set) and states no `recarry'; a derivation answers its base's join and rebuild derived again, and this library has no join of two such bases that keeps every check a declaration states. `defineType' serves the base as itself"
    else if notMetadata != [ ] then
      throw "gen-merge: ${named} as `${id}': `fields' sets ${
        concatStringsSep ", " (map (n: "`${n}'") notMetadata)
      }, which ${
        if length notMetadata == 1 then "is" else "are"
      } not metadata; a type whose behaviour or relation differs is a new type (`mkOptionType'), not a derivation"
    else if holdsType key then
      throw "gen-merge: ${named} as `${id}': its `key' holds an option type, which Nix `==' cannot compare totally; key a derivation by plain data"
    else
      defineType (
        identify (
          builtins.removeAttrs gen (filter (n: !(builtins.elem n stated)) cut)
          // delta
          // {
            name = spec.name or delta.name or gen.name or "raw";
            # The base AS PASSED: the join asks it, and a foreign one answers through the boundary's arm.
            # The base AS READ (`read`): the phrase renders it, so a foreign base is described as the
            # import boundary reads it, within the budget, and never by its own `description`.
            __derivation = {
              inherit base id key;
              # null when this derivation states its phrase. A base derivation stating none is read
              # through to what IT reads, so a chain of them costs the renderer one unit, not one per
              # layer, and keeps its base's phrase however deep it is.
              read =
                if spec ? description || delta ? description then
                  null
                else if gen ? __derivation && (gen.__derivation.read or null) != null then
                  gen.__derivation.read
                else
                  gen;
            };
            typeMergeRel = relation;
          }
          // (
            let
              base' = if gen ? description then interface.carriedPhrase gen else { };
            in
            if spec ? description then
              base' // { inherit (spec) description; }
            else if delta ? description then
              builtins.removeAttrs base' [ "description" ]
            # Nothing stated: the export renders the base's phrase through `__derivation` within its
            # budget. Stating the base's `description` here closes a cycle through the derivation on
            # its own value (`d = deriveType (nullOr (oneOf [ str (listOf d) ])) …`).
            else
              { }
          )
          // (if gen ? recarry then { recarry = c: lift (gen.recarry c); } else { })
          // (if gen ? withArgs then { withArgs = a: lift (gen.withArgs a); } else { })
          // (
            if sub == null then
              { }
            else
              {
                substructure = sub // {
                  rebuild =
                    m:
                    let
                      r = sub.rebuild m;
                    in
                    if r == null then null else lift r;
                };
              }
          )
        )
      );

  # Merge two ELEMENT types — the element stratum's name for `core.mergeTypes` (lib/modules.nix),
  # which is guarded on both halves and stated there. It is the SAME binding the DECLARATION stratum
  # consults when one option is declared twice, which is what makes "these two types do not merge"
  # one answer in this library rather than two that can drift apart. It is that binding's DESCENT
  # (`mergeTypesWithin`): a relation is entered past the pre-flight, which walked every element pair
  # it can meet (`lib/modules.nix` `relationMerge`), so it is not asked again at each level.
  mergeElemTypes = core.mergeTypesWithin;

  # A CONTAINER'S RELATION, shared by every type parameterised by one element. Two containers merge
  # iff their elements merge, and the result is this container rebuilt over the merged element.
  #
  # ★ ROW-FREE, AND THAT IS WHAT MAKES IT GEN'S OWN. The partner arrives as a TYPE, not as a functor
  # payload both sides must agree on the shape of, so a partner that spells its parameter some other
  # way is still a legible operand — its element is read through the boundary's import environment,
  # which is the one place that knows any spelling but this one.
  #
  # ★ ONE CARVE-OUT, against a partner that states its own relation, raw or returned by the `mkOptionType`
  # door (a record stating `retainedRelation` beside `carries`) where gen cannot read that relation whole
  # and the door return's own relation answers the pair with no ad-hoc override, and whose payload is just
  # the element, or is the payload of the richer constructor this container embeds in (`attrsOf` in
  # `attrsWith`, `interface.embeddings`): the partner's own relation decides the pair
  # (`interface.joinCarriedInStatedRelation`), so the merged type is that partner's record and not a
  # gen one, whichever declaration came first. Every other pair is row-free as above. The test for a
  # gen partner sits here, not in the binding, so a gen × gen pair builds nothing for it.
  elementRel = elementRelIn null null;
  # `embedding`: the `interface.embeddings` row the container's constructor states, applied once per
  # constructor (`attrsOfWith`).
  # `rewrites` (`lib/modules.nix` `relationMergeWithin`): a fold step owing a debt hands its thread to the relation, which
  # meets the element pair with the debt one role down (`core.readers`, `core.exports`) and says so (`rolesMet`): the step
  # descends once, never a role meet again after the relation's own element meet
  elementRelIn =
    rewrites: embedding: name: rebuild: element: other:
    if !(isAttrs other) || (keyOf other) != name then
      { refused = "`${name}' and `${nameOf other}'"; }
    else if other ? collects && !(embedding ? collects) then
      # a collection its entries can read stays one whichever declaration decides
      elementRelIn rewrites (embedding // { collects = true; }) name other.collects.over element other
    else
      let
        partnerElem = interface.importedOffered "element" other;
        # the partner's stated element (its own payload, or under the construction this one embeds in)
        stated =
          if partnerElem != null then partnerElem else interface.embeddedOffered embedding "element" other;
        # THE MEET: the element pair through the meeting merge. Where it meets, the partner's relation is
        # asked only about the PARAMETERS (its own element against itself), never a gen element as the decider
        metFirst =
          if other ? carries && !(other ? retainedRelation) || stated == null then
            null
          else if rewrites == null then
            mergeElemTypes element stated
          else
            # a fold step owing a debt meets the element pair with it, one role down (`core.readers`, `core.exports`)
            rewrites.exports (rewrites.readers rewrites (t: t.el) (
              interface.carriedAt "element"
            )) element stated;
        joinOver = if metFirst != null then stated else element;
        # a partner whose payload is its element alone states no parameters to agree on: it is rebuilt
        # over the met element by its own constructor, and its relation is not asked. A door return is joined so
        # only where gen cannot read its stated relation whole (`importedOffered`) and its own closed relation,
        # asked of this pair as nixpkgs asks it, answers a join stating no ad-hoc override at any depth; any other
        # stays gen's partner, so its closure decides the pair where it is the deciding declaration. Every declared
        # role is walked, an option-shaped one (`attrTag`'s tags) at its type, and a join still wrapping types past
        # the walk's fuel is taken as stating one (`importedTypeWalkFuel`'s stated price: refused, never guessed)
        foreignJoin =
          if other ? carries && (!(other ? retainedRelation) || partnerElem != null) then
            null
          else if other ? carries then
            # a door return gen cannot read whole: its own answer is asked once, here; an answer stating an override
            # is marked (`adHocChecked`, a name the library already interns) for the refusal below, which names it; no
            # binding outside this arm, so no other pair pays
            (
              let
                j = (interface.importedMerge other (rebuild element)).merged or null;
                go =
                  fuel: t:
                  isAttrs t
                  && (
                    if (t._type or null) == "option" then
                      go fuel (t.type or null)
                    else
                      (t.merge or { }) ? v2 && !(t.check.isV2MergeCoherent or false)
                      || (
                        if fuel > 0 then
                          builtins.any (go (fuel - 1)) (interface.importedWrapped t)
                        else
                          interface.importedWrapped t != [ ]
                      )
                  );
              in
              if j == null then
                null
              else if go interface.importedTypeWalkFuel j then
                { adHocChecked = true; }
              else
                interface.joinCarriedInStatedRelation {
                  inherit name embedding;
                  role = "element";
                  carried = joinOver;
                  self = rebuild joinOver;
                } other
            )
          else if metFirst != null && partnerElem != null then
            interface.rebuiltOverAt "element" metFirst other
          else
            interface.joinCarriedInStatedRelation {
              inherit name embedding;
              role = "element";
              carried = joinOver;
              self = rebuild joinOver;
            } other;
        # The element pair's own reason, where it states one, rides the refusal: the option is named
        # at the top, and the cause sits one level down.
        elementRefusal =
          partner:
          let
            cause = core.mergeTypesReasonWithin element partner;
          in
          {
            refused = "`${name}' over `${nameOf element}' and `${name}' over `${nameOf partner}', whose element types do not merge${
              if cause == null then "" else ": ${cause}"
            }";
            # the element pair's refusal decides without vetoing (`nullaryRel`), so the container's does too
            vetoes = !(element ? typeMergeRel) || ((element.typeMergeRel partner).vetoes or true);
          };
      in
      if foreignJoin != null && !(foreignJoin ? adHocChecked) then
        let
          # the met element, or the join's own element met with both
          metElem =
            if stated == null then
              null
            else
              let
                joined = interface.carriedAt "element" foreignJoin;
              in
              if metFirst != null then
                metFirst
              else if joined != null then
                interface.meetOf joined [
                  element
                  stated
                ]
              else
                null;
          over = interface.rebuiltOverAt "element" metElem foreignJoin;
        in
        # THE MEET: the container is the partner's constructor over the met element
        if metElem == null then
          {
            merged = foreignJoin;
            meets = true;
          }
        else
          {
            merged = if over != null then over else rebuild metElem;
            meets = true;
            # the element is the pair's own met (`metFirst`), so a step owing no debt meets it no second time
            # (`lib/modules.nix` `relationMergeWithin`): the one descent is this one
            ${if metFirst != null then "rolesMet" else null} = true;
            twinRefuses = element ? typeMergeRel && ((element.typeMergeRel stated).twinRefuses or false);
          }
      else if partnerElem == null then
        # A partner stated under the construction this one embeds in DOES state its element (`stated`),
        # beside parameters gen does not carry; its join refused above, so the refusal names that element.
        if stated == null then
          { refused = "`${name}' and a partner that states no element type of its own"; }
        # (a pair that met above is not met again: a second descent at every level doubles with each level)
        else if metFirst == null && mergeElemTypes element stated == null then
          elementRefusal stated
        else if foreignJoin ? adHocChecked then
          {
            refused = "`${name}' over `${nameOf element}' and a partner over `${nameOf stated}' whose own relation joins this pair with an ad-hoc `type // { check = ...; }' override, which the v2 merge protocol refuses";
          }
        else
          let
            # A partner holding a collection its entries can read does not join itself (its `finish` would be two), so its
            # parameters are asked for over an element that does, and the met element is laid back.
            over =
              if interface.collections.held stated then interface.rebuiltOverAt "element" raw other else null;
            own = (if embedding ? collects then attrsOf else rebuild) raw;
            joined =
              if metFirst == null || over == null then
                null
              else
                interface.joinCarriedInStatedRelation {
                  inherit name embedding;
                  role = "element";
                  carried = raw;
                  self = own;
                } over;
          in
          if joined != null then
            {
              merged = interface.rebuiltOverAt "element" metFirst joined;
              meets = true;
              rolesMet = true;
            }
          else
            {
              refused = "`${name}' over `${nameOf element}' and a partner over `${nameOf stated}' whose own relation does not join this one's parameters";
            }
      else
        let
          merged =
            if rewrites == null then
              mergeElemTypes element partnerElem
            else
              rewrites.exports (rewrites.readers rewrites (t: t.el) (
                interface.carriedAt "element"
              )) element partnerElem;
        in
        if merged == null then
          elementRefusal partnerElem
        else
          {
            merged = rebuild merged;
            ${if rewrites == null then null else "rolesMet"} = true;
            # the element pair's join the twin refuses, carried up as `vetoes` is (read by a foreign engine's ask)
            twinRefuses = element ? typeMergeRel && ((element.typeMergeRel partnerElem).twinRefuses or false);
          };

  # An element's substructure, whichever vocabulary it speaks. A gen type answers from its own
  # record; a foreign one is read through the import environment; a bare parametric constructor (a
  # gen-types `enum`/`struct`/`union` reaching the namespace unapplied) is not a record at all and
  # gets a leaf's answers, which are the true ones for it.
  subOf = element: interface.importedSubstructure element;
  # Whether an element has a substructure of its own to substitute into — asked at the boundary,
  # because the answer depends on which vocabulary the element states it in.
  carriesSub = interface.importedRebuilds;

  # ── THE SPLIT: a container's element positions, stated ONCE ────────────
  # `split : loc -> defs -> [ { step; loc; defs; type; } ]` — the per-element definitions the
  # container's fold computes, each with its POSITION segments (`step`: `[ k ]` for an attribute
  # container, `[ d i ]` for `listOf`, `[ ]` for `nullOr` and `either`), the `loc` its element is
  # folded at, and the element type. The container's own value fold reads it, and so does the
  # nested-tree key walk, so the positions a walk keys and the positions a fold reads are one
  # binding's answer, never two copies that can drift. Where the walk has already applied it, the
  # fold reads the walk's records instead of applying it again: an `attrsOf` of nested trees at an
  # accessor's root (`attrsOfWith`). Each element folds through the engine's CALLED fold, as every
  # container's did before the split existed.
  foldElement = e: mergeDefs e.loc e.type e.defs;
  # An element homed at its position before it folds: a gen container whose element is a foreign container
  # holding a `//` copy whose `verify` the foreign fold cannot read (`interface.owesThroughForeign`)
  # selects it, between two lambdas when the type is built, as `threaded` selects its fold,
  # so a container over any other element pays nothing for it. The threaded twin homes every element.
  homedFoldElement = e: mergeDefs e.loc (interface.homedAt "evalModuleTree" e.loc e.type) e.defs;
  # The step-free containers (`nullOr`, `either`, `postFold`) apply their element's fold to all of its
  # arguments in their own call, never through an adapter over the split record: a function whose
  # body is only the next call holds one more evaluator call frame at every level of a nested chain.
  # This is `homedFoldElement` in that form; `foldElement`'s is `mergeDefs`, and `threadElement`'s is
  # `mergeDefsThreaded ev`, since a step-free element's position is its container's. `nullOr` and `either`
  # take its resolved twin, `homedFoldResolved`, below.
  homedFold = loc: type: mergeDefs loc (interface.homedAt "evalModuleTree" loc type);
  # `homedFold` over definitions its container's position has already resolved (`mergeDefsResolved`).
  homedFoldResolved = loc: type: mergeDefsResolved loc (interface.homedAt "evalModuleTree" loc type);
  # The same element through the engine's THREADED twin: the evaluation's
  # accessor `ev` goes with it, its position extended by the element's `step`, so the tree a nesting
  # element reads is the one at that position. It is the called fold's call with `ev` added.
  threadElement =
    ev: e: mergeDefsThreaded (ev // { position = ev.position ++ e.step; }) e.loc e.type e.defs;
  # The thread an exact container's elements take, decided ONCE, when the type is built: the mark
  # only where the element may fold as such a node (`interface.mayFoldNested`), so any other
  # element's fold allocates nothing for it.
  exactThread =
    let
      # An EXACT container's element (`attrsOf`, `listOf`): marked with its own position, so a container
      # there that the key walk made a container node is read off it (`mergeDefsThreaded`). The mark
      # names one position, so a container below that adds a step clears it.
      threadExact =
        ev: e:
        let
          position = ev.position ++ e.step;
        in
        mergeDefsThreaded (
          ev
          // {
            inherit position;
            exactAt = position;
          }
        ) e.loc e.type e.defs;
      exactThread = element: if interface.mayFoldNested element then threadExact else threadElement;
    in
    exactThread;

  # A `refusingSubmodule`'s stated keys, at file level so a plain submodule allocates
  # nothing for them: the union of two declarations' sets, sorted and unique, so set-equal statements mint
  # equal; the stated keys an argument set supplies; and the refusal naming them, in the type's own terms.
  refusedArgsUnion =
    keys: other:
    attrNames (
      listToAttrs (
        map (k: {
          name = k;
          value = null;
        }) (keys ++ (other.refusedArgs or [ ]))
      )
    );
  refusedArgsHit = keys: a: filter (k: a ? ${k}) keys;
  refusedArgsRefusal = via: keys: "gen-merge: " + refusedArgsReason via keys;
  # The reason alone: a relation's `refused` string carries no `gen-merge:` prefix, since the declaration
  # stratum words it inside its own `declared with types that do not merge (…)`.
  refusedArgsReason =
    via: keys:
    "${via} supplies the base module argument"
    + (if length keys == 1 then " " else "s ")
    + concatStringsSep ", " (map (k: "`${k}'") keys)
    + " to a `submodule' that refuses "
    + (if length keys == 1 then "it" else "them")
    + " from a caller (`refusingSubmodule'): the type states "
    + (if length keys == 1 then "it as an argument" else "them as arguments")
    + " its own evaluation supplies, so a caller's value would replace the evaluation's own";

  # submodule — recurse into a nested evalModuleTree over the submodule module + all defs; binds the
  # per-key `name` (spec §1 item 3). One nested fixpoint per merge (spec §1 item 4).
  #
  # ★ THE CALLER'S BASE MODULE ARGS RIDE ON THE TYPE, NOT ON THE CONSTRUCTOR. `isModuleValue` admits
  # any attrset, so a constructor form — `submodule { modules = …; specialArgs = …; }` — is
  # indistinguishable from a config-shorthand module that happens to set `modules`, and the misread
  # is SILENT. The inlet is therefore a method on the built type, `(submodule mods).withArgs { … }`,
  # which no module value can be mistaken for. `evalModuleTree` already takes `specialArgs ? { }`, so
  # this EXPOSES a channel one level down rather than adding one.
  #
  # ★ THE ARGS ARE A PLAIN DESCRIPTOR ATTRIBUTE AND NOT A SECOND CARRIED ROLE, and that is forced:
  # `interface.roleOf` throws when `carries` names more than one role, because the foreign protocol
  # has exactly one payload slot. `exportType` ends `t // { … }` — a pass-through — so an ordinary
  # attribute crosses the boundary untouched and a gen partner's is readable from the relation.
  #
  # ★★ EVERY REBUILD RE-ENTERS `mkSubmodule`, WHICH IS WHY THERE IS ONE. Three expressions in this
  # record rebuild the type — `recarry`, `substructure.rebuild`, and the relation's union — and one
  # that re-entered the args-less published constructor would drop the caller's args silently.
  # `substructure.rebuild` is the one that looks like an edge case and is not: a foreign engine calls
  # `substSubModules` on EVERY option whose type has a module set (nixpkgs `fixupOptionType`),
  # including a single declaration, and gen's own containers delegate their rebuild to their
  # element's — so `attrsOf ((submodule mods).withArgs { … })` would lose the args without ever
  # crossing the boundary.
  #
  # `partial`: the nested tree's declared options fold PARTIALLY, so its value is a
  # definition tree that a later fold completes (`partialSubmodule`, lib/default.nix). It is data on the
  # nested tree (`nests.partial`), read where the child is evaluated (lib/modules.nix `childTree`). `ctor`
  # is the constructor the type is minted as, `submodule` or `partialSubmodule`: a parameter rather than a
  # choice made here, because an argument computed per construction is a thunk per construction.
  #
  # `refusedKeys`: the base module argument keys the TYPE refuses from a caller, a sorted
  # unique list, `[ ]` for every `submodule` and `partialSubmodule`. A refusal contract the type states,
  # not a fact derived from what its modules read. A caller's args are served as nixpkgs serves them
  # (ADR-0039's base-argument inlet), so a stated key is refused BY PRESENCE wherever a caller's args join
  # the type's — `withArgs` and the relation's union — never by recognising a value. Stated only through
  # `refusingSubmodule` (lib/default.nix), gen's own construct with no nixpkgs twin, and published as a
  # plain descriptor attribute beside `specialArgs` (never in `functor.payload`, which stays nixpkgs'
  # `submoduleWith`'s). It enters the mint, so two types differing only in what they refuse are two types;
  # a type refusing nothing states no attribute, mints as before, and allocates nothing for it.
  #
  # `stated`: `null`, or the construction another library built the module set from,
  # `{ ctor; members; args = tags: { … }; sealed; }`, minted IN PLACE OF the module list's seal (ADR-0034's
  # construction clause: a constructor and its argument components, members by mark and caller content
  # sealed). Stated only through `refusingSubmodule`'s first operand (lib/default.nix). `withArgs` and `rebuild` keep
  # it; the relation's union states its own: the join `gen-merge.submodule-join` over its two operands, each a
  # member by its mark, in module order. `recarry` passes `null`, since a module set a caller
  # carries in is no longer that library's construction, and the list's seal returns.
  #
  # `inst`: where the instance this type's nested tree is served comes from, an attribute set whose
  # `instanceKey` is `{ }` or `{ instance = <lib>; }`: `core`, whose entry is chosen once per engine
  # (lib/modules.nix), and passed as itself so that no construction pays an argument thunk for it. Only the
  # published `submodule` passes `core`, so a nested evaluation serves the `lib` of the type's own instance
  # (ADR-0039, the nested evaluation); `partialSubmodule` and `refusingSubmodule`, gen's own constructs with no
  # nixpkgs twin, pass `{ instanceKey = { }; }` and keep the evaluating engine's, the ruling's bound. Every
  # rebuild keeps it. The union keeps this closure's, the LATER declaration's, where the earlier one states an
  # instance too and the two share no specialArgs key; a pair nixpkgs refuses for a shared key keeps the
  # evaluating engine's, outside the ruled population.
  mkSubmodule =
    partial: ctor: refusedKeys: stated: inst: args: modOrMods:
    let
      mods = if isList modOrMods then modOrMods else [ modOrMods ];
      # A submodule reads its definitions as nixpkgs `types.submodule` does: `mergeDefs` hands them
      # through `defsAsModules true` to a nested `evalModuleTree`, so an attrset def is CONFIG and a
      # function or path def is a MODULE, and the domain is `isModuleValue`'s and not "any value":
      # nixpkgs `submoduleWith`'s `isAttrs x || isFunction x || path.check x`, as at `deferredModule`.
      # Bound once: the fold's domain check below reads this same binding.
      admits = isModuleValue;
      # THE NESTED TREE, STATED AS DATA: the module set and arguments this
      # type's nested evaluation takes, so an evaluation can mint the tree as a node of its own
      # instead of calling it. Each field is today's call's, field for field: `mergeDefs` below
      # (`entry` is one definition read as `defsAsModules true` reads it), `whenEmpty` (`empty`), and the
      # `{ carried; inherited; }` pair the CALLED form evaluates in (`calledMode`): the public
      # `evalModuleTree`'s, `{ carried = true; inherited = false; }`.
      nests = inst.instanceKey // {
        modules = mods;
        specialArgs = args;
        check = null;
        coreShortCircuit = false;
        inherit partial;
        # One seed is the singleton arm of defsAsModules true, without a list and map.
        entry =
          {
            file ? "<def>",
            value,
            ...
          }:
          if isAttrs value then
            {
              _file = toString file;
              config = value;
            }
          else
            core.setDefaultModuleLocation (toString file) value;
        empty = {
          prefix = [ ];
          specialArgs = args;
          check = null;
        };
        calledMode = {
          carried = true;
          inherited = false;
        };
      };
      # The CALLED fold refuses by name: the tree is a child of the one
      # evaluation that holds it, read through `threaded` below.
      called = loc: _: throw (calledNestingRefusal "submodule" "mergeDefs" loc);
      # nixpkgs' `base._module.freeformType`: read off the base evaluation's published `_module`, so
      # through its refusal (`nestedTypes.freeformType`), and the documentation evaluation's for the
      # docs reads (`substructure.freeformType`), whose refusal is the docs module's.
      freeform =
        (core.evalModuleTreeNestedClosed {
          modules = mods;
          inherit (nests.empty) prefix specialArgs check;
        })._module.freeformType;
    in
    defineType (
      # The module set is ONE sealed component, the list itself: its elements keep the caller's slots,
      # so one function module handed to two constructions compares equal on every evaluator. A slot
      # per module (`imap0`) is a fresh thunk per module, which upstream Nix and Determinate compare by
      # slot and Lix by the forced closure.
      # The constructor tag enters the mint (ADR-0034): a `partialSubmodule` and a `submodule` over one
      # module set are two types, and the name, which both keep, decides nothing.
      (
        if stated == null then
          identified ctor [ ]
            (_: {
              specialArgs = args;
              ${if refusedKeys == [ ] then null else "refusedArgs"} = refusedKeys;
            })
            [
              {
                path = [ "modules" ];
                value = mods;
              }
            ]
        else
          identified stated.ctor stated.members (
            tags:
            stated.args tags
            // {
              specialArgs = args;
              ${if refusedKeys == [ ] then null else "refusedArgs"} = refusedKeys;
            }
          ) stated.sealed
      )
        # The record is written twice, once per answer to whether the type refuses a key: a null-named
        # attribute still reserves its slot in every record, so the record of a type refusing nothing states
        # no `refusedArgs` at all, and the branch costs the duplicated text (the form `declArgs` takes).
        # The two literals are the same text but for that one line, held so by
        # `ci/tests/refused-args-literals.nix`.
        (
          if refusedKeys == [ ] then
            {
              name = "submodule";
              unroledNested = if freeform == null then { } else { freeformType = freeform; };
              shorthandOnlyDefinesConfig = true;
              # What a caller supplied through `withArgs`, stated in gen's own words. Empty for a submodule
              # nobody added to, which is what makes the union below total.
              specialArgs = args;
              # THE INLET. A caller's args are forwarded and served as nixpkgs serves them; the one key
              # refused here is one this type states, by presence, where the caller states it.
              withArgs =
                a:
                if refusedKeys == [ ] || all (k: !(a ? ${k})) refusedKeys then
                  mkSubmodule partial ctor refusedKeys stated inst (args // a) mods
                else
                  throw (refusedArgsRefusal "`withArgs'" (refusedArgsHit refusedKeys a));
              inherit admits nests;
              # With no surviving definition the value is the module set evaluated over NO definitions, as
              # nixpkgs `submoduleWith`'s `emptyValue.value = base.config`: `base` is evaluated at no prefix
              # with the documentation placeholder as `name` (`namePlaceholder`), so its defaults read as they
              # would there and an undefined sub-option refuses by name. Inside an evaluation that is the child
              # with an empty seed, read through the threaded fold (`threadedAs` rebinds this field). Read
              # here, no gen evaluation holds the type, so it is the bridge's one root evaluation, as the
              # export's `emptyValue` reads it.
              whenEmpty.value =
                (interface.bridge.emptyChild {
                  position = [ ];
                  inherit nests;
                  loc = [ ];
                  defs = [ ];
                }).config;
              # What this type is parameterised BY. A submodule carries a MODULE SET, which is why its
              # relation unions rather than merges: an option declared as a submodule in two modules ends up
              # declaring the union of what they declare. On a nullary relation the second declaration would
              # be discarded silently.
              carries.moduleSet = mods;
              recarry =
                c:
                mkSubmodule partial ctor refusedKeys null inst args (
                  if isAttrs c && c ? moduleSet then
                    c.moduleSet
                  else
                    throw (import ./carries-text.nix "submodule" "moduleSet")
                );
              typeMergeRel = {
                exact = true;
                __functor =
                  _:
                  (
                    other:
                    if !(isAttrs other) || (keyOf other) != "submodule" then
                      { refused = "`submodule' and `${nameOf other}'"; }
                    # One name, two folds: a partial tree's value is definitions and a full one's is data, so a
                    # mixed redeclaration has no union, and the later declaration would decide which it serves.
                    else if (other.nests.partial or false) != partial then
                      {
                        refused = "`${ctor}' and `${if partial then "submodule" else "partialSubmodule"}'";
                      }
                    # The one datum two `submodule' declarations must agree on beside the name: whether an
                    # attribute-set definition is config (this one) or a module (the tree-as-a-type), nixpkgs'
                    # `shorthandOnlyDefinesConfig'. The reason names it, since the names agree.
                    else if (other.shorthandOnlyDefinesConfig or true) != true then
                      {
                        refused = "`submodule' reading an attribute-set definition as config, and a `submodule' reading every definition as a module";
                      }
                    else
                      let
                        partnerMods = interface.importedOffered "moduleSet" other;
                        # A partner's base module args are read off the descriptor attribute directly, for the
                        # reason stated above: it is an ordinary attribute and survives export.
                        #
                        # ★ SCOPED TO GEN'S OWN MERGE PATH — `lib/modules.nix`'s `mergeTypes`, which is what the
                        # declaration stratum consults when one option is declared twice. A FOREIGN engine merges
                        # two declarations through `functor.binOp` (`lib/interface.nix:665-675`) instead, and
                        # that arm recarries BOTH operands off the LEFT type, so it compares this type's args
                        # with themselves: no conflict can be seen there and the left declaration's args win
                        # silently. That path is not reachable with a gen partner anyway — `importedCarried`
                        # requires a payload stating the module set ALONE, and a foreign `submoduleWith` states
                        # its own parameters beside it, so the arm below hands that pair to the partner's
                        # relation (`interface.joinInStatedRelation`), which reads both payloads whole.
                        partnerArgs = other.specialArgs or { };
                        # Each shared key is decided on the two declarations' OWN slots (`slotsDiffer`):
                        # `zipAttrsWith` collects each set's attribute cell itself, so two declarations
                        # passing one bound value (one nixpkgs `lib`, one function) agree after forcing only
                        # its WHNF on every evaluator, where comparing two selections walked the whole value
                        # on Nix and Determinate. A key only one declaration states never conflicts.
                        slots = builtins.zipAttrsWith (_: vs: vs) [
                          args
                          partnerArgs
                        ];
                        conflicting = filter (k: slotsDiffer slots.${k}) (attrNames slots);
                      in
                      if partnerMods == null then
                        let
                          joined = interface.joinInStatedRelation {
                            name = "submodule";
                            payload = interface.moduleSetPayload {
                              modules = mods;
                              specialArgs = args;
                              shorthandOnlyDefinesConfig = true;
                            };
                            # a stated key the foreign partner supplies is answered by name, before its join
                            keys = refusedKeys;
                          } other;
                        in
                        if joined ? refused then
                          { refused = refusedArgsReason "a redeclaration" joined.refused; }
                        else if joined == null then
                          {
                            refused = "`submodule' and a partner whose module set is stated beside parameters this one does not carry, under no relation of its own";
                          }
                        else
                          { merged = joined; }
                      # A key either declaration refuses and either one's args supply: the union would serve the
                      # caller's value where the type states it never does. The partner's set is read off its
                      # descriptor attribute, as its args are, never off a foreign `binOp`'s payload.
                      else if
                        (refusedKeys != [ ] || other ? refusedArgs)
                        && refusedArgsHit (refusedArgsUnion refusedKeys other) (args // partnerArgs) != [ ]
                      then
                        {
                          refused = refusedArgsReason "a redeclaration" (
                            refusedArgsHit (refusedArgsUnion refusedKeys other) (args // partnerArgs)
                          );
                        }
                      # The module sets UNION, so the args must too — and two declarations that disagree about
                      # what a base module argument IS are a conflict this library names rather than resolves by
                      # declaration order.
                      else if conflicting != [ ] then
                        {
                          refused =
                            "two `submodule' declarations stating different values for the base module argument"
                            + (if length conflicting == 1 then " " else "s ")
                            + concatStringsSep ", " (map (k: "`${k}'") conflicting);
                        }
                      # DECLARATION ORDER: the declaration planes ask the LATER declaration's relation for the join
                      # with the earlier one (`lib/modules.nix` `declaredPair`, `mergeTypesWithin later earlier`; the
                      # earlier relation is asked first only as the veto), so the partner is the earlier declaration
                      # and its modules come after: nixpkgs' `binOp`, `lhs.modules ++ rhs.modules`, which a
                      # declaration list stating no module set mounts as it is (nixpkgs d17afff).
                      # Pinned by `nulled-module-set.test-order-*`; a rebuild over stated sets replaces this list.
                      else if refusedKeys == [ ] && !(other ? refusedArgs) then
                        {
                          merged =
                            mkSubmodule partial ctor refusedKeys
                              {
                                # the union is gen-merge's construction over its two operands, in the order their module sets
                                # concatenate, each a member by its mark and sealed where its own identity is (`lib/interface.nix` `metIdentity`'s shape); inline, since let-bound in `mkSubmodule` it
                                # allocates for every submodule
                                ctor = "gen-merge.submodule-join";
                                members = [
                                  (mkSubmodule partial ctor refusedKeys stated inst args mods)
                                  other
                                ];
                                args = tags: { operands = tags; };
                                sealed = [ ];
                              }
                              (
                                if (other.nests or { }) ? instance && builtins.intersectAttrs args partnerArgs == { } then
                                  inst
                                else
                                  { instanceKey = { }; }
                              )
                              (args // partnerArgs)
                              (mods ++ partnerMods);
                        }
                      else
                        {
                          merged = mkSubmodule partial ctor (refusedArgsUnion refusedKeys other) {
                            # the union is gen-merge's construction over its two operands, in the order their module sets
                            # concatenate, each a member by its mark and sealed where its own identity is (`lib/interface.nix` `metIdentity`'s shape); inline, since let-bound in `mkSubmodule` it
                            # allocates for every submodule
                            ctor = "gen-merge.submodule-join";
                            members = [
                              (mkSubmodule partial ctor refusedKeys stated inst args mods)
                              other
                            ];
                            args = tags: { operands = tags; };
                            sealed = [ ];
                          } { instanceKey = { }; } (args // partnerArgs) (mods ++ partnerMods);
                        }
                  );
              };
              substructure = {
                # What a consumer learns from this type with NO value in hand, the twin of `mergeDefs`:
                #   declares = prefix: (evalModuleTree { inherit prefix; } modules).options
                # Reads `.options` off a standalone evaluation of the fold's own modules, with no defs
                # supplied, as nixpkgs' `extendModules { prefix }` does: the two halves cannot disagree
                # about what a submodule declares, no instance-authored value is forced, and the
                # evaluated record (a nesting option's `value` included) can evaluate its own nested
                # trees.
                declares =
                  prefix:
                  (core.evalModuleTreeClosed {
                    modules = mods ++ [ noCheckForDocsModule ];
                    inherit prefix;
                    specialArgs = args;
                    check = null;
                  }).options;
                freeformType =
                  (core.evalModuleTreeNestedClosed {
                    modules = mods ++ [ noCheckForDocsModule ];
                    inherit (nests.empty) prefix specialArgs check;
                  })._module.freeformType;
                modules = mods;
                # Rebuild this type over the module set a consumer supplies. REPLACES `mods` — it does NOT
                # append: a foreign module system builds the replacement as this type's OWN modules
                # (relocated) plus any sibling declarations, so concatenating would re-include `mods` a
                # second time, double-evaluating the base module (a readOnly config value — e.g.
                # gen-schema's `den.schema._kindNames` — then throws "defined 2 times").
                # A stated construction keeps its statement and seals the supplied set beside it: the set is
                # caller content the statement does not cover (ADR-0034, per component).
                # Decided once per type, not per rebuild: an argument computed per call is a thunk per call.
                rebuild =
                  if stated == null then
                    m: mkSubmodule partial ctor refusedKeys null inst args m
                  else
                    m:
                    mkSubmodule partial ctor refusedKeys (
                      stated
                      // {
                        args =
                          tags:
                          stated.args tags
                          // {
                            rebuilt = {
                              sealed = true;
                            };
                          };
                        sealed = stated.sealed ++ [
                          {
                            path = [ "rebuilt" ];
                            value = m;
                          }
                        ];
                      }
                    ) inst args m;
              };
              # A definition outside `admits` is refused here, naming the option and the file, before the
              # module reader would refuse it without either (`refusingOutside`).
              #
              # `threaded` is the same fold reading the tree through the evaluation's accessor instead of
              # evaluating it here: the site names this tree's `nests`,
              # the fold's `loc` and its `defs`. It tests no `undeclared`, as the called form does not: the
              # child's own evaluation, in `nests.calledMode`, is what refuses a finding there.
              mergeDefs = {
                __functor = _: called;
                threaded =
                  ev: loc: defs:
                  if all (d: admits d.value) defs then
                    (ev.child {
                      inherit (ev) position;
                      inherit nests loc defs;
                    }).config
                  else
                    refusingOutside "submodule" admits null loc defs;
              };
            }
          else
            {
              name = "submodule";
              unroledNested = if freeform == null then { } else { freeformType = freeform; };
              shorthandOnlyDefinesConfig = true;
              # What a caller supplied through `withArgs`, stated in gen's own words. Empty for a submodule
              # nobody added to, which is what makes the union below total.
              specialArgs = args;
              refusedArgs = refusedKeys;
              # THE INLET. A caller's args are forwarded and served as nixpkgs serves them; the one key
              # refused here is one this type states, by presence, where the caller states it.
              withArgs =
                a:
                if refusedKeys == [ ] || all (k: !(a ? ${k})) refusedKeys then
                  mkSubmodule partial ctor refusedKeys stated inst (args // a) mods
                else
                  throw (refusedArgsRefusal "`withArgs'" (refusedArgsHit refusedKeys a));
              inherit admits nests;
              # With no surviving definition the value is the module set evaluated over NO definitions, as
              # nixpkgs `submoduleWith`'s `emptyValue.value = base.config`: `base` is evaluated at no prefix
              # with the documentation placeholder as `name` (`namePlaceholder`), so its defaults read as they
              # would there and an undefined sub-option refuses by name. Inside an evaluation that is the child
              # with an empty seed, read through the threaded fold (`threadedAs` rebinds this field). Read
              # here, no gen evaluation holds the type, so it is the bridge's one root evaluation, as the
              # export's `emptyValue` reads it.
              whenEmpty.value =
                (interface.bridge.emptyChild {
                  position = [ ];
                  inherit nests;
                  loc = [ ];
                  defs = [ ];
                }).config;
              # What this type is parameterised BY. A submodule carries a MODULE SET, which is why its
              # relation unions rather than merges: an option declared as a submodule in two modules ends up
              # declaring the union of what they declare. On a nullary relation the second declaration would
              # be discarded silently.
              carries.moduleSet = mods;
              recarry =
                c:
                mkSubmodule partial ctor refusedKeys null inst args (
                  if isAttrs c && c ? moduleSet then
                    c.moduleSet
                  else
                    throw (import ./carries-text.nix "submodule" "moduleSet")
                );
              typeMergeRel = {
                exact = true;
                __functor =
                  _:
                  (
                    other:
                    if !(isAttrs other) || (keyOf other) != "submodule" then
                      { refused = "`submodule' and `${nameOf other}'"; }
                    # One name, two folds: a partial tree's value is definitions and a full one's is data, so a
                    # mixed redeclaration has no union, and the later declaration would decide which it serves.
                    else if (other.nests.partial or false) != partial then
                      {
                        refused = "`${ctor}' and `${if partial then "submodule" else "partialSubmodule"}'";
                      }
                    # The one datum two `submodule' declarations must agree on beside the name: whether an
                    # attribute-set definition is config (this one) or a module (the tree-as-a-type), nixpkgs'
                    # `shorthandOnlyDefinesConfig'. The reason names it, since the names agree.
                    else if (other.shorthandOnlyDefinesConfig or true) != true then
                      {
                        refused = "`submodule' reading an attribute-set definition as config, and a `submodule' reading every definition as a module";
                      }
                    else
                      let
                        partnerMods = interface.importedOffered "moduleSet" other;
                        # A partner's base module args are read off the descriptor attribute directly, for the
                        # reason stated above: it is an ordinary attribute and survives export.
                        #
                        # ★ SCOPED TO GEN'S OWN MERGE PATH — `lib/modules.nix`'s `mergeTypes`, which is what the
                        # declaration stratum consults when one option is declared twice. A FOREIGN engine merges
                        # two declarations through `functor.binOp` (`lib/interface.nix:665-675`) instead, and
                        # that arm recarries BOTH operands off the LEFT type, so it compares this type's args
                        # with themselves: no conflict can be seen there and the left declaration's args win
                        # silently. That path is not reachable with a gen partner anyway — `importedCarried`
                        # requires a payload stating the module set ALONE, and a foreign `submoduleWith` states
                        # its own parameters beside it, so the arm below hands that pair to the partner's
                        # relation (`interface.joinInStatedRelation`), which reads both payloads whole.
                        partnerArgs = other.specialArgs or { };
                        # Each shared key is decided on the two declarations' OWN slots (`slotsDiffer`):
                        # `zipAttrsWith` collects each set's attribute cell itself, so two declarations
                        # passing one bound value (one nixpkgs `lib`, one function) agree after forcing only
                        # its WHNF on every evaluator, where comparing two selections walked the whole value
                        # on Nix and Determinate. A key only one declaration states never conflicts.
                        slots = builtins.zipAttrsWith (_: vs: vs) [
                          args
                          partnerArgs
                        ];
                        conflicting = filter (k: slotsDiffer slots.${k}) (attrNames slots);
                      in
                      if partnerMods == null then
                        let
                          joined = interface.joinInStatedRelation {
                            name = "submodule";
                            payload = interface.moduleSetPayload {
                              modules = mods;
                              specialArgs = args;
                              shorthandOnlyDefinesConfig = true;
                            };
                            # a stated key the foreign partner supplies is answered by name, before its join
                            keys = refusedKeys;
                          } other;
                        in
                        if joined ? refused then
                          { refused = refusedArgsReason "a redeclaration" joined.refused; }
                        else if joined == null then
                          {
                            refused = "`submodule' and a partner whose module set is stated beside parameters this one does not carry, under no relation of its own";
                          }
                        else
                          { merged = joined; }
                      # A key either declaration refuses and either one's args supply: the union would serve the
                      # caller's value where the type states it never does. The partner's set is read off its
                      # descriptor attribute, as its args are, never off a foreign `binOp`'s payload.
                      else if
                        (refusedKeys != [ ] || other ? refusedArgs)
                        && refusedArgsHit (refusedArgsUnion refusedKeys other) (args // partnerArgs) != [ ]
                      then
                        {
                          refused = refusedArgsReason "a redeclaration" (
                            refusedArgsHit (refusedArgsUnion refusedKeys other) (args // partnerArgs)
                          );
                        }
                      # The module sets UNION, so the args must too — and two declarations that disagree about
                      # what a base module argument IS are a conflict this library names rather than resolves by
                      # declaration order.
                      else if conflicting != [ ] then
                        {
                          refused =
                            "two `submodule' declarations stating different values for the base module argument"
                            + (if length conflicting == 1 then " " else "s ")
                            + concatStringsSep ", " (map (k: "`${k}'") conflicting);
                        }
                      # DECLARATION ORDER: the declaration planes ask the LATER declaration's relation for the join
                      # with the earlier one (`lib/modules.nix` `declaredPair`, `mergeTypesWithin later earlier`; the
                      # earlier relation is asked first only as the veto), so the partner is the earlier declaration
                      # and its modules come after: nixpkgs' `binOp`, `lhs.modules ++ rhs.modules`, which a
                      # declaration list stating no module set mounts as it is (nixpkgs d17afff).
                      # Pinned by `nulled-module-set.test-order-*`; a rebuild over stated sets replaces this list.
                      else if refusedKeys == [ ] && !(other ? refusedArgs) then
                        {
                          merged =
                            mkSubmodule partial ctor refusedKeys
                              {
                                # the union is gen-merge's construction over its two operands, in the order their module sets
                                # concatenate, each a member by its mark and sealed where its own identity is (`lib/interface.nix` `metIdentity`'s shape); inline, since let-bound in `mkSubmodule` it
                                # allocates for every submodule
                                ctor = "gen-merge.submodule-join";
                                members = [
                                  (mkSubmodule partial ctor refusedKeys stated inst args mods)
                                  other
                                ];
                                args = tags: { operands = tags; };
                                sealed = [ ];
                              }
                              (
                                if (other.nests or { }) ? instance && builtins.intersectAttrs args partnerArgs == { } then
                                  inst
                                else
                                  { instanceKey = { }; }
                              )
                              (args // partnerArgs)
                              (mods ++ partnerMods);
                        }
                      else
                        {
                          merged = mkSubmodule partial ctor (refusedArgsUnion refusedKeys other) {
                            # the union is gen-merge's construction over its two operands, in the order their module sets
                            # concatenate, each a member by its mark and sealed where its own identity is (`lib/interface.nix` `metIdentity`'s shape); inline, since let-bound in `mkSubmodule` it
                            # allocates for every submodule
                            ctor = "gen-merge.submodule-join";
                            members = [
                              (mkSubmodule partial ctor refusedKeys stated inst args mods)
                              other
                            ];
                            args = tags: { operands = tags; };
                            sealed = [ ];
                          } { instanceKey = { }; } (args // partnerArgs) (mods ++ partnerMods);
                        }
                  );
              };
              substructure = {
                # What a consumer learns from this type with NO value in hand, the twin of `mergeDefs`:
                #   declares = prefix: (evalModuleTree { inherit prefix; } modules).options
                # Reads `.options` off a standalone evaluation of the fold's own modules, with no defs
                # supplied, as nixpkgs' `extendModules { prefix }` does: the two halves cannot disagree
                # about what a submodule declares, no instance-authored value is forced, and the
                # evaluated record (a nesting option's `value` included) can evaluate its own nested
                # trees.
                declares =
                  prefix:
                  (core.evalModuleTreeClosed {
                    modules = mods ++ [ noCheckForDocsModule ];
                    inherit prefix;
                    specialArgs = args;
                    check = null;
                  }).options;
                freeformType =
                  (core.evalModuleTreeNestedClosed {
                    modules = mods ++ [ noCheckForDocsModule ];
                    inherit (nests.empty) prefix specialArgs check;
                  })._module.freeformType;
                modules = mods;
                # Rebuild this type over the module set a consumer supplies. REPLACES `mods` — it does NOT
                # append: a foreign module system builds the replacement as this type's OWN modules
                # (relocated) plus any sibling declarations, so concatenating would re-include `mods` a
                # second time, double-evaluating the base module (a readOnly config value — e.g.
                # gen-schema's `den.schema._kindNames` — then throws "defined 2 times").
                # A stated construction keeps its statement and seals the supplied set beside it: the set is
                # caller content the statement does not cover (ADR-0034, per component).
                # Decided once per type, not per rebuild: an argument computed per call is a thunk per call.
                rebuild =
                  if stated == null then
                    m: mkSubmodule partial ctor refusedKeys null inst args m
                  else
                    m:
                    mkSubmodule partial ctor refusedKeys (
                      stated
                      // {
                        args =
                          tags:
                          stated.args tags
                          // {
                            rebuilt = {
                              sealed = true;
                            };
                          };
                        sealed = stated.sealed ++ [
                          {
                            path = [ "rebuilt" ];
                            value = m;
                          }
                        ];
                      }
                    ) inst args m;
              };
              # A definition outside `admits` is refused here, naming the option and the file, before the
              # module reader would refuse it without either (`refusingOutside`).
              #
              # `threaded` is the same fold reading the tree through the evaluation's accessor instead of
              # evaluating it here: the site names this tree's `nests`,
              # the fold's `loc` and its `defs`. It tests no `undeclared`, as the called form does not: the
              # child's own evaluation, in `nests.calledMode`, is what refuses a finding there.
              mergeDefs = {
                __functor = _: called;
                threaded =
                  ev: loc: defs:
                  if all (d: admits d.value) defs then
                    (ev.child {
                      inherit (ev) position;
                      inherit nests loc defs;
                    }).config
                  else
                    refusingOutside "submodule" admits null loc defs;
              };
            }
        )
    );

  # The published constructor — signature UNCHANGED, and args-less by construction. A caller adds
  # base module args to the TYPE it returns, never to this. It states this engine's instance (`core`).
  submodule = mkSubmodule false "submodule" [ ] null core { };

  # listOf — concat all list defs in order (byte-mode drops the order pass; spec §7), each element
  # merged through the element type (a submodule element becomes an instance; a leaf is verified).
  listOf =
    let
      inherit (core) isDefinedValue;
      # the empty values a constructor states that read none of its arguments, bound once (no thunk per construction)
      emptyList = {
        value = [ ];
      };
      listOf =
        element:
        let
          # `mergeDefs` walks each definition with `imap0`, so a definition that is not a list is one
          # this type cannot consume — the domain, stated where the type is built and bound once: the
          # fold's domain check reads this same binding and refuses the definition by name.
          admits = isList;
          split =
            loc: defs:
            concatLists (
              imap0 (
                d: def:
                concatLists (
                  imap0 (
                    i: v:
                    optional (isDefinedValue v) {
                      step = [
                        d
                        i
                      ];
                      # nixpkgs `listOf`'s segment, rendered from the same `d` and `i` as the step:
                      # the 1-based definition ordinal and the 1-based index within it, before the drop.
                      loc = loc ++ [ "[definition ${toString (d + 1)}-entry ${toString (i + 1)}]" ];
                      defs = [
                        {
                          inherit (def) file;
                          value = v;
                        }
                      ];
                      type = element;
                    }
                  ) def.value
                )
              ) defs
            );
          called = refusingOutside "listOf" admits (
            if interface.owesThroughForeign element then
              loc: defs: map homedFoldElement (split loc defs)
            else
              loc: defs: map foldElement (split loc defs)
          );
          thread = exactThread element;
        in
        defineType (
          identified "listOf" [ element ] head [ ] {
            name = "listOf";
            inherit admits;
            whenEmpty = emptyList;
            carries.element = element;
            recarry =
              c:
              listOf (
                if isAttrs c && c ? element then c.element else throw (import ./carries-text.nix "listOf" "element")
              );
            typeMergeRel = {
              exact = true;
              __functor = _: (elementRel "listOf" listOf element);
              rewrites = mkMerge: elementRelIn mkMerge null "listOf" listOf element;
            };
            # Descend to the element type under the positional placeholder segment. A container's module
            # set IS its element's, and substituting one rebuilds the container over the substituted
            # element.
            substructure = {
              # The spine's step, stated as data (`interface.forwardStep`): the segment the container adds
              # on its way to `carries.element`. The walk follows it within its fuel and refuses by name at
              # exhaustion. A constant, so stating it allocates no thunk per container.
              forward = "*";
              modules = interface.spineModules interface.importedTypeWalkFuel element;
              declares =
                prefix: interface.spineDeclares interface.importedTypeWalkFuel element (prefix ++ [ "*" ]);
              rebuild =
                m:
                listOf (
                  if carriesSub element then
                    interface.rebuildClosed.element element ((subOf element).rebuild m)
                  else
                    element
                );
            };
            # A position whose every definition was discharged is DROPPED, as nixpkgs' `listOf` drops it.
            # The index is taken BEFORE the drop, as nixpkgs indexes inside its `filter`, so a survivor's
            # loc (and a submodule element's `name`) is its source position whatever an earlier sibling's
            # condition says.
            #
            # ★ THE STEP IS `[ d i ]`, NOT THE LOC. `loc` indexes within ONE definition, so two definitions
            # of one element each both place an element at `"0"`; a position keyed on it would name the two
            # elements once. The step adds the definition's ordinal `d` among the position's definitions.
            inherit split;
            # `threaded` folds the same elements through the engine's threaded twin.
            mergeDefs = {
              __functor = _: called;
              container = "listOf";
              threaded = ev: refusingOutside "listOf" admits (loc: defs: map (thread ev) (split loc defs));
            };
          }
        );
    in
    listOf;

  # attrsOf / lazyAttrsOf — per-key merge through the element type. They differ where nixpkgs' do: a
  # key whose every definition was discharged is DROPPED by `attrsOf` and KEPT by `lazyAttrsOf` (at
  # the element's empty value), so `attrsOf`'s key set forces each key's definitions to WHNF.
  #
  # `defsByKey` groups the definitions by key ONCE (`zipAttrsWith`, nixpkgs' `zipAttrs` grouping), so
  # each key is a lookup, never a scan of the definitions per key; each key's list keeps definition
  # order. Building it forces each definition's value to WHNF, and no element value.
  # `attrsOf`/`lazyAttrsOf` (both folds and the split) and `anything` read it.
  defsByKey =
    defs:
    builtins.zipAttrsWith (_: vs: vs) (
      map (
        d:
        let
          inherit (d) file;
        in
        builtins.mapAttrs (_: value: { inherit file value; }) d.value
      ) defs
    );

  attrsOfWith =
    tyName:
    let
      # A foreign receiver reconstructs by functor name. The no-row export keeps the partial
      # constructor's own key so a lazy receiver cannot silently discard the winning priority.
      row = if tyName == "partialAttrsOf" then null else interface.embeddings.${tyName};
      define = defineEmbedded row;
      rel = elementRelIn null row;
    in
    element:
    let
      # `mergeDefs` takes the key union across the definitions and indexes each by key, so a
      # definition that is not an attrset is one this type cannot consume. Bound once: the fold's
      # domain check reads this same binding and refuses the definition by name.
      admits = isAttrs;
      at = loc: k: ds: {
        step = [ k ];
        loc = loc ++ [ k ];
        defs = ds;
        type = element;
      };
      # Selected ONCE, when the type is built, and not per call. `attrsOf` keeps only a key some
      # definition still defines after discharge (its key set forces each definition to WHNF);
      # `lazyAttrsOf` keeps every key. Both read `defsByKey`.
      split =
        if tyName == "attrsOf" then
          loc: defs:
          let
            byKey = defsByKey defs;
          in
          concatMap (
            k:
            let
              ds = byKey.${k};
            in
            optional (isDefinedBy ds) (at loc k ds)
          ) (attrNames byKey)
        else
          loc: defs:
          let
            byKey = defsByKey defs;
          in
          map (k: at loc k byKey.${k}) (attrNames byKey);
      # Both containers' THREADED fold reads the split: the lazy one's key
      # set is every key, so its values stay unforced until read, as its called fold's are.
      #
      # The lazy fold MARKS its elements `under`, once per fold call: an
      # element whose position the key walk made a container node is read off that node rather than
      # folded inline (`mergeDefsThreaded`). An element that nests directly is never a container
      # node, so that fold sets no mark (decided once, when the type is built). A container node
      # exists only under an accessor that states `containerNodes` (a gen evaluation's key walk);
      # under the bridge each element folds inline, one root evaluation per nested tree.
      marks = tyName == "lazyAttrsOf" && !(interface.isNesting element);
      thread = if tyName == "attrsOf" then exactThread element else threadElement;
      # THE DIRECT FOLD. At an accessor's root, the key walk has already applied
      # the split of an `attrsOf` whose element nests directly, and keeps one record per element:
      # its `key` (`[ k ]`), its `loc`, and its `defs` after the passes the engine's element fold
      # would re-run. The fold reads those records (`ev.child { positions = true; }`) and hands each
      # to the element's own threaded fold, whose door tests the same definitions. Where every
      # definition is `{ }` there is no element and nothing is read, as the walk would mint nothing.
      # An element stating `verify` or a rewritten `check` folds by the engine's element path, which
      # reads them, and so does every other position, accessor and container. The choice is made
      # here, between two lambdas, so the other folds pay nothing for it.
      threaded =
        if
          tyName == "attrsOf"
          && interface.isNesting element
          && !(element ? verify)
          && !(
            element ? _checkWitness
            && element ? check
            && (
              element.check != element._checkWitness
              || (element.mergeDefs.completed._checkWitness or null) != element._checkWitness
            )
          )
          # a nesting fold that is not the one its record was completed with folds by the engine's element path, which
          # owes the record's check (`modules.nix` `threadedAs`)
          && element.mergeDefs == (element.mergeDefs.completed.mergeDefs or null)
        then
          ev:
          refusingOutside tyName admits (
            loc: defs:
            if !(ev.containerNodes or false) || ev.position != [ ] then
              listToAttrs (
                map (e: {
                  name = head e.step;
                  value = thread ev e;
                }) (split loc defs)
              )
            else if all (d: d.value == { }) defs then
              { }
            else
              listToAttrs (
                map (r: {
                  name = head r.key;
                  value = element.mergeDefs.threaded (ev // { position = r.key; }) r.loc r.defs;
                }) (builtins.attrValues (ev.child { positions = true; }))
              )
          )
        else
          ev:
          refusingOutside tyName admits (
            loc: defs:
            let
              ev' = if marks && ev.containerNodes then ev // { under = true; } else ev;
            in
            listToAttrs (
              map (e: {
                name = head e.step;
                value = thread ev' e;
              }) (split loc defs)
            )
          );
      # The CALLED fold, selected once when the type is built (below).
      called = refusingOutside tyName admits (
        if tyName == "attrsOf" && interface.owesThroughForeign element then
          loc: defs:
          listToAttrs (
            map (e: {
              name = head e.step;
              value = homedFoldElement e;
            }) (split loc defs)
          )
        else if interface.owesThroughForeign element then
          loc: defs:
          builtins.mapAttrs (
            k: mergeDefs (loc ++ [ k ]) (interface.homedAt "evalModuleTree" (loc ++ [ k ]) element)
          ) (defsByKey defs)
        else if tyName == "attrsOf" then
          loc: defs:
          listToAttrs (
            map (e: {
              name = head e.step;
              value = foldElement e;
            }) (split loc defs)
          )
        else
          loc: defs: builtins.mapAttrs (k: mergeDefs (loc ++ [ k ]) element) (defsByKey defs)
      );
    in
    define (
      identified tyName [ element ] head [ ] {
        name = tyName;
        inherit admits;
        whenEmpty = emptySet;
        carries.element = element;
        recarry =
          c:
          attrsOfWith tyName (
            if isAttrs c && c ? element then c.element else throw (import ./carries-text.nix tyName "element")
          );
        # gen-merge keeps `attrsOf`/`lazyAttrsOf` as distinct type NAMES where nixpkgs unifies both
        # under one constructor discriminated by a payload field. Distinct names are the conservative
        # direction: the two never merge with each other. Each is a POINT of the unified foreign
        # constructor's payload, so it is published under that constructor and joins a same-named
        # foreign partner in that partner's relation (`interface.embeddings`, through `elementRel`). The
        # rebuild keeps THIS container's name, so the distinction survives substitution.
        typeMergeRel = {
          exact = true;
          __functor = _: (rel tyName (attrsOfWith tyName) element);
          rewrites = mkMerge: elementRelIn mkMerge row tyName (attrsOfWith tyName) element;
        };
        # Descend to the element under the per-key placeholder segment, so an `attrsOf (submodule …)`
        # registry exposes its INSTANCE option surface to an introspecting consumer.
        substructure = {
          forward = "<name>";
          modules = interface.spineModules interface.importedTypeWalkFuel element;
          declares =
            prefix: interface.spineDeclares interface.importedTypeWalkFuel element (prefix ++ [ "<name>" ]);
          rebuild =
            m:
            attrsOfWith tyName (
              if carriesSub element then
                interface.rebuildClosed.element element ((subOf element).rebuild m)
              else
                element
            );
        };
        inherit split;
        # `attrsOf`'s fold is the split's elements, each folded through the element type and placed at
        # its key.
        #
        # ★ `lazyAttrsOf`'S FOLD IS THE SPLIT'S TWIN, NOT ITS READER, and that is measured, not chosen:
        # it is the hub bench's `wideFreeform` hot path, whose thunk band and allocation bound have no
        # headroom, and reading the split there costs a record per key (measured at 92dec6e + this
        # split: thunks 1.096 -> 1.166 over the 1.096 band, alloc 0.805 -> 0.856 over 0.806, rc 6).
        # So its text is the fold it was, selected once at construction, and it agrees with the split
        # by a cell (`ci/tests/nesting-declaration.nix`, `lazy-fold-is-the-split's`) rather than by
        # sharing a binding. A nesting element never reaches this fold once the threaded half lands:
        # its option folds through the threaded twin, which reads the split.
        #
        # A PARTIAL container folds every key by `mergeDefsPartial`: its value at a key is that key's winning
        # definitions merged, under the priority that selected them, so a later fold of it with further
        # definitions is the fold over all of them. The key set and the split are `lazyAttrsOf`'s.
        mergeDefs =
          if tyName == "partialAttrsOf" then
            {
              # the key walk reads this container as the lazy one it is
              container = "lazyAttrsOf";
              __functor =
                _:
                refusingOutside tyName admits (
                  loc: defs:
                  builtins.mapAttrs (
                    k:
                    core.mergeDefsPartial (loc ++ [ k ]) (
                      if interface.owesThroughForeign element then
                        interface.homedAt "evalModuleTree" (loc ++ [ k ]) element
                      else
                        element
                    )
                  ) (defsByKey defs)
                );
              threaded =
                ev:
                refusingOutside tyName admits (
                  loc: defs:
                  listToAttrs (
                    map (e: {
                      name = head e.step;
                      value = core.mergeDefsThreadedPartial (
                        ev // { position = ev.position ++ e.step; }
                      ) e.loc e.type e.defs;
                    }) (split loc defs)
                  )
                );
            }
          else
            {
              __functor = _: called;
              container = tyName;
              inherit threaded;
            };
      }
    );

  attrsOf = attrsOfWith "attrsOf";
  lazyAttrsOf = attrsOfWith "lazyAttrsOf";
  # Its own constructor, and not an overlay on `lazyAttrsOf`: the relation, `recarry` and `rebuild` each answer
  # with a partial container.
  partialAttrsOf = attrsOfWith "partialAttrsOf";

  # collectionOf { args; finish; } element — an `attrsOf` whose entries are handed the collection they stand in.
  # `args` takes the collection's two views, `{ raw; finished; }`, both lazy, and answers the module arguments its
  # entries receive, under the names the container's author chose; it is applied once for a collection, so what it
  # builds over a view is shared by the entries. `raw` is the merged collection and `finished` is `finish raw`, the
  # value this type answers: an `apply` the option states runs after it, and no entry sees that. The tie is the
  # container's own: nothing above it is reachable, and a collection inside a collection gives its entries the inner
  # one. In this engine the collection is a container node of the one tree (lib/modules.nix `childTree`) whose
  # children are the entries; under the bridge each entry is a root, as it is there without the view. The names
  # `args` answers may not depend on a view.
  #
  # Two declarations join whichever decides, and nothing either states is dropped: their arguments are both given,
  # an argument name two of them give is refused where an entry is read, and two `finish` have no order, as two
  # `apply` have none. Two declarations are two providers even of one function, which nothing can tell from two.
  # THE ONE ORDER THIS LIBRARY DOES NOT DECIDE: in nixpkgs' evaluation the last declaration's own relation rebuilds
  # its own container (`f.type (f.binOp f.payload f'.payload)`), which holds neither view nor `finish`. So the
  # published `lazy` is neither of nixpkgs' two, and that relation finds no common parameter and refuses. The same holds
  # in this library's evaluation inside an `attrTag` declared twice: nixpkgs' own declaration merge joins a tag's option.
  collectionOf =
    prelude.door
      {
        name = "gen-merge.types.collectionOf";
        required = [ "args" ];
        optional = [ "finish" ];
      }
      (
        given:
        let
          pattern = prelude.patternOf given.args;
          takesViews =
            pattern.kind != "set"
            ||
              (pattern.ellipsis || pattern.formals ? raw && pattern.formals ? finished)
              && all (f: f == "raw" || f == "finished" || pattern.formals.${f}) (attrNames pattern.formals);
          # the arguments an evaluation supplies itself: an entry would lose its own
          supplied = {
            config = null;
            options = null;
            lib = null;
            name = null;
            specialArgs = null;
            _class = null;
            _prefix = null;
          };
          # one provider's own answer, asked of each provider before two are laid together
          answer =
            a:
            if isAttrs a then
              a
            else
              throw "gen-merge: `collectionOf': `args' answered a value of type `${builtins.typeOf a}', where it answers the set of arguments its entries receive";
          answered =
            element: a:
            if !(isAttrs a) then
              answer a
            else if builtins.intersectAttrs supplied a != { } then
              throw "gen-merge: `collectionOf': `args' gives `${head (attrNames (builtins.intersectAttrs supplied a))}', an argument every evaluation supplies itself, so an entry would lose its own. Give it another name"
            else if builtins.intersectAttrs (interface.collections.args element) a != { } then
              throw "gen-merge: `collectionOf': `args' gives `${head (attrNames (builtins.intersectAttrs (interface.collections.args element) a))}', which the entry type already states as its own argument. Give it another name"
            else
              a;
          build =
            opts: element:
            let
              inherit (opts) args finish tree;
              rebuild = build opts;
              plain = attrsOf element;
              joinedOpts = other: {
                tree = if tree == null then other.tree else tree;
                finish = if finish == null then other.finish else finish;
                args =
                  own:
                  let
                    a = answer (args own);
                    b = answer (other.args own);
                    both = builtins.intersectAttrs a b;
                  in
                  if both != { } then
                    throw "gen-merge: two `collectionOf' declarations of one option each give their entries the argument `${head (attrNames both)}'. Give one of them another name"
                  else
                    a // b;
              };
              relation =
                rewrites: other:
                if other ? collects && finish != null && other.collects.finish != null then
                  { refused = "two `collectionOf' types that each state a `finish'"; }
                else if
                  other ? collects && tree != null && other.collects.tree != null && tree != other.collects.tree
                then
                  { refused = "two `collectionOf' types joined with foreign containers of different parameters"; }
                else
                  let
                    over = if other ? collects then build (joinedOpts other.collects) else rebuild;
                    joined = elementRelIn rewrites (
                      interface.embeddings.attrsOf
                      // {
                        collects = true;
                        ${if tree == null then null else "params"} = tree;
                      }
                    ) "attrsOf" over element other;
                    parameters = (interface.metWith.anything.shapeOf 0 joined.merged).p;
                  in
                  # a foreign partner's join is that partner's plain container: the collection is rebuilt over its element
                  if joined ? merged && !(joined.merged ? collects) then
                    joined
                    // {
                      merged = build (
                        opts // { tree = if parameters == interface.embeddings.attrsOf.params then null else parameters; }
                      ) (interface.carriedAt "element" joined.merged);
                    }
                  else
                    joined;
              # the entry type holding the arguments: gen's by its inlet, another engine's by one more module; what the
              # entry's record states beside its constructor (a check) is carried over it, as over every rebuild
              handed =
                a:
                let
                  checked = answered element a;
                in
                (
                  if element ? withArgs then
                    interface.rebuildClosed.element element (element.withArgs checked)
                  else
                    # as the declaration fixup rebuilds an `attrsOf`: what each level states is carried at that level
                    (interface.carriedAtDepth true [ plain ] (
                      plain.substructure.rebuild (
                        (subOf element).modules ++ [ (builtins.seq checked { config._module.args = checked; }) ]
                      )
                    )).carries.element
                )
                # a refusal of the entry prints its type: the phrase made with the arguments would read the collection that
                # is being merged
                // {
                  inherit (element) description;
                };
              # a collection over its merged value, lazily: its value, and the container whose entries hold both views
              collection =
                raw:
                let
                  value = if finish == null then raw else finish raw;
                in
                {
                  inherit value;
                  member = attrsOf (
                    handed (args {
                      inherit raw;
                      finished =
                        if finish == null then
                          throw "gen-merge: `collectionOf': the `finished' view was asked for, and this collection states no `finish'. An option's own `apply' runs after the collection and its entries cannot see it. Read the `raw' view, or state that step as the collection's `finish'"
                        else
                          value;
                    })
                  );
                };
              # the collection where no node holds it: `fold` merges the tied container
              tiedBy =
                fold:
                let
                  tied = collection (fold tied.member);
                in
                tied.value;
              documented =
                if !(element ? withArgs) then
                  element
                else
                  let
                    outside = throw "gen-merge: `collectionOf': the collection was read outside one, as documentation reads an entry's options. State a `defaultText' on the option whose default reads it";
                  in
                  handed (args {
                    raw = outside;
                    finished = outside;
                  });
            in
            if (subOf element).modules == null then
              throw "gen-merge: `collectionOf': an entry is a submodule, or a container of one, and this element is `${interface.nameOf element}'"
            else
              # its published `lazy` is neither of the two: a foreign relation deciding a join finds no common parameter
              defineEmbedded
                (
                  interface.embeddings.attrsOf
                  // {
                    params = interface.embeddings.attrsOf.params // {
                      lazy = "collectionOf";
                    };
                  }
                )
                (
                  identified "collectionOf" [ element ] head
                    (
                      [
                        {
                          path = [ "args" ];
                          value = args;
                        }
                      ]
                      ++ optional (finish != null) {
                        path = [ "finish" ];
                        value = finish;
                      }
                    )
                    {
                      name = "attrsOf";
                      admits = isAttrs;
                      whenEmpty = if finish == null then emptySet else { value = finish { }; };
                      carries.element = element;
                      recarry =
                        c:
                        rebuild (
                          if isAttrs c && c ? element then
                            c.element
                          else
                            throw (import ./carries-text.nix "attrsOf" "element")
                        );
                      typeMergeRel = {
                        exact = true;
                        __functor = _: relation null;
                        rewrites = relation;
                      };
                      substructure = (attrsOf documented).substructure // {
                        rebuild =
                          m:
                          rebuild (
                            if carriesSub element then
                              interface.rebuildClosed.element element ((subOf element).rebuild m)
                            else
                              element
                          );
                      };
                      inherit (plain) split;
                      inherit collection;
                      # Its parameters, as the meet reads them: an `attrsOf`'s, or those of the foreign container it was joined
                      # with (`tree`; nixpkgs' `placeholder`). Read off the published `lazy`, or short of that container's
                      # own, a join would look like a wider one, which owes the other declaration's check only where that
                      # declaration's own parameters refuse the value.
                      __shapeTree =
                        interface.metWith.anything.shapeOf interface.importedTypeWalkFuel plain
                        // (if tree == null then { } else { p = tree; });
                      collects = {
                        inherit args finish tree;
                        over = rebuild;
                      };
                      mergeDefs = {
                        __functor =
                          _: loc: defs:
                          tiedBy (m: m.mergeDefs loc defs);
                        container = "attrsOf";
                        threaded =
                          ev: loc: defs:
                          if ev.containerNodes or false then
                            (ev.child { inherit (ev) position; }).value
                          else
                            # each entry's root reads the names of its arguments, as a child of a node does (`childTree`)
                            tiedBy (
                              m:
                              m.mergeDefs.threaded (
                                ev
                                // {
                                  child =
                                    site: if site ? nests then builtins.seq site.nests.specialArgs (ev.child site) else ev.child site;
                                }
                              ) loc defs
                            );
                      };
                    }
                );
        in
        if !(prelude.isFunction given.args) then
          throw "gen-merge: `collectionOf': `args' is a function of the collection's views, `own: { … }', and this is a value of type `${builtins.typeOf given.args}'"
        else if !takesViews then
          throw "gen-merge: `collectionOf': `args' is called with the two views `raw' and `finished', and its pattern does not take them. Write `own: { … }', or end the pattern with `...'"
        else if (given.finish or null) != null && !(prelude.isFunction given.finish) then
          throw "gen-merge: `collectionOf': `finish' is a function of the merged collection, and this is a value of type `${builtins.typeOf given.finish}'"
        else
          build {
            inherit (given) args;
            finish = given.finish or null;
            tree = null;
          }
      );

  # attrs — the NULLARY container: an attribute set whose KEYS are its whole content, with no element
  # type to descend into. The injected leaf library answers "is this value an attribute set", which is
  # a predicate over ONE value; a module system asks two further questions a predicate cannot state —
  # what zero definitions are worth, and how several of them combine. Those are properties of a merge
  # STRATEGY, and every other container in this file already answers them here.
  #
  # ★ THE NAME COLLIDES, AND THE COLLISION IS DECLARED IN TWO PLACES BECAUSE IT IS TWO COLLISIONS.
  # The EXPORT collision — this name is already in the leaf library's export environment — is admitted
  # by the `attrs` allowlist entry at `lib/default.nix`, which keeps the shadowed predicate reachable.
  # The TYPE-MERGE collision is new at this name and is not the same fact: unlike `listOf`/`attrsOf`,
  # whose two spellings disagree in their NAMES and so never meet as merge operands, both spellings
  # here are literally `attrs`. That is what the stated relation below answers.
  attrs =
    let
      # The domain stays the predicate's. What this type does with a definition OUTSIDE that domain
      # is stated by its fold, which every caller of the fold runs. Bound once, for `admits` and for the
      # fold's domain check alike; the fold is published stating the record it was completed with, this
      # constant (`mergeDefs.completed`), so the engine's option site reads `admits` only
      # on a copy whose `admits` or fold departs from it (`checked`).
      admits = isAttrs;
      fold = refusingOutside "attrs" admits (
        loc: defs:
        let
          merged = foldl' (res: d: res // d.value) { } defs;
          filesAt =
            k: concatStringsSep ", " (map (d: toString (d.file or "<def>")) (filter (d: d.value ? ${k}) defs));
          refusal =
            k: vs:
            let
              cells = map (v: [ v ]) vs;
              other = head (head (filter (c: c != head cells) cells));
            in
            if prelude.isFunction (head vs) && prelude.isFunction other then
              "gen-merge: option `${showOption loc}' has `attrs' definitions that set `${k}' to a function, and Nix compares functions only by identity, so these cannot be shown to agree (${filesAt k})"
            else
              "gen-merge: option `${showOption loc}' has `attrs' definitions that set `${k}' to different values (${filesAt k})";
        in
        if length defs < 2 then merged else core.unionAgreeing refusal defs
      );
    in
    defineType {
      name = "attrs";
      inherit admits;
      whenEmpty = emptySet;
      # STATED, NOT INHERITED, AND TWO-LEVEL. The default nullary relation matches on `.name` alone,
      # which is right for a name this library alone mints. This is not one of those, so a name-only
      # relation would answer `merged` to any same-named partner and silently adopt a fold that is not
      # this one's. The second level asks the DISCRIMINATING FACT — did the partner bring a fold of its
      # own? — through `mergeDefs`, the same presence test the engine's own dispatch asks. A partner
      # with no fold of its own is joined to this fold and MET (`nullaryRel`'s convention for a raw
      # foreign partner), so its `check` is kept and its fold is not adopted, as nixpkgs' own twin does.
      #
      # ★ THREE ANSWERS, AND THE THIRD IS WHY THERE ARE NOT TWO. Collapsing the name mismatch and the
      # foldless same-name case into one `else` reports "a partner named `attrs'" about a partner named
      # `string', and reaches the refusal shape this file's discipline forbids — the same name on both
      # sides of the pair, which tells the reader nothing they did not already have.
      typeMergeRel = {
        exact = true;
        __functor =
          _:
          (
            other:
            if !(isAttrs other) || (keyOf other) != "attrs" then
              { refused = "`attrs' and `${nameOf other}'"; }
            else if other ? mergeDefs then
              { merged = attrs; }
            else
              {
                merged = attrs;
                meets = true;
              }
          );
      };
      # THE FOLD IS TOTAL OVER ITS INPUT IN BOTH DIRECTIONS, and each refusal is a catchable throw
      # naming the option, this type, and the files that wrote the definitions at fault.
      #
      # ★ THE DOMAIN CHECK RUNS BEFORE THE FOLD, matching `either`'s fold below — and it has to run
      # there rather than after. The engine's `verify` dispatch reads the FOLDED result, so a definition
      # this type cannot consume would reach `//` first and the interpreter would answer with a raw
      # type error naming neither the option nor the file, an abort no caller can turn into a
      # diagnostic. The check is `refusingOutside`, the one every structural container here uses.
      #
      # ★ A SURVIVING SAME-KEY DISAGREEMENT IS AN UNRESOLVED AMBIGUITY, NOT AN OVERRIDE (ADR-0029). By
      # the time this fold runs the priority pass has already resolved every INTENDED override, so two
      # definitions setting one key to different values is a disagreement nobody expressed, and letting
      # fold order drop one side is the silent-loss shape this project refuses. Definitions that set a
      # key to EQUAL values lose nothing, so that key serves the value nixpkgs' `//` fold serves
      # (ADR-0039). Equality is `slotsDiffer`, the definers' own value slots under `==`.
      # The function text is for two functions only, the pair `==` cannot show to agree; a function
      # against a non-function is shown to disagree, and reads as different values.
      #
      # ★ DECIDED PER KEY, WHERE THE KEY IS READ. The key set is the union's, forced as before; each
      # shared key's comparison sits inside its own value, so reading one key never forces another's
      # `==` — the strictness nixpkgs does not have stays confined to the key that is read.
      mergeDefs = {
        __functor = _: fold;
        completed = attrs;
      };
    };

  # deferredModule (spec §1 item 7) — collect defs into ONE module (via imports), located; NEVER
  # forced by the composition plane. Output is a plain, import-usable module value (nixpkgs-faithful:
  # a deferred module's fold produces `{ imports = [ … ]; }`), handed opaque to the terminal.
  deferredModule =
    let
      inherit (core) setDefaultModuleLocation;
    in
    let
      # A type carrying no domain at all accepts every definition, which is right only for a type
      # whose fold really does accept any value. This one's does not: `mergeDefs` wraps each def into
      # an `imports` list, and the engine's `callM` (lib/modules.nix) can apply only a path, a string
      # naming an absolute path, a function, a `__functor` attrset, or a plain attrset. Any other
      # value carried into `imports` unexamined would be refused by whoever imports it — accepted
      # HERE and failing somewhere else, with no option path and no definition file. So the fold
      # refuses it here, by name, through the same binding it states as `admits`.
      #
      # The domain is nixpkgs `deferredModuleWith`'s `isAttrs x || isFunction x || path.check x`,
      # whose `path` predicate admits a STRING beginning with `/` as well as a path; `callM` imports
      # both.
      admits = isModuleValue;
      fold = refusingOutside "deferredModule" admits (
        loc: defs: {
          imports = map (
            d: setDefaultModuleLocation "${toString (d.file or "<def>")}, via option ${showOption loc}" d.value
          ) defs;
        }
      );
    in
    defineEmbedded interface.embeddings.deferredModule {
      name = "deferredModule";
      inherit admits;
      # The completion stamp's slot (the export ties it, gen-types `completedType`), with no mint: a
      # row-stated type carries the stamp so that re-completing it returns it as it is
      # (`defineType`), and a `//` copy of it does not.
      __typeSelf = null;
      ${if types ? typeWitness then "__witness" else null} = typeWitness;
      # ── the module set is EMPTY, and empty is not absent ─────────────────────────────────────────
      # `null` and `[ ]` are two different facts, and a single `null` cannot carry both: `null` says
      # "this type has no sub-module concept at all" (a leaf's answer), `[ ]` says "this type has a
      # module set and there is nothing in it". Reported as `null`, this type's "has nothing to
      # declare" was indistinguishable from a leaf's "declares nothing" — the missing distinction is
      # the design choice, so the encoding states it. gen-merge ships no
      # `deferredModuleWith`/`staticModules`, which is exactly WHY the set is empty by construction
      # rather than by omission, and why reporting it is a statement of fact and not a stub.
      #
      # The three answers are stated together because a consumer reads them together: a foreign module
      # system branches on whether the module set is null and, on every other type, REPLACES the
      # option's type with the rebuild. So a non-null module set with a leaf's null rebuild would hand
      # every mounted option a null type — the encoding and the rebuild are one decision, not two.
      substructure = {
        declares = _prefix: { };
        modules = [ ];
        # Rebuilding over the empty set is this same type. Over a NON-EMPTY one there is nothing to
        # build: without a static-module parameter the modules could only be dropped, and a rebuild
        # that silently discards what it was handed is the wrong value with no diagnostic. Refuse by
        # name instead.
        rebuild =
          m:
          if m == [ ] then
            deferredModule
          else
            throw (
              "gen-merge: `deferredModule' cannot be rebuilt over a module set of "
              + toString (length m)
              + "; it carries no static modules and dropping them would lose the declarations silently"
            );
      };
      # Every same-named partner, gen's own included, is joined in its stated relation over this type's
      # embedding (`interface.joinCarriedInStatedRelation`), so a foreign partner's static modules
      # survive the join rather than being dropped by a nullary answer of `self`.
      typeMergeRel = {
        exact = true;
        __functor =
          _:
          (
            other:
            let
              sameName = isAttrs other && (keyOf other) == "deferredModule";
              joined =
                if sameName then
                  interface.joinCarriedInStatedRelation {
                    name = "deferredModule";
                    embedding = interface.embeddings.deferredModule;
                    role = null;
                    carried = null;
                    self = deferredModule;
                  } other
                else
                  null;
            in
            if joined != null then
              { merged = joined; }
            else if !sameName then
              { refused = "`deferredModule' and `${nameOf other}'"; }
            else
              {
                refused = "`deferredModule' and a same-named partner that states no relation this type embeds in";
              }
          );
      };
      mergeDefs = {
        __functor = _: fold;
        completed = deferredModule;
      };
    };

  # Membership predicate for union dispatch. gen-types leaf checkers expose `verify` (v → null|err);
  # gen-merge structural types expose `admits` (v → bool). Prefer `verify` FIRST — a gen-types
  # `check` is curried (not v → bool), so it must never be applied here — and fall through to the
  # import environment for a FOREIGN element, which states its domain in the foreign protocol's
  # words and nowhere else.
  #
  # A STRUCTURAL TYPE OWES ITS OWN ANSWER HERE, and "accepts anything" is not one: it is right for a
  # type whose fold really does accept any value (`raw`, `anything`), and a standing lie for one
  # whose fold does not. Left on it inside a union it is worse than imprecise — the union's domain is
  # a disjunction over its members, so ONE member answering "yes" to everything makes the whole union
  # unable to refuse anything, and the definition the member cannot consume reaches the interpreter
  # instead (`either`, below).
  #
  # A `check` a foreign wrapper rewrote over a gen member is asked too: nixpkgs'
  # union reads its members' `check`, so a member it refines away is not chosen.
  # The ownership test is gen-types' `rewritesCheck`, restated inline for cost, negated: a call is an
  # environment on every member asked. The construction door holds this spelling to the protocol
  # (`lib/default.nix`).
  isValid =
    t: v:
    # a `verify` judging a merged value is asked by the head judgement (`interface.importedHeadJudge`), whole; asked
    # here, per definition, it is the record's own `check`
    if t ? verify && (!(t ? typeMergeRel || t ? __typeSelf) || t ? carries) then
      (t.check.__verifyProjection or t.check) v
    else if t ? verify then
      # a leaf's `verify` is its per-value domain (a record that carries a role took the arm above), and an `admits`
      # stated beside it is domain too
      t.verify v == null
      && (!(t ? admits) || t.admits v)
      && (
        !(t ? _checkWitness && t ? check)
        || (t.check == t._checkWitness && (t ? mergeDefs || t ? __meetJoin || !(interface.rewroteCheck t)))
        ||
          (
            t ? mergeDefs.headJudge
            && (t ? carries.alternatives || (t.mergeDefs.container or null) == "nullOr" && t ? carries.element)
          )
          && builtins.isString (union.checkedMembership t v)
        || interface.admitsCarried t v
      )
      # a `check` on a record carrying no witness is a foreign one, and its fold applies it (`modules.nix` `ownFold`);
      # a leaf's curried one rides beside its completion stamp
      && (t ? _checkWitness || !(t ? check) || t ? __typeSelf || t.check v)
    else if t ? admits then
      t.admits v
      && (
        !(t ? _checkWitness && t ? check)
        ||
          t.check == t._checkWitness
          && (
            !(t ? split || t ? choose || t ? nests || t ? mergeDefs.completed)
            || (t.mergeDefs.completed._checkWitness or null) == t._checkWitness
          )
          && (t ? mergeDefs || t ? __meetJoin || !(interface.rewroteCheck t))
        ||
          (
            t ? mergeDefs.headJudge
            && (t ? carries.alternatives || (t.mergeDefs.container or null) == "nullOr" && t ? carries.element)
          )
          && builtins.isString (union.checkedMembership t v)
        || interface.admitsCarried t v
      )
      && (t ? _checkWitness || !(t ? check) || t.check v)
    else
      let
        foreign = interface.importedAdmits t;
      in
      if foreign == null then true else foreign v;

  # Private to the boundary. The public either accepts ordinary operands only.
  union = {
    rebuild = left: unions.build left (left false);
    inherit (unions) ending refusesWhole;
    # A UNION'S CHECKED MEMBERSHIP, AS A VALUE (P3 row 34): `true` or `false`, or the defect of the first member that is no
    # type which `v`'s path reaches. One walk, composed through each member union's own. The published `check` refuses a
    # defect loc-less (`lib/interface.nix` `exportTypeWith`); a fold reading a check defers it to its own fold, which names
    # the option (`isValid`, `checkedFold`).
    checkedMembership =
      t: v:
      let
        read =
          m:
          if !(m ? verify || m ? admits || m ? check) && interface.typeDefect m != null then
            interface.typeDefect m
          else if
            (
              m ? mergeDefs.headJudge
              && (m ? carries.alternatives || (m.mergeDefs.container or null) == "nullOr" && m ? carries.element)
            )
          then
            if
              !(m ? _checkWitness && m ? check)
              ||
                m.check == m._checkWitness
                && (
                  m ? verify
                  || !(m ? split || m ? choose || m ? nests || m ? mergeDefs.completed)
                  || (m.mergeDefs.completed._checkWitness or null) == m._checkWitness
                )
            then
              union.checkedMembership m v
            else
              (x: if builtins.isString x then x else m.check v) (union.checkedMembership m v)
          else
            isValid m v;
      in
      if t ? carries.alternatives then
        (x: if x == true || builtins.isString x then x else read (elemAt t.carries.alternatives 1)) (
          read (head t.carries.alternatives)
        )
      else if v == null then
        true
      else
        read t.carries.element;

  };

  # nullOr — a MERGE-aware nullable (NOT gen-types' verify-only `checkedOption`, which would drop
  # a wrapped merge-type's behaviour, e.g. a ref field's coercion). Every definition null serves
  # null; none null merges through the element type (leaf verify or ref/submodule merge, via
  # mergeDefsResolved, with no second property pass); null beside a value is refused by name, as nixpkgs' `nullOr` refuses it.
  nullOr =
    let
      emptyNull = {
        value = null;
      };
      # The head judgement, worded, and whether it refuses, with no word built (`union.refusesWhole`).
      nullJudged =
        self: loc: defs:
        let
          nulls = length (filter (d: d.value == null) defs);
        in
        if nulls == length defs then
          null
        else if nulls != 0 then
          "`nullOr' takes null beside a value (${
            concatStringsSep ", " (map (d: toString (d.file or "<def>")) defs)
          })"
        else
          interface.importedHeadJudge self.element loc defs;
      nullRefuses =
        t: loc: defs:
        let
          nulls = length (filter (d: d.value == null) defs);
        in
        if nulls == 0 then
          union.refusesWhole t.mergeDefs.headJudge.element loc defs
        else if nulls == length defs then
          null
        else
          true;
      nullOr =
        element:
        let
          # One element position, adding no step; none when every definition is null. A set holding null
          # BESIDE a value has no element to merge through, as nixpkgs' `nullOr` reports a head error for
          # it: the position's member is `null` (the fold's refusal, as `either`'s is), and it carries the
          # definitions whole so the refusal names every file.
          split =
            loc: defs:
            let
              nulls = length (filter (d: d.value == null) defs);
            in
            optional (nulls != length defs) {
              step = [ ];
              inherit loc defs;
              type = if nulls == 0 then element else null;
            };
          foldWith =
            foldE: loc: defs:
            let
              elements = split loc defs;
              e = head elements;
            in
            if elements == [ ] then
              null
            else if e.type == null then
              throw "gen-merge: option `${showOption loc}' is defined both null and not null (${
                concatStringsSep ", " (map (d: toString (d.file or "<def>")) defs)
              })"
            else
              # `loc`, not `e.loc`: the position adds no step, so the two are one value, and a select per link would
              # chain k selections under the leaf's refusal, each a max-call-depth frame on Determinate.
              foldE loc e.type e.defs;
          # The element folds the definitions as the option's passes resolved them, with no second property pass
          # (`mergeDefsResolved`): nixpkgs' `elemType.merge loc defs`. The threaded fold keeps its own.
          called = foldWith (
            if interface.owesThroughForeign element then homedFoldResolved else mergeDefsResolved
          );
        in
        defineType (
          identified "nullOr" [ element ] head [ ] {
            name = "nullOr";
            # A nullable option nobody defined IS null. Distinct from the containers only in which empty
            # value it names.
            whenEmpty = emptyNull;
            carries.element = element;
            recarry =
              c:
              nullOr (
                if isAttrs c && c ? element then c.element else throw (import ./carries-text.nix "nullOr" "element")
              );
            typeMergeRel = {
              exact = true;
              __functor = _: (elementRel "nullOr" nullOr element);
              rewrites = mkMerge: elementRelIn mkMerge null "nullOr" nullOr element;
            };
            # Pass straight through to the element, adding NO path segment. A nullable introduces no path
            # level — `nullOr (submodule …)` declares exactly what the submodule declares, at the same
            # location — which is why this differs from `attrsOf`'s `<name>` and `listOf`'s `*`. A nullable
            # declares exactly what its element declares, so it carries exactly its element's module set too.
            substructure = {
              # the step adds no segment
              forward = null;
              modules = interface.spineModules interface.importedTypeWalkFuel element;
              declares = interface.spineDeclares interface.importedTypeWalkFuel element;
              rebuild =
                m:
                nullOr (
                  if carriesSub element then
                    interface.rebuildClosed.element element ((subOf element).rebuild m)
                  else
                    element
                );
            };
            admits = v: v == null || isValid element v;
            inherit split;
            # One fold over its element's, called or threaded, and the HEAD
            # JUDGEMENT beside it: its own split's answer, so a union holding it asks
            # what this fold would do with the definitions whole. All null is taken (the fold serves
            # null), null beside a value is refused, and a set with no null is the element's to judge.
            mergeDefs = {
              __functor = _: called;
              container = "nullOr";
              threaded = ev: foldWith (mergeDefsThreaded ev);
              headJudge = {
                __functor = nullJudged;
                refuses = nullRefuses;
                inherit element;
              };
            };
          }
        );
    in
    nullOr;

  unique =
    prelude.door
      {
        name = "gen-merge.types.unique";
        required = [ "message" ];
      }
      (
        { message }:
        let
          wrap =
            element:
            let
              singleton = defs: length defs == 1;
              split =
                loc: defs:
                optional (singleton defs) {
                  step = [ ];
                  inherit loc defs;
                  type = element;
                };
              conflict =
                loc: defs:
                throw "The option `${showOption loc}' is defined multiple times while it's expected to be unique.\n${message}\nDefinition values:${(import ./definition-text.nix).values prelude defs}\nUse `genMerge.mkForce value` or `genMerge.mkDefault value` to change the priority on any of these definitions.";
              foldWith =
                fold: loc: defs:
                if singleton defs then
                  fold loc element defs
                else
                  refusingOutside "unique" (isValid element) conflict loc defs;
              called = foldWith (
                if interface.owesThroughForeign element then homedFoldResolved else mergeDefsResolved
              );
            in
            defineType (
              identified "unique" [ element ]
                (ids: {
                  inherit message;
                  element = head ids;
                })
                [ ]
                {
                  name = "unique";
                  whenEmpty = element.whenEmpty or (interface.importedEmpty element);
                  carries.element = element;
                  recarry = c: wrap (c.element or (throw (import ./carries-text.nix "unique" "element")));
                  typeMergeRel = {
                    exact = true;
                    __functor = _: elementRel "unique" wrap element;
                    rewrites = mkMerge: elementRelIn mkMerge null "unique" wrap element;
                  };
                  substructure = {
                    forward = null;
                    modules = interface.spineModules interface.importedTypeWalkFuel element;
                    declares = interface.spineDeclares interface.importedTypeWalkFuel element;
                    rebuild =
                      m:
                      uniq (
                        if carriesSub element then
                          interface.rebuildClosed.element element ((subOf element).rebuild m)
                        else
                          element
                      );
                  };
                  admits = isValid element;
                  inherit split;
                  mergeDefs = {
                    __functor = _: called;
                    container = "unique";
                    threaded = ev: foldWith (mergeDefsThreaded ev);
                  };
                }
            );
        in
        wrap
      );
  uniq = unique { message = ""; };

  # either A B — recursion-safe lazy union: merge through the member that accepts EVERY definition,
  # or refuse by name (byte-mode best-effort; the surface's only use is aspectOrFn where A's domain
  # is total).
  unions =
    let
      # `either a b`'s own relation over a partner that offers its member pair: both members merge
      # pairwise or the pair refuses. Bound at file level, not inside `either`, so it costs a gen × gen
      # pair no thunk per construction or per call.
      eitherMemberwise =
        rewrites: a: b: other:
        let
          alts = interface.importedOffered "alternatives" other;
        in
        if alts == null || !(isList alts) || length alts != 2 then
          { refused = "`either' and a partner that states no member pair"; }
        else
          let
            at =
              i: x: y:
              if rewrites == null then
                mergeElemTypes x y
              else
                rewrites.exports (rewrites.readers rewrites (t: elemAt t.priorityBand i) (
                  d:
                  let
                    mkOrder = interface.carriedAt "alternatives" d;
                  in
                  if mkOrder == null then null else elemAt mkOrder i
                )) x y;
            left = at 0 a (head alts);
            right = at 1 b (elemAt alts 1);
          in
          if left == null || right == null then
            { refused = "`either' and `either', whose members do not merge pairwise"; }
          else
            {
              merged = either left right;
              ${if rewrites == null then null else "rolesMet"} = true;
            };

      # ── A UNION'S CHOICE TRAVELS WITH THE MEMBER IT SELECTED ─────────────────────────────────
      # A union takes a definition set exactly when one of its members takes it, and folds it as that member does. So a
      # union holding a union asks once, is handed the choice made below, and folds its end member: no layer is asked
      # twice, and none between is folded. A choice is
      #   `true`, `false`     the union's own first or second member;
      #   `{ within; left; }` handed up: the union below that selected, and which of its members;
      #   `null`              no member takes them.
      # A union's `choose` names what its constructor built: its two members, the `admits` that reads them and the
      # completed `fold` over them. A record keeps those names through every `//` and every door, so what it states now
      # is held against them, and a copy that changed one is asked, and folded, as it states. (A fold's own completion
      # is no such proof: a door ties the fold it is handed, an edited one too.)

      # Does a member union still admit by its members alone? Compared by slot, so nothing is forced.
      asBuilt =
        let
          read =
            { admits, ... }:
            {
              a = admits;
            };
        in
        t: !(t ? verify) && t ? admits && ({ choose, ... }: read t == read choose) t;
      # Is its check its own, all that membership reads past the members?
      ownCheck = t: t ? check && t ? _checkWitness && t.check == t._checkWitness;
      # May its choice stand for its judgement and its fold? A check a wrapper rewrote (`addCheck`), or a judgement or
      # fold of its own, says no. Asked once `admits` said yes, where the record's check is read anyway (`isValid`). A door
      # writes a new witness, so the constructor's is compared first and a record a door re-tied never reaches the fold
      # comparison, which would walk its completion, a whole type; past it `==` ends at the folds' slots.
      stands =
        t:
        !(t ? verify)
        && ownCheck t
        && t._checkWitness == t.choose.fold.completed._checkWitness
        && t.mergeDefs == t.choose.fold;
      # The first member to admit ONE value, down every member union, as the choice of it; no head judgement is asked. A
      # copy that judges or folds for itself ends the walk; what it states is held against its constructor before a union
      # around it has answered, so an abort in a slot nothing may read is no answer here. A layer spends one call frame (`let`, never an applied
      # lambda), under the two asking `admits` spends, so a chain reaches as deep as it did (`either-chain`).
      reach =
        { left, right, ... }:
        v:
        let
          below = reach left.choose v;
        in
        if !(left ? choose.fold && asBuilt left) then
          (if isValid left v then true else reachLast right v)
        else if below == null then
          reachLast right v
        else if !(builtins.tryEval (stands left)).value then
          (if isValid left v then true else reachLast right v)
        else if builtins.isBool below then
          {
            within = left;
            left = below;
          }
        else
          below;
      reachLast =
        right: v:
        let
          below = reach right.choose v;
        in
        if !(right ? choose.fold && asBuilt right) then
          (if isValid right v then false else null)
        else if below == null then
          null
        else if !(builtins.tryEval (stands right)).value then
          (if isValid right v then false else null)
        else if builtins.isBool below then
          {
            within = right;
            left = below;
          }
        else
          below;
      # The choice of one definition: the member `reach` ends at, where it takes the definition whole. Where it refuses,
      # a later member may still take it, and the members are asked as over several.
      settleOne =
        { left, right, ... }@members:
        loc: defs:
        (
          choice:
          if
            choice != null
            &&
              refusesWhole (
                if choice == true then
                  left
                else if choice == false then
                  right
                else
                  memberOf choice
              ) loc defs == null
          then
            choice
          else
            settleMany members loc defs
        )
          (reach members (head defs).value);

      # OVER SEVERAL DEFINITIONS a union is asked of each before it is asked of them whole, so a chain holds what each
      # member said of each definition: `valid`, a lazy answer per definition, and a union's `choice` (`"itself"` where it
      # judges for itself) or whether a member's own head judgement refuses (`refuses`).
      #
      # `asked`: a union that refuses a set its holder then offers another member is not worded, but whether each of
      # its members refuses is still asked, a member that admits none of them included, so an abort in a member's own
      # judgement surfaces there, as nixpkgs asks a member's `headError` before anything else of it. A member that
      # states no head judgement beside its fold is asked nothing more.
      tally =
        t: loc: defs:
        if t ? choose.fold && asBuilt t then
          (
            { left, right, ... }:
            let
              a = tally left loc defs;
              b = tally right loc defs;
            in
            rec {
              inherit t a b;
              valid = builtins.genList (
                i: (elemAt a.valid i || elemAt b.valid i) && (ownCheck t || isValid t (elemAt defs i).value)
              ) (length defs);
              choice =
                if stands t then
                  settleTallied a b
                else if refusesWhole t loc defs == null then
                  "itself"
                else
                  null;
              asked =
                if (builtins.tryEval (stands t)).value then
                  builtins.seq (choice == null) (builtins.seq a.asked b.asked)
                else
                  refusesWhole t loc defs;
            }
          )
            t.choose
        else
          rec {
            inherit t;
            valid = map (d: isValid t d.value) defs;
            refuses = refusesWhole t loc defs;
            asked = if t ? mergeDefs.headJudge then refuses else null;
          };
      settleTallied =
        a: b:
        if all (v: v) a.valid && (if a ? choice then a.choice != null else a.refuses == null) then
          handed true a
        else if a ? choice && all (v: v) a.valid && builtins.seq a.asked false then
          null
        else if all (v: v) b.valid && (if b ? choice then b.choice != null else b.refuses == null) then
          handed false b
        else
          null;
      takes = m: if m ? choice then m.choice != null else m.refuses == null;
      handed =
        own: m:
        if !(m ? choice) || m.choice == "itself" then
          own
        else if builtins.isBool m.choice then
          {
            within = m.t;
            left = m.choice;
          }
        else
          m.choice;
      # The same choice over several definitions: a member union is tallied, any other is asked in place.
      settleMany =
        { left, right, ... }:
        loc: defs:
        (
          first:
          if first != null then
            first
          else if right ? choose.fold then
            (m: if all (v: v) m.valid && takes m then handed false m else null) (tally right loc defs)
          else if all (d: isValid right d.value) defs && refusesWhole right loc defs == null then
            false
          else
            null
        )
          (
            # one layer deep, asking in place costs less than holding the answers
            if left ? choose.fold && !(left.choose.left ? choose.fold) then
              (if all (d: isValid left d.value) defs then settleWhole true left loc defs else null)
            else if left ? choose.fold then
              (
                m:
                if !(all (v: v) m.valid) then
                  null
                else if takes m then
                  handed true m
                else
                  builtins.seq m.asked null
              )
                (tally left loc defs)
            else if all (d: isValid left d.value) defs && refusesWhole left loc defs == null then
              true
            else
              null
          );

      # Where the walk starts: a union asks a member union for membership first, so one that admits nothing costs what
      # asking it does. `settleFirst` and `settleWhole`: what `t`, which admits every definition, says of them whole,
      # the first going on to the second member; `settleLast`: the second member's answer.
      settleLast =
        right: loc: defs:
        if all (d: isValid right d.value) defs then settleWhole false right loc defs else null;
      settleFirst =
        t: right: loc: defs:
        if t ? choose.fold && stands t then
          (
            below:
            if below == null then
              builtins.seq (tally t loc defs).asked (settleLast right loc defs)
            else if builtins.isBool below then
              {
                within = t;
                left = below;
              }
            else
              below
          )
            ((if builtins.tail defs == [ ] then settleOne else settleMany) t.choose loc defs)
        else if refusesWhole t loc defs == null then
          true
        else
          settleLast right loc defs;
      settleWhole =
        own: t: loc: defs:
        if t ? choose.fold && stands t then
          (
            below:
            if builtins.isBool below then
              {
                within = t;
                left = below;
              }
            else if own && below == null then
              builtins.seq (tally t loc defs).asked null
            else
              below
          )
            ((if builtins.tail defs == [ ] then settleOne else settleMany) t.choose loc defs)
        else if refusesWhole t loc defs == null then
          own
        else
          null;

      # The called fold of a union's members, which homes them where either owes a foreign fold its verify.
      resolvedBy =
        a: b:
        if interface.owesThroughForeign a || interface.owesThroughForeign b then
          homedFoldResolved
        else
          mergeDefsResolved;
      # The member a union takes at its own step (`split`, the key walk): `choose`, applied.
      chosen =
        a: b: loc: defs:
        if defs != [ ] && all (d: isValid a d.value) defs && refusesWhole a loc defs == null then
          a
        else if defs == [ ] || all (d: isValid b d.value) defs && refusesWhole b loc defs == null then
          b
        else
          null;
      applied = self: chosen self.left self.right;

      # Why neither member takes the definitions, member by member: the head judgement a union
      # publishes when it refuses, and the text its own fold throws. A member publishing a head
      # judgement that refuses answers with the judgement's own text, so the refusal descends
      # through every nested union to the LEAF members and the definitions each could not take; no
      # list is empty, since a member rejecting nothing whose judgement takes the set would have
      # been chosen. Between them the leaves name every member and every definition the author has
      # to reconcile, which is more than the one pair the interpreter would have collided on. A
      # foreign member's own `headError` is read last, after the definitions it rejects one by one.
      # Built only for a refusal, so a union that is never refused pays nothing for it. A member union whose choice
      # stands is known to refuse, over one definition, so its members say why at once; over several, one tally holds
      # what each said. A copy's check may be one nothing has read yet, so an abort in it is no answer here.
      refusal =
        let
          why =
            t: judged: rejects:
            if t ? mergeDefs.headJudge && judged != null then
              judged
            else if rejects != [ ] then
              "`${nameOf t}' rejects ${concatStringsSep ", " (map (d: toString (d.file or "<def>")) rejects)}"
            else
              "`${nameOf t}' refuses them whole: ${judged}";
          one =
            t: loc: defs:
            if t ? choose.fold && asBuilt t && (builtins.tryEval (stands t)).value then
              "${one t.choose.left loc defs}; ${one t.choose.right loc defs}"
            else
              why t (interface.importedHeadJudge t loc defs) (filter (d: !(isValid t d.value)) defs);
          many =
            loc: defs: m:
            why m.t
              (
                if !(m ? choice) then
                  interface.importedHeadJudge m.t loc defs
                else if !(builtins.tryEval (stands m.t)).value then
                  interface.importedHeadJudge m.t loc defs
                else if takes m then
                  null
                else
                  "${many loc defs m.a}; ${many loc defs m.b}"
              )
              (
                builtins.concatLists (
                  builtins.genList (i: if elemAt m.valid i then [ ] else [ (elemAt defs i) ]) (length defs)
                )
              );
        in
        a: b: loc: defs:
        if builtins.tail defs == [ ] then
          "${one a loc defs}; ${one b loc defs}"
        else
          "${many loc defs (tally a loc defs)}; ${many loc defs (tally b loc defs)}";
      refused =
        a: b: loc: defs:
        throw "gen-merge: option `${showOption loc}' has definitions no single `either' member accepts (${refusal a b loc defs})";
      # WHETHER a type's head judgement refuses the set, read to the judgement's head and no further: its text is a
      # second question, and an abort in it is not an abort in the judgement (`interface.importedHeadJudge` answers
      # both at once). A judgement a constructor publishes as a record says so itself (`mergeDefs.headJudge.refuses`);
      # one a record states as a bare function is its text or `null`, and answers as it is. `null` is "it takes them", anything
      # else "it refuses". It is bound here, not at the
      # boundary, because the engine is built once per mounted foreign option and most of those meet no union.
      refusesWhole =
        t:
        if
          t ? verify && (!(t ? typeMergeRel || t ? __typeSelf) || t ? carries)
          || t ? carries && (t.mergeDefs.container or null) == "unique" && t ? carries.element
        then
          loc: defs:
          if t ? mergeDefs.headJudge && stated t loc defs != null then
            true
          else
            interface.importedHeadJudge t loc defs
        else if t ? mergeDefs.headJudge then
          stated t
        else if !(t ? typeMergeRel) && t ? merge.v2 then
          # a v2 answer is read through the closed pattern nixpkgs reads it by, as the boundary reads one
          loc: defs:
          (
            {
              headError,
              value,
              valueMeta,
            }:
            if headError == null then null else true
          )
            (t.merge.v2 { inherit loc defs; })
        else
          _: _: null;
      stated =
        t:
        if t ? mergeDefs.headJudge.refuses then
          t.mergeDefs.headJudge.refuses t
        else if ownJudgement t then
          refuses t
        else
          t.mergeDefs.headJudge;
      # Whether a union's head judgement refuses, its members' judgements asked and no word built, for a record whose
      # judgement is still its constructor's, whatever else of it a copy rewrote (`ownJudgement`).
      ownJudgement =
        let
          read =
            { headJudge, ... }:
            {
              h = headJudge;
            };
        in
        t:
        t ? choose.fold
        && (
          t ? _checkWitness
          && t._checkWitness == t.choose.fold.completed._checkWitness
          && t.mergeDefs == t.choose.fold
          || read t.mergeDefs == read t.choose.fold
        );
      refuses =
        { choose, ... }:
        loc: defs:
        if choose.judgeAt loc defs != null then
          null
        else
          builtins.seq (tally choose.left loc defs).asked (
            builtins.seq (tally choose.right loc defs).asked true
          );
      # A choice handed up, as the member it ends at.
      memberOf = choice: if choice.left then choice.within.choose.left else choice.within.choose.right;
      # The member a union's fold ends at, past every member union whose choice stands (the key walk). Any other union
      # answers its own step.
      ending =
        let
          named =
            t: choice:
            if choice == null then
              null
            else if builtins.isBool choice then
              (if choice then t.choose.left else t.choose.right)
            else
              memberOf choice;
        in
        t: loc: defs:
        if !(t ? choose.fold && defs != [ ]) then
          t.choose loc defs
        else if
          all (d: isValid t.choose.left d.value) defs
          && (
            (t.choose.left ? choose && (t.choose.left.check or null) == (t.choose.left._checkWitness or false))
            || refusesWhole t.choose.left loc defs == null
          )
        then
          (
            if
              !(t.choose.left ? choose && (t.choose.left.check or null) == (t.choose.left._checkWitness or false))
            then
              t.choose.left
            else
              named t (settleFirst t.choose.left t.choose.right loc defs)
          )
        else if
          all (d: isValid t.choose.right d.value) defs
          && (
            (
              t.choose.right ? choose && (t.choose.right.check or null) == (t.choose.right._checkWitness or false)
            )
            || refusesWhole t.choose.right loc defs == null
          )
        then
          (
            if
              !(
                t.choose.right ? choose && (t.choose.right.check or null) == (t.choose.right._checkWitness or false)
              )
            then
              t.choose.right
            else
              named t (settleWhole false t.choose.right loc defs)
          )
        else
          null;
      build =
        # `role`: `null`, or the selector the rehome producer alone supplies (`union.rebuild`)
        role: a: b:
        let
          members = [
            a
            b
          ];
          # THE MEMBER CHOICE, stated ONCE: the member that accepts every
          # definition, `null` when neither does (the fold's refusal). With no definitions there is
          # nothing to place and nothing to refuse, and the member decides only which empty value the
          # fold goes on to ask for.
          #
          # A member accepts when every definition passes its `isValid` and its HEAD JUDGEMENT takes
          # them whole (`interface.importedHeadJudge`), as nixpkgs' `either` takes `t1` only when `t1`'s
          # whole merge reports no `headError`. Asked pointwise only, `either a b` admits `{ 1, "s" }`
          # over `int` and `str` and is chosen, then refuses inside, and a later member that takes the
          # set whole is never asked. `oneOf` folds LEFT, so every `oneOf` of three or more members has
          # such a member first. The judgement is the member's own published answer (`either`'s and
          # `nullOr`'s `mergeDefs.headJudge`, which a derivation and a refinement carry with the fold),
          # or a foreign member's own `merge.v2` `headError`, so no constructor is recognised by name.
          # The pointwise conjunct stays for a refined member (nixpkgs' `addCheck`
          # keeps the record's fold), whose `headError` is its base's or else the added check's.
          # A member that is itself a union hands its choice up (`settleWhole`); the rule is written out here for members
          # that are none, so a flat union calls nothing. A failed child still forces its original located diagnostic before right.
          judgeAt =
            loc: defs:
            if defs == [ ] then
              false
            else if
              all (d: isValid a d.value) defs
              && (
                a ? choose && (a.check or null) == (a._checkWitness or false) || refusesWhole a loc defs == null
              )
            then
              (
                if a ? choose && (a.check or null) == (a._checkWitness or false) then
                  settleFirst a b loc defs
                else
                  true
              )
            else if
              all (d: isValid b d.value) defs
              && (
                b ? choose && (b.check or null) == (b._checkWitness or false) || refusesWhole b loc defs == null
              )
            then
              (
                if b ? choose && (b.check or null) == (b._checkWitness or false) then
                  settleWhole false b loc defs
                else
                  false
              )
            else
              null;
          # A re-homed union is folded under its foreign record's check, so its choice stands for nothing and names nothing.
          choose =
            if role != null then
              chosen a b
            else
              {
                __functor = applied;
                left = a;
                right = b;
                inherit admits judgeAt;
                fold = self.mergeDefs;
              };
          admits = v: isValid a v || isValid b v;
          self = defineType (
            identified "either" members (ids: ids) [ ] {
              name = "either";
              # The members are carried POSITIONALLY, not as a set — `either str int` and `either int str`
              # are distinct types, and two `either`s merge iff both members merge pairwise.
              carries.alternatives = members;
              recarry =
                c:
                if isAttrs c && c ? alternatives && isList c.alternatives && length c.alternatives == 2 then
                  either (head c.alternatives) (elemAt c.alternatives 1)
                else
                  throw (import ./carries-text.nix "either" "alternatives");
              # ★ ONE CARVE-OUT, against a RAW FOREIGN partner (nixpkgs' `either`, whose relation is in its
              # `typeMerge` and not its functor): the partner rebuilt from its published functor decides
              # (`interface.joinInRebuiltPartner`), as `elementRel`'s carve-out does for a container. The
              # test for a gen partner sits here, so a gen × gen pair builds nothing for it.
              typeMergeRel = {
                exact = true;
                __functor =
                  _:
                  (
                    other:
                    if !(isAttrs other) || (keyOf other) != "either" then
                      { refused = "`either' and `${nameOf other}'"; }
                    else if other ? carries then
                      eitherMemberwise null a b other
                    else
                      let
                        foreignJoin = interface.joinInRebuiltPartner {
                          role = "alternatives";
                          self = either a b;
                        } other;
                      in
                      if foreignJoin != null then
                        {
                          merged = foreignJoin;
                          meets = true;
                        }
                      else
                        eitherMemberwise null a b other
                  );
                # a fold step owing a debt (`elementRelIn`'s `rewrites`): a gen partner's members are met with the debt there
                # (asked only of a gen partner, `lib/modules.nix` `relationMergeWithin`)
                rewrites =
                  mkMerge: other:
                  if keyOf other != "either" then
                    { refused = "`either' and `${nameOf other}'"; }
                  else
                    eitherMemberwise mkMerge a b other;
              };
              substructure = {
                # A union's members introduce no path level, so it declares nothing of its own — stated
                # rather than inherited, because the pair lives in `carries` and this does not read it.
                declares = _prefix: { };
                modules = null;
                rebuild = _m: null;
              };
              inherit admits;
              # A UNION'S FOLD IS TOTAL: every definition is merged through a member that accepts it, or the
              # merge refuses by name. Choosing the member from the FIRST definition's shape and then merging
              # ALL of them through it hands a definition that member cannot consume straight to the
              # interpreter, which answers with a raw type error naming neither the option nor the file that
              # wrote the definition — and that abort escapes `tryEval`, so no caller can turn it into a
              # diagnostic either. The predicate is the members' own, the same one `admits` above is the
              # disjunction of; what is resolved ONCE over the whole definition set, rather than per
              # definition against a member already chosen, is WHICH member — and that leaves no branch that
              # can hand on a definition its member rejects. Nothing is filtered: a set no member takes whole
              # has no merge to perform, and the refusal is the answer. A homogeneous set is unchanged — the
              # member selected from its first definition is the member that accepts them all.
              #
              # THE MEMBERS' ANSWERS ARE THIS RULE'S PRECONDITION, which is why the structural types above
              # state their domains: a member that accepts every definition by default would be picked for a
              # set it cannot merge and the refusal could never fire. A member that genuinely accepts
              # anything (`raw`, `anything`, and a consumer type declaring so on purpose) still does, and is
              # still chosen first.
              inherit choose;
              split = loc: defs: [
                {
                  step = [ ];
                  inherit loc defs;
                  type = choose loc defs;
                }
              ];
              mergeDefs = {
                __functor =
                  (
                    called: _: loc: defs:
                    (
                      choice:
                      if choice == true then
                        called loc a defs
                      else if choice == false then
                        called loc b defs
                      else if !(isAttrs choice) then
                        refused a b loc defs
                      # the end member, folded as the union that selected it folds it
                      else
                        resolvedBy choice.within.choose.left choice.within.choose.right loc (memberOf choice) defs
                    )
                      (judgeAt loc defs)
                  )
                    (resolvedBy a b);
                threaded =
                  ev: loc: defs:
                  if role != null && role true then
                    if defs == [ ] then
                      mergeDefsThreaded ev loc b defs
                    else if builtins.tail defs == [ ] && !(a ? verify) then
                      (
                        m:
                        if isAttrs m then
                          if
                            ev.under or false
                            || (ev.exactAt or null) != null
                            || (head defs).value ? _type
                            || (head defs) ? priority
                            || a.check ? __verifyProjection
                            || (
                              a ? _checkWitness
                              && !(a.check.isV2MergeCoherent or false)
                              && !(interface.rebuildsRecord a)
                              && (a.merge or { }) ? v2
                            )
                          then
                            mergeDefsThreaded ev loc a defs
                          else
                            mergeDefsThreaded ev loc m defs
                        else if isValid b (head defs).value && refusesWhole b loc defs == null then
                          mergeDefsThreaded ev loc b defs
                        else
                          refused a b loc defs
                      )
                        (
                          let
                            v = (head defs).value;
                          in
                          if isValid (head a.carries.alternatives) v then
                            let
                              x = head a.carries.alternatives;
                            in
                            if !(x ? verify || x ? admits || x ? check) && interface.typeDefect x != null then
                              x
                            else if
                              a ? _checkWitness
                              && a ? check
                              && a.check != a._checkWitness
                              && !(
                                x ? mergeDefs.headJudge
                                && (x ? carries.alternatives || (x.mergeDefs.container or null) == "nullOr" && x ? carries.element)
                                && builtins.isString (union.checkedMembership x v)
                              )
                              && !(a.check v)
                            then
                              false
                            else if refusesWhole x loc defs == null then
                              x
                            else if isValid (elemAt a.carries.alternatives 1) v then
                              let
                                y = elemAt a.carries.alternatives 1;
                              in
                              if !(y ? verify || y ? admits || y ? check) && interface.typeDefect y != null then
                                y
                              else if refusesWhole y loc defs == null then
                                y
                              else
                                false
                            else
                              false
                          else if isValid (elemAt a.carries.alternatives 1) v then
                            let
                              y = elemAt a.carries.alternatives 1;
                            in
                            if !(y ? verify || y ? admits || y ? check) && interface.typeDefect y != null then
                              y
                            else if
                              a ? _checkWitness
                              && a ? check
                              && a.check != a._checkWitness
                              && !(
                                y ? mergeDefs.headJudge
                                && (y ? carries.alternatives || (y.mergeDefs.container or null) == "nullOr" && y ? carries.element)
                                && builtins.isString (union.checkedMembership y v)
                              )
                              && !(a.check v)
                            then
                              false
                            else if refusesWhole y loc defs == null then
                              y
                            else
                              false
                          else
                            false
                        )
                    else
                      let
                        # Only the successful left head and its immediately following
                        # split share this thunk. Addressed and property passes can change
                        # the request, so they must dispatch through the original child.
                        member = a.choose loc defs;
                        # membership before the child's choice: a child that admits less is asked no judgement
                        result = if all (d: isValid a d.value) defs && member != null then true else judgeAt loc defs;
                      in
                      if result == null then
                        refused a b loc defs
                      else if result != true then
                        mergeDefsThreaded ev loc b defs
                      else if
                        member == null
                        || ev.under or false
                        || (ev.exactAt or null) != null
                        || !(all (d: !(d.value ? _type) && !(d ? priority)) defs)
                        || a.check ? __verifyProjection
                        || (
                          a ? _checkWitness
                          && !(a.check.isV2MergeCoherent or false)
                          && !(interface.rebuildsRecord a)
                          && (a.merge or { }) ? v2
                        )
                      then
                        mergeDefsThreaded ev loc a defs
                      else
                        mergeDefsThreaded ev loc member defs
                  else
                    (
                      choice:
                      if choice == true then
                        mergeDefsThreaded ev loc a defs
                      else if choice == false then
                        mergeDefsThreaded ev loc b defs
                      else if !(isAttrs choice) then
                        refused a b loc defs
                      # A union between is no node of its own: one that is a container makes every union holding it one
                      # (`modules.nix` `containerAt`), and this fold is past that reading at this position. A definition
                      # still carrying a property takes the passes at every step, so it goes through the member itself.
                      else if all (d: !(d.value ? _type) && !(d ? priority)) defs then
                        mergeDefsThreaded ev loc (memberOf choice) defs
                      else
                        mergeDefsThreaded ev loc (choose loc defs) defs
                    )
                      (judgeAt loc defs);
                headJudge = loc: defs: if judgeAt loc defs == null then refusal a b loc defs else null;
              };
            }
          );
        in
        self;
    in
    {
      inherit build ending refusesWhole;
    };

  either = unions.build null;

  # raw — opaque single value; it brings no fold of its own, so the engine's leaf fold (one winner,
  # or equal winners) is what folds it, and the boundary publishes that same fold outward.
  raw = defineType {
    name = "raw";
  };

  # A library constant is completed once, so the record its fold was completed with is the constant itself:
  # `anything`, `unspecified`, `attrs`, `deferredModule` and `optionType` each publish their fold as a record
  # stating it (`mergeDefs.completed`), the witness a door and the engine read a `//` copy's `admits` against.
  # `anything` and `unspecified` fold totally and state no `admits`, so a copy stating one departs.
  anything =
    let
      # anything — recursive value merge (lists concat, attrsets per-key recurse, else the ENGINE'S LEAF
      # FOLD; an attrset carrying `__mint` is carried whole by that same fold). Used by non-strict instance
      # freeform + niche raw-ish spots. Its attrset arm is nixpkgs' `(attrsOf anything).merge`: each key's
      # definitions take the engine's own spine, so a property marker at a nested key is discharged there,
      # and the key set is strict. It is not the full nixpkgs `types.anything`
      # module-composition of function values.
      #
      # ★★★ THE NON-STRUCTURAL ARM IS `mergeLeaf`, NOT A SELECTION. It used to be `prelude.last vals`:
      # two UNEQUAL equal-priority definitions returned one of them and destroyed the other with no
      # diagnostic on any channel, where nixpkgs' `anything.merge` reaches `mergeEqualOption` and THROWS
      # (measured at the pinned rev: `"x"`/`"y"` returns a value here and refuses there). This is the
      # value-plane twin of the freeform selection since removed one file over, and the same
      # argument settles it — except that "merge" DEGENERATES on two scalars: equal ones merge to that
      # value, unequal ones have nothing to merge, so the arm collapses exactly onto `mergeEqualOption`'s
      # own semantics. That relation already lives in this engine as `mergeLeaf` — it is what `raw` folds
      # by, and what every no-`.merge` leaf folds by — so the arm CONSULTS it rather than restating it,
      # and the two neighbouring answers to one question cannot drift apart.
      #
      # `loc` and `file` are therefore threaded through the recursion where the old fold dropped both at
      # the door. A refusal names the FULL path — `mergeLeaf` reports through `showOption loc` — so a
      # conflict under a nested key names that key rather than the option root, which is the same
      # `loc ++ [ k ]` descent nixpkgs' `(attrsOf anything).merge` makes.
      mergeAnythingDefs =
        let
          inherit (core) mergeLeaf;
          # nixpkgs' `anything.merge` refuses definitions whose `getType` differs (`commonType`). Under Nix's `==` the
          # only differing pair the leaf fold below would serve is an int beside a float, so that is the pair checked.
          mergeAnythingDefs =
            loc: defs:
            if defs == [ ] then
              throw "gen-merge: anything: no definitions"
            else if all (d: isList d.value) defs then
              concatLists (map (d: d.value) defs)
            else if all (d: isAttrs d.value) defs then
              # ★★ A VALUE CARRYING `__mint` IS CARRIED WHOLE, NEVER REBUILT. `__mint` is the one mark a
              # substrate constructor writes (ADR-0016 ruling 5): the value is a CONSTRUCTION, and its identity
              # is either a digest or a decision over the reified value itself under `==` (ADR-0034). The
              # rebuild below keeps the first and destroys the second — `listToAttrs` lands every closure in a
              # fresh Value cell, and upstream Nix and Determinate equate a function only by that cell while
              # Lix compares the forced object — so a rebuilt construction stopped equalling itself on two
              # evaluators of three. When EVERY definition carries the mark this arm is exactly `raw`'s fold,
              # and it CONSULTS `mergeLeaf` rather than restating it: one definition is carried as it is,
              # several are carried if they are all `==` to the first and refused by name at `loc` otherwise.
              # A mixed list (some marked, some plain) still takes the rebuild. The head is tested first so a
              # plain value pays one attribute test per attrset node; every definition is already forced to
              # WHNF by the arm above, so `? __mint` forces nothing new. Reading the mark decides the merge
              # SHAPE of an untyped slot, never an identity regime, which stays the constructor's.
              #
              # ★ THE FOLD'S STATED COSTS, which are `mergeLeaf`'s own and not this arm's invention:
              #   · TWINS ARE REFUSED. Two INDEPENDENT constructions of one identity (one digest, distinct
              #     closures) are `==`-unequal, so defined twice they refuse the whole value where the
              #     rebuild gave one. Two definitions of ONE value still fold to it. Since gen-merge's own
              #     composites carry `__mint`, this reaches them too: two constructions of
              #     `listOf int` defined in one slot are refused by name, where the rebuild admitted them.
              #   · A hand-written `__mint` on a freshly built CYCLIC value, defined twice, sends `==` round
              #     the cycle and overflows the stack uncatchably — the residue `mergeLeaf` already states for
              #     a leaf, extended here to whole attrsets.
              #   · Values carrying NO `__mint` are still rebuilt, so their compared limbs still do not survive
              #     transport (a nixpkgs composite, an `mkOptionType` record, or `{ f = g; }`).
              if (head defs).value ? __mint && all (d: d.value ? __mint) defs then
                mergeLeaf loc defs
              else
                let
                  byKey = defsByKey defs;
                in
                listToAttrs (
                  concatMap (
                    k:
                    let
                      ds = byKey.${k};
                    in
                    # A key some definition marks (`mkIf`, `mkMerge`, `mkOverride`, `mkOrder`) takes the
                    # engine's spine (discharge, then `filterOverrides`, then `sortProperties`) before the fold
                    # recurses, and it is kept only if a definition survives discharge: nixpkgs'
                    # `(attrsOf anything).merge`, whose key set forces every definition to WHNF. A key no
                    # definition marks recurses directly, because the spine is the identity on it; that
                    # restates `attrsOf`'s split rather than reading it, and the reason is measured:
                    # read through `attrsOf anything` the fold cost 334 thunks per key
                    # against nixpkgs' 270, and this arm costs 102.
                    if builtins.any (d: d.value ? _type) ds then
                      optional (isDefinedBy ds) {
                        name = k;
                        value = mergeDefs (loc ++ [ k ]) anything ds;
                      }
                    else
                      [
                        {
                          name = k;
                          value = mergeAnythingDefs (loc ++ [ k ]) ds;
                        }
                      ]
                  ) (attrNames byKey)
                )
            else if
              length defs != 1
              && (
                if builtins.isInt (head defs).value then
                  !all (d: builtins.isInt d.value) defs
                else
                  builtins.isFloat (head defs).value && !all (d: builtins.isFloat d.value) defs
              )
            then
              throw "gen-merge: the option `${showOption loc}' has conflicting option types: ${
                builtins.concatStringsSep ", " (
                  map (
                    d:
                    if isAttrs d.value && (d.value ? outPath || d.value ? __toString) then
                      "stringCoercibleSet"
                    else
                      builtins.typeOf d.value
                  ) defs
                )
              }"
            else
              mergeLeaf loc defs;
        in
        mergeAnythingDefs;
    in
    defineType {
      name = "anything";
      mergeDefs = {
        __functor = _: mergeAnythingDefs;
        completed = anything;
      };
    };

  # unspecified — the type a declaration stating none has (nixpkgs' `fixupOptionType`). It admits
  # anything and folds as the engine folds an untyped option (`mergeUntyped`), one definition being
  # its own value.
  unspecified =
    let
      inherit (core) mergeUntyped;
    in
    defineType {
      name = "unspecified";
      mergeDefs = {
        __functor =
          _: loc: defs:
          if length defs == 1 then (head defs).value else mergeUntyped loc defs;
        completed = unspecified;
      };
    };

  # optionType — a type whose values are types, gen's own records or foreign ones (`_module.freeformType`
  # is `nullOr optionType`). It folds through the declaration type-merge (`mergeTypeDefs`).
  optionType =
    let
      inherit (core) mergeTypeDefs;
    in
    let
      admits = v: isAttrs v && (interface.isOptionType v || v ? typeMergeRel);
      fold = refusingOutside "optionType" admits (
        loc: defs:
        # a type's merge is handed its definitions last module first; the fold reads them authored
        mergeTypeDefs "the option `${showOption loc}'" (
          prelude.genList (i: elemAt defs (length defs - 1 - i)) (length defs)
        )
      );
    in
    defineType {
      name = "optionType";
      inherit admits;
      mergeDefs = {
        __functor = _: fold;
        completed = optionType;
      };
    };

  # ── THE WHOLE-VALUE JUDGEMENT ──────────────────────────────────────────────────
  verifyValue =
    let
      # `verifyValue type value` is `null` when gen's fold of the one definition `value` at `type`, read to
      # the type's depth, serves it, and otherwise a string naming the failing position and why: gen-types'
      # `verify` contract over a whole value. It is not `check`, which stays nixpkgs' shallow per-definition
      # predicate (ADR-0039), and no type states it, so no record carries a copy (`verify` on a composite
      # would deepen its exported `check`).
      #
      # At EVERY position the head step is the fold's own choice predicate, `either`'s `accepts`: each
      # definition's `isValid`, then the set's head judgement (`interface.importedHeadJudge`, which reads a
      # union's `headJudge`, a refinement's `verify` on the merged value and a foreign record's `merge.v2`
      # `headError`). So this judgement and the union's member choice are one notion of "takes these
      # definitions here". Below the head it descends through the positions the fold reads: a container's
      # `split` (the definitions it hands each element, `null` where no member takes them) and a nesting
      # type's tree, evaluated once through the export bridge's child as a foreign engine's fold evaluates
      # it, whose declared options and freeform definitions are then judged in turn. The descent is parallel
      # to the fold's, as `mergeDefs`' two spines are (lib/modules.nix), and lawful only because cells gate
      # it: `ci/tests/verify-value.nix` pins `null` exactly where the fold serves, cell by cell.
      #
      # It reads one thing the fold may not: an element whose type states a `check` or a `verify` is read to its
      # head by that question, also under `lazyAttrsOf`. The README lists where the two answers differ.
      #
      # A record publishing no positions is judged by its head, then through its own fold where it has one, or
      # where several surviving definitions must agree; one stating no `check` or `verify` judges nothing of a single
      # definition, which is not read. A gen one is read to the head of its value; a FOREIGN one
      # (no gen relation) as deep as its value goes: nixpkgs throws a refusal below its head (its `headError` is
      # shallow and its v1 `check` per definition). A fold's throw propagates, as it does from an option, and
      # never reads as `null`. A payload the fold forces throws its own error; the README lists what is left
      # unread and what is read that an option would not.
      judgeAt =
        let
          # The judgement over the definitions the fold reads. Each binding is reached only on the arm that reads
          # it, so a position that takes its definitions pays for no refusal text.
          judgeSettled =
            let
              refusalAt = loc: reason: "`${if loc == [ ] then "<value>" else showOption loc}': ${reason}";
              # Why one definition is outside the type: the domain the fold's door refuses with, else the leaf's own
              # `verify` text, else the foreign `check` that said no.
              outsideOf =
                type: d:
                let
                  e = if type ? verify then type.verify d.value else null;
                in
                if type ? admits && !(type.admits d.value) then
                  "`${nameOf type}' cannot consume a ${builtins.typeOf d.value} (${toString (d.file or "<def>")})"
                else if e != null then
                  e
                else
                  "is not of type `${
                    if builtins.isString (type.description or null) then type.description else nameOf type
                  }' (${toString (d.file or "<def>")})";
              # A nesting type's tree at `loc` over `defs`, evaluated once: a definition no option owns is refused
              # where the tree refuses it, then each declared option is judged at the definitions its fold read, and
              # the freeform definitions at the freeform type.
              judgeTree =
                type: loc: defs:
                let
                  ev = interface.bridge.child {
                    verify = true;
                    position = [ ];
                    inherit (type) nests;
                    inherit loc defs;
                  };
                  od = ev.optionDefs;
                  options =
                    os: ds: path:
                    concatMap (
                      k:
                      if k == "_module" then
                        [ ]
                      else if core.isOptLeaf os.${k} then
                        [ (judgeAt os.${k}.type (loc ++ path ++ [ k ]) (ds.${k} or [ ])) ]
                      else if isAttrs os.${k} then
                        options os.${k} (ds.${k} or { }) (path ++ [ k ])
                      else
                        [ ]
                    ) (attrNames os);
                in
                if ev.undeclared != [ ] then
                  refusalAt (head ev.undeclared).path "the option does not exist"
                else
                  firstRefusal (
                    options od.allOptions od.defs [ ]
                    ++ optional (od.freeform != null && od.realized.unmatched != [ ]) (
                      judgeAt od.freeform loc (core.coalesceUnmatched false (length od.topDefs) od.realized.unmatched)
                    )
                  );
              # The first refusal of a list of answers, forcing none after it.
              firstRefusal = foldl' (found: r: if found != null then found else r) null;
              # A foreign fold's value read as deep as it goes, stopping at a derivation, whose attributes are its
              # build and no type position.
              forcedThrough =
                v:
                if isAttrs v && (v.type or null) != "derivation" then
                  foldl' (acc: k: builtins.seq (forcedThrough v.${k}) acc) v (attrNames v)
                else if isList v then
                  foldl' (acc: x: builtins.seq (forcedThrough x) acc) v v
                else
                  v;
              # nixpkgs' submodule takes its `name` from the last step of its position, so the value itself is given
              # one. A refusal is read again at the bare position, which its text names relative to the value.
              judged =
                loc: at: if loc == [ ] && (builtins.tryEval (at [ "<value>" ])).success then null else at loc;
              judgeSettled =
                type: loc: defs:
                if defs == [ ] then
                  if !(core.hasEmptyValue type) then
                    refusalAt loc "is used but not defined"
                  else if type ? nests then
                    judgeTree type loc [ ]
                  else
                    null
                else if !(all (d: isValid type d.value) defs) then
                  refusalAt loc (outsideOf type (head (filter (d: !(isValid type d.value)) defs)))
                else if interface.importedHeadJudge type loc defs != null then
                  refusalAt loc (interface.importedHeadJudge type loc defs)
                else if type ? split then
                  firstRefusal (
                    map (
                      e:
                      if e.type == null then
                        refusalAt loc "no member takes the definitions"
                      else
                        judgeAt e.type e.loc e.defs
                    ) (type.split loc defs)
                  )
                else if type ? nests then
                  judgeTree type loc defs
                else if !(type ? typeMergeRel) then
                  judged loc (loc: builtins.seq (forcedThrough (mergeDefs loc type defs)) null)
                # gen's own fold is run at a position it can read, once: its text may be built from that position.
                else if type ? mergeDefs || length defs > 1 then
                  builtins.seq (mergeDefs (if loc == [ ] then [ "<value>" ] else loc) type defs) null
                else
                  null;
            in
            judgeSettled;
          judgeAt =
            type: loc: rawDefs:
            # a gen type judging nothing of one definition (`raw`, `anything`, `unspecified`) reads none of it, so
            # its payload is not forced here, where the passes would force it to WHNF
            if
              length rawDefs == 1
              && type ? typeMergeRel
              && !(type ? admits || type ? verify || type ? split || type ? nests || type ? mergeDefs.headJudge)
              && !(type ? _checkWitness && type ? check && type.check != type._checkWitness)
            then
              null
            else
              judgeSettled type loc (core.settledDefs rawDefs);
        in
        judgeAt;
      verifyValue =
        type: value:
        judgeAt type
          [ ]
          [
            {
              file = "<value>";
              inherit value;
            }
          ];
    in
    verifyValue;
in
{
  # oneOf [t1 t2 …] — n-ary either, nested to the LEFT as nixpkgs' `foldl' either` nests it, so
  # `oneOf [ a b c ]` IS `either (either a b) c`: its `nestedTypes`, its docs phrase and its merge
  # with a nixpkgs `oneOf` are nixpkgs'. Members are still tried first to last.
  oneOf =
    let
      inherit (prelude) tail;
      oneOf =
        ts:
        if ts == [ ] then throw "gen-merge: oneOf: empty type list" else foldl' either (head ts) (tail ts);
    in
    oneOf;

  inherit
    mkOption
    # The two halves of a type's construction, published in `types` (not at the top level):
    # `mkType` is the gen record alone (what the boundary is handed, and what a C-2 reading is taken
    # on), `defineType` is that record expressed in the foreign protocol as well (what every
    # constructor above builds, and the library's single crossing site).
    mkType
    defineEmbedded
    mkTypeIn
    subFormals
    # A type derived from a completed one, re-completed rather than overridden. Also
    # published at the library's top level, as the same value.
    deriveType
    submodule
    listOf
    attrs
    attrsOf
    lazyAttrsOf
    collectionOf
    partialAttrsOf
    deferredModule
    nullOr
    unique
    uniq
    either
    raw
    anything
    unspecified
    optionType
    # The submodule constructor with its fold and its constructor stated, for lib/default.nix's
    # `partialSubmodule`. Not a type, so not in `types`.
    mkSubmodule
    # The whole-value judgement, published at the library's top level. Not a type, so not in `types`.
    verifyValue
    # The private union operations for the boundary folds.
    union
    ;
  # The published door: a caller's record enters here, so a `//` copy of a completed record is read as
  # the copy it is (`interface.keepStamp`), as the raw record holds its witnesses.
  # A record in the foreign protocol that states no relation, or no check witness, was not completed here
  # (every completion states both: the export refuses a record without a relation, and publishes the witness
  # beside the `check` it derives), so it is the foreign engine's record, not this crossing's to complete: it
  # is returned as itself, and the engine imports it where it is declared, as it imports every foreign record.
  # Completing it would publish a `check` derived from a gen datum it does not state, over its own;
  # a relation alone is no such datum, since a caller's record can borrow gen's relation over
  # its own `check`, and the witness is the field that says which `check` is gen's. A `//`
  # copy of a completed record states both, whichever side of it the record is. The two are tested first, so
  # a completed record pays two attribute tests and nothing more, and `_type` before the call, so a gen
  # descriptor (which states a relation and no witness) pays no call. A foreign record comes back closed under
  # its own rebuilds (`interface.rebuildClosed`): its `substSubModules` and `typeMerge` answer with its checks
  # carried, so a nixpkgs evaluation that rebuilds it keeps them; a constant constructor's own record comes
  # back as itself. A record stating no relation is stock-owned: where it states `verify` over a module set, the
  # returned record's own check states the coherence it declared (`interface.rebuildClosed.top`), so a stock
  # union reading it refuses where it refuses the record raw.
  # A `//` copy of a completed record departing only where its carrier still reads it as that completion is
  # returned as it is (`interface.carriedCopy`); its `verify` presence test is restated here so
  # a record stating none (gen-aspects' per-instance submodule copies) pays one attribute test and no call,
  # and `carriedCopy` is bound under that test, so it is asked once and a binding costs only a record stating `verify`.
  defineType =
    t:
    if !(t ? typeMergeRel && t ? _checkWitness) && t ? _type && interface.isOptionType t then
      (if t ? typeMergeRel then interface.rebuildClosed else interface.rebuildClosed.top) t
    # a descriptor not yet completed stating the foreign protocol's `check` beside gen's words is imported, as the
    # import door imports a `check` (as `admits`, its fold checked), and completed under this door's relation:
    # the export derives `check` from gen's words alone, so completing it as stated dropped it. A
    # gen-types leaf's own curried `check` beside its `verify` and completion stamp is no foreign check
    # (`interface.checksDefs`'s `verify` limb, restated inline, so a descriptor stating no `check` pays one attribute
    # test and no call); a record stating `_type` or a check witness is a completed record or its copy, which the arms
    # around this one read.
    # One carrying a v2 fold (a stock container's) is not imported whole: the import reads a `check` beside a v2 fold
    # that is not the fold's own coherent one as an ad-hoc override, and refuses it. The fold is completed as gen's own,
    # as the `verify` arm below completes one, with the stated `check` removed and the domain the import reads
    # (`interface.importedAdmits`) restated in gen's per-value word, conjoined with a stated `verify`, as `deriveTypeCore`
    # re-imports a record without its `verify` overlay and restates the overlay on it. Inline, as
    # every arm here is: a named helper is a binding every evaluation of the library pays for.
    else if t ? check && !(t ? _type) && !(t ? _checkWitness) && !(t ? verify && t ? __typeSelf) then
      if (t.merge or { }) ? v2 then
        (
          d:
          (c: if c != null then c else interface.rebuildClosed.door (defineType (interface.keepStamp d))) (
            interface.carriedCopy d
          )
        )
          (
            removeAttrs t [ "check" ]
            // {
              verify =
                v:
                if interface.importedAdmits t v then (t.verify or (_: null)) v else "the type's `check' rejects it";
            }
          )
      else
        (a: if a ? refused then throw a.refused else defineType (interface.keepStamp a.imported)) (
          interface.importDescriptor t
        )
    else if t ? verify then
      let
        c = interface.carriedCopy t;
      in
      if c != null then
        c
      # the re-completion states `t`'s `verify` on its merged value, caller-checked or not
      else
        interface.rebuildClosed.root t (
          interface.rebuildClosed.door (
            defineType (
              interface.keepStamp (
                if
                  interface.rewroteCheck t
                  && !(builtins.isFunction (t.__typeSelf or null) && interface.departsOnlyOutside { check = null; } t)
                then
                  (s: interface.rebuildClosed.own s s) (
                    interface.rebuildClosed.stated (interface.normalizeRewrittenCheck t)
                  )
                else
                  t
              )
            )
          )
        )
    # a gen record whose check a caller rewrote since its completion (its check departs from its witness, and from its
    # completion's; `rewritesCheck` restated inline, so a record stating no rewrite pays attribute tests and no call) is
    # closed over that check before it is completed (`interface.rebuildClosed.own`). The `verify` arm
    # above answers first and closes a checked `// { verify }` copy the same way at its re-completion exit, and
    # `carriedCopy` closes the one it returns as itself; the copy's own `verify` is stated in its check
    # first (`interface.rebuildClosed.stated`), and where no completion stamp vouches for the return,
    # `interface.rebuildClosed.root` states `t`'s own check per definition and that `verify` on the merged value
    # instead
    else if
      interface.rewroteCheck t
      && !(builtins.isFunction (t.__typeSelf or null) && interface.departsOnlyOutside { check = null; } t)
    then
      (t': defineType (interface.keepStamp (interface.rebuildClosed.own t' t'))) (
        interface.normalizeRewrittenCheck t
      )
    # a `//` copy of a completed record whose `admits` is not the slot its fold was completed with (the fold's
    # completion record, `mergeDefs.completed`, compared by the slot's pointer) states a domain its fold never closed
    # over: it is the check rewrite it states, `check && admits` as `addCheck` conjoins, and is closed over that check
    # as the arm above closes one; a copy removing `admits` states no domain and is not one. A
    # record with no fold of its own (`raw`, which the engine's leaf fold folds, closing over no domain) and no
    # `verify` that states `admits` states one no fold closed over, and is one too
    else if
      t ? _type
      && t ? admits
      && (
        t ? mergeDefs.completed
        &&
          builtins.intersectAttrs { admits = null; } t
          != builtins.intersectAttrs { admits = null; } t.mergeDefs.completed
        || !(t ? mergeDefs) && !(t ? verify)
      )
    then
      (c: defineType (interface.keepStamp (interface.rebuildClosed.own c c))) (
        t
        // {
          check = {
            __functor = _: v: t.check v && t.admits v;
            isV2MergeCoherent = true;
          };
        }
      )
    else if
      t ? substructure.modules && (t ? substructure.forward || interface.sameValue.modules t == null)
    then
      interface.sameValue.dropped t (defineType (interface.keepStamp t))
    else
      defineType (interface.keepStamp t);
  completeType = defineType;
  # The published import door: a `//` copy of a completed record departing only where its carrier still reads it
  # as that completion is returned as it is (`interface.carriedCopy`), its mark and stale stamp kept, as the
  # published `defineType` returns it; every other descriptor is imported. The `verify`
  # presence test and the binding under it are `defineType`'s, so a descriptor stating no `verify` pays one
  # attribute test and no call, and the library's own completions, which call the internal `mkOptionType`, are
  # never asked.
  mkOptionType =
    t:
    if t ? verify then
      let
        c = interface.carriedCopy t;
      in
      if c != null then
        c
      # the re-completion states `t`'s `verify` on its merged value, caller-checked or not
      else
        interface.rebuildClosed.imported t (
          interface.rebuildClosed.root t (
            (if t ? typeMergeRel then interface.rebuildClosed.door else interface.rebuildClosed.declared t) (
              mkOptionType (
                if
                  t ? typeMergeRel
                  && interface.rewroteCheck t
                  && !(builtins.isFunction (t.__typeSelf or null) && interface.departsOnlyOutside { check = null; } t)
                then
                  (s: interface.rebuildClosed.own s s) (
                    interface.rebuildClosed.stated (interface.normalizeRewrittenCheck t)
                  )
                else
                  t
              )
            )
          )
        )
    # a gen record whose check a caller rewrote since its completion is closed over it first, as `defineType` closes one
    else if
      t ? typeMergeRel
      && interface.rewroteCheck t
      && !(builtins.isFunction (t.__typeSelf or null) && interface.departsOnlyOutside { check = null; } t)
    then
      (t': mkOptionType (interface.rebuildClosed.own t' t')) (interface.normalizeRewrittenCheck t)
    # a `//` copy of a completed record restating its `admits`, or a foldless one stating it, is the check rewrite it
    # states, as `defineType` reads it
    else if
      t ? _type
      && t ? admits
      && (
        t ? mergeDefs.completed
        &&
          builtins.intersectAttrs { admits = null; } t
          != builtins.intersectAttrs { admits = null; } t.mergeDefs.completed
        || !(t ? mergeDefs) && !(t ? verify)
      )
    then
      (c: mkOptionType (interface.rebuildClosed.own c c)) (
        t
        // {
          check = {
            __functor = _: v: t.check v && t.admits v;
            isV2MergeCoherent = true;
          };
        }
      )
    # a gen record, and a descriptor stating no `_type`, pays attribute tests and no call
    else if
      t ? substructure.modules && (t ? substructure.forward || interface.sameValue.modules t == null)
    then
      interface.sameValue.dropped t (mkOptionType t)
    else if t ? typeMergeRel || !(t ? _type) || !(interface.isOptionType t) then
      mkOptionType t
    # a stock host over an incoherent door or derive return (and no owed copy) is homed by each engine as raw is
    else if interface.rebuildClosed.below t then
      interface.rebuildClosed.keep (interface.rebuildClosed t)
    else if interface.isOptionType t && !(t ? substructure) then
      interface.rebuildClosed.keep (
        interface.sameValue.dropped t (interface.rebuildClosed.imported t (mkOptionType t))
      )
    else
      interface.rebuildClosed.keep (interface.rebuildClosed.imported t (mkOptionType t));
  # ── A POST-FOLD RESHAPE, BY CONSTRUCTION ─────────────────────────────────────────────────────────────
  # `postFold g element` folds `element` at its own loc, adding no step, and its value is `g` over that
  # folded value: `g ∘ fold`, never `fold ∘ map h`. `g` is handed the folded value and never the
  # definitions, so a reshape written here cannot rewrite what the element's definitions declare; the
  # keys, trees and checks below are the element's own. `g` is a caller closure: it may force what it
  # reads, throw, or return anything, so the type is SEALED in it (ADR-0034's per-component limb): the
  # element enters the mark by its tag, `g` as a sealed component with its subject in `__sealed`, and an
  # identity demanded of it is refused by name. Its relation is the sealed one: one `g` binding over one
  # element redeclared merges, any other partner is refused by name.
  # Bound in the export rather than in the file's `let`, whose slot every evaluation would pay for.
  postFold =
    let
      postFold =
        g: element:
        let
          split = loc: defs: [
            {
              step = [ ];
              inherit loc defs;
              type = element;
            }
          ];
          called =
            loc: defs:
            g ((if interface.owesThroughForeign element then homedFold else mergeDefs) loc element defs);
          # decided per component by the leaf vocabulary's one comparison (gen-types `typeEq`, ADR-0034): the
          # element by its identity, `g` by its sealed subject, so one `g` binding over one element merges,
          # wherever the partner was rebuilt (a foreign engine recovers it from the functor), and any other
          # partner is refused by name
          sealedRel =
            self: other:
            if isAttrs other && types ? typeEq && types.typeEq self other then
              { merged = self; }
            else
              {
                refused = "`postFold' and `${nameOf other}': a post-fold reshape is a caller-supplied function, which cannot be compared, so only one `g' binding over one element redeclared merges";
              };
          self = defineType (
            identified "postFold" [ element ]
              (tags: {
                element = head tags;
                fn = {
                  sealed = true;
                };
              })
              [
                {
                  path = [ "fn" ];
                  value = g;
                }
              ]
              {
                name = "postFold";
                # its walk answer is its element's: `canNest` reads it here once per record, not once per walk through it
                canNest = interface.canNest element;
                # `g` over the element's own empty value (`g ∘ fold []`), as `core.whenEmptyOf` reads it (the record
                # nixpkgs keeps); an element with no empty value leaves the option undefined, as the element does
                whenEmpty =
                  let
                    w = interface.keptEmpty element;
                  in
                  if w ? value then { value = g w.value; } else w;
                carries.element = element;
                recarry =
                  c:
                  postFold g (
                    if isAttrs c && c ? element then
                      c.element
                    else
                      throw (import ./carries-text.nix "postFold" "element")
                  );
                typeMergeRel = {
                  exact = true;
                  __functor = _: sealedRel self;
                };
                substructure = {
                  forward = null;
                  modules = interface.spineModules interface.importedTypeWalkFuel element;
                  declares = interface.spineDeclares interface.importedTypeWalkFuel element;
                  rebuild =
                    m:
                    if carriesSub element then
                      postFold g (interface.rebuildClosed.element element ((subOf element).rebuild m))
                    else
                      self;
                };
                admits = v: isValid element v;
                inherit split;
                mergeDefs = {
                  __functor = _: called;
                  container = "postFold";
                  threaded =
                    ev: loc: defs:
                    g (mergeDefsThreaded ev loc element defs);
                  headJudge = {
                    __functor = self: interface.importedHeadJudge self.element;
                    refuses = t: union.refusesWhole t.mergeDefs.headJudge.element;
                    inherit element;
                  };
                };
              }
          );
        in
        self;
    in
    postFold;
}
