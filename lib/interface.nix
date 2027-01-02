# interface.nix — the nixpkgs `optionType` PROTOCOL BOUNDARY, and the only unit that utters it.
#
# ★ CARDELLI'S WORD, ACQUIRED AT THE PRIMARY. A linkset is "a collection of named judgments plus an
# INTERFACE" (`used/markdown/cardelli-1997-program-fragments-linking.md:1013`), and that interface —
# his E0 — is "the external interface of the entire linkset" (`:755`): the object that stands at a
# fragment collection's boundary and says what the collection offers outward and requires inward.
# That is what this unit is for gen-merge's type vocabulary. Definition 5-1 (`:1022-1024`) names the
# two halves it holds — `imports(L)`, THE IMPORT ENVIRONMENT, and `exports(L)`, THE EXPORT
# ENVIRONMENT — and the identifiers below are his: `exportType` is "the type exported by the
# fragment" (`:803`), `importType` is "the type of the f import" (`:805`), and `exportFields` is the
# list of names a fragment offers (`:781`, the "import list"/"export list" pair).
#
# ★ COMPOUND IDENTIFIERS THROUGHOUT, and that is a hazard note rather than a style rule: `import` is
# a Nix BUILTIN, so a bare `import` binding shadows it for the rest of the scope. The bare words
# appear only as attribute KEYS, never as bindings.
#
# ── WHAT THIS IS NOT ──────────────────────────────────────────────────────────────────────────────
# Both neighbours below carry claims that are TRUE of them and FALSE here, which is exactly how a
# name gets reused into a lie.
#   · NOT gen-bind's `crossing.mkAdapter`. That answers WHERE AND WHEN a substrate-resolved VALUE may
#     enter an evaluation gen does not own — offered positions as (Channel, Time) pairs over
#     { Formals, ArgEnv } x { Substrate, TargetInvoked }. This answers HOW A TYPE DESCRIPTOR IS
#     EXPRESSED in a foreign type protocol. Placement versus representation, and the word `adapter`
#     is left where it already means the first of those.
#   · NOT the three-part framework interface (ADR-0027). A framework binds AGAINST gen's interface
#     with a vocabulary map, a gen-link lens and two witness-pattern declarations; nixpkgs supplies
#     none of the three, and gen-merge REPLACES its `lib.evalModules` rather than mapping onto it.
#     This sits BENEATH the framework interface, not as an instance of it.
#
# ── WHAT "CEREMONY" WOULD LOOK LIKE HERE ──────────────────────────────────────────────────────────
# The commission that licensed this construct licensed it conditionally: try the boundary, and if it
# turns out to be ceremony and unnecessary complexity, collapse it back into gen-merge. A condition
# nobody can read is not a condition, so the four shapes that WOULD be ceremony are stated here
# concretely, each with a reading someone can take without a matter of taste. Any one of them holding
# is the trigger.
#
#   C-1  THE UNIT ONLY FORWARDS. A field would be FORWARDED if it were copied across under the same
#        meaning and the same name — no translation, just relocation. Count the classes below: if a
#        FORWARDED class ever appears, or if DERIVED falls to or below FOREIGN CONSTANT, the unit
#        has stopped translating and is a second name for the same record.
#   C-2  A FIELD SET WITH NO TRANSLATION. A derived foreign field satisfied by reading a gen field OF
#        THE SAME NAME is a rename wearing a function call. The predicate is mechanical because the
#        gen record is deliberately named apart: does anything below read `t.<a foreign field name>`?
#        Under a gen record built to the substrate vocabulary no such field exists — and if one does,
#        the substrate vocabulary was not built, which is the finding.
#   C-3  THE BOUNDARY IS CROSSED ONE DIRECTION ONLY. `importType` absent, or present and unreachable
#        from the engine's own type merge. A translation that only ever runs outward is a stamping
#        pass, and a stamping pass belongs where the stamp is applied.
#   C-4  THE ENGINE STILL SPEAKS THE FOREIGN PROTOCOL — it reads foreign-protocol fields off types
#        that never cross. Behavioural, not a count: hand the engine's `mergeTypes` two gen-native
#        types carrying no foreign-protocol field and it must return a merged type.
#
# ★ WHAT DOES NOT FIRE IT, because a small translation and a translation that translates nothing are
# different things: that this unit is small; that few types cross today; that two of the fourteen
# fields are constants of the foreign protocol with no counterpart on this side. Constants are not
# forwarding — they are the part of a foreign interface that has no source here, and naming them is
# how the boundary stays total.
{
  prelude,
  showOption,
  showConflict,
  mergeDescriptorDefault,
  # The nested tree's door and gen's own containers, each read lazily:
  # the engine above supplies both, closing a loop this unit otherwise keeps a chain.
  nestedTreeAt,
  emptyTreeAt,
  mergeDefsThreaded,
  constructors,
  # The engine's container-node predicate (`modules.containerAt`), whose answer a re-homed record holds
  # (`homedTypeAnswers`, `homedAt`'s rebuild arm); read lazily, as the two above are.
  containerAt,
  # gen-types' library, for the check-witness protocol it owns (`witnessRecord`, `rewritesCheck`):
  # this unit builds and reads the witness through it and defines neither.
  types,
}:
let
  inherit (prelude)
    attrNames
    concatStringsSep
    elemAt
    filter
    head
    isAttrs
    isList
    length
    all
    map
    ;
  # The two readers are the BUILTINS, stated rather than taken from gen-prelude: gen-prelude's
  # `isFunction`/`functionArgs` became nixpkgs' functor-aware readers,
  # and every site here keeps the meaning it had, a functor read as an attrset. No site here
  # decides the function-ness of a definition or a default, so none takes nixpkgs' reading.
  inherit (builtins) isFunction;
  inherit (types) rewritesCheck witnessRecord;

  # THE THREAD MARKER: what `threadedForeign`
  # hands a foreign `substSubModules`. nixpkgs types that argument as a module list, built as
  # `mergeOptionDecls` builds one (`setDefaultModuleLocation`): `[ { _file; imports = [ m ]; } ]`.
  # The marker is one such item whose import is an inert function module carrying the element
  # function, so a rebuild that CONSUMES the list as modules (`submoduleWith`, `attrTag`) evaluates
  # an empty module and states no marked element, and one that FORWARDS it reaches a gen element,
  # which answers with itself. `threadElementOf` reads the sentinel `_file` before `imports`, so a
  # real module list handed to a gen answerer by nixpkgs is never forced.
  threadMarkerFile = "<gen-merge thread marker>";
  threadMarker = refusal: f: [
    {
      _file = threadMarkerFile;
      imports = [
        {
          __functor = _: _: throw refusal;
          __genThreadElement = f;
        }
      ];
    }
  ];
  threadElementOf =
    m:
    let
      i =
        if isList m && length m == 1 && isAttrs (head m) && (head m)._file or null == threadMarkerFile then
          (head m).imports or null
        else
          null;
    in
    if isList i && length i == 1 && isAttrs (head i) && head i ? __genThreadElement then
      (head i).__genThreadElement
    else
      null;

  # ── THE EXPORT ENVIRONMENT'S NAMES ──────────────────────────────────────────────────────────────
  # The fourteen names nixpkgs' module system reads off every option type. They are the foreign
  # protocol's, not this library's, and they are private data of this unit: a name from this list
  # appearing anywhere above it is the boundary leaking.
  exportFields = [
    "_type"
    "name"
    "description"
    "descriptionClass"
    "deprecationMessage"
    "check"
    "merge"
    "emptyValue"
    "getSubOptions"
    "getSubModules"
    "substSubModules"
    "typeMerge"
    "nestedTypes"
    "functor"
  ];

  # ── THE PARTITION, AS DATA RATHER THAN AS A COMMENT ─────────────────────────────────────────────
  # Which class each of the fourteen falls in, published so C-1 can be READ instead of argued. A
  # comment stating this would drift from the code the first time a field moved; a value cannot,
  # because the suite quantifies over it — the three classes must be disjoint and their union must be
  # exactly `exportFields`, so a field silently added, dropped or double-classified fails a cell
  # rather than passing unnoticed.
  #
  # DERIVED means a real translation FROM A DIFFERENTLY-NAMED gen datum; the name on the right is
  # that datum, and `check` has two sources because a value predicate and a domain predicate are two
  # different gen facts that answer the same foreign question. FOREIGN CONSTANT means no counterpart
  # exists on this side — not "forwarded", which is the thing C-1 fires on: a constant is the part of
  # a foreign interface that has no source here, and naming it is how the boundary stays total.
  # NAME-CARRIED means carried or defaulted from the name, translating nothing — which is why those
  # two are ALLOWED to be the same word on both sides and the DERIVED ten are not.
  exportClasses = {
    derived = {
      check = "verify | admits";
      merge = "mergeDefs";
      emptyValue = "whenEmpty";
      nestedTypes = "carries | unroledNested";
      deprecationMessage = "deprecated";
      getSubOptions = "substructure";
      getSubModules = "substructure";
      substSubModules = "substructure";
      typeMerge = "typeMergeRel | retainedRelation";
      functor = "typeMergeRel | retainedRelation";
      descriptionClass = "phraseClass | name, carries, payload";
    };
    foreignConstant = [
      "_type"
    ];
    nameCarried = [
      "name"
      "description"
    ];
  };

  # ── WHAT A DERIVATION DOES WITH EACH FIELD OF ITS BASE ─────────────────────────
  # `types.deriveType` re-completes a SOURCE record cut from a completed base, and which fields cross
  # into it is this partition, as data beside `exportFields` for the reason `exportClasses` is: a
  # field gen's vocabulary gains and nobody classifies fails a cell by name (`ci/tests/derive-type.nix`
  # quantifies over every field a built type carries) rather than crossing as whatever a default makes
  # of it. `types.nix` reads the classes and never the names, so the foreign ones stay in this unit.
  #
  #   behaviour — the base's VALUE behaviour: crosses unread, which is what keeps the derivation's
  #               check and fold the base's.
  #   tied      — closed over the base's SELF or its CONSTRUCTOR, so each answers for the base: cut,
  #               and the ones that rebuild are lifted through the derivation again.
  #   identity  — the base's mint and what reads it (ADR-0034): a derivation is not its base, and
  #               never inherits them.
  #   derived   — this boundary's own output, re-derived when the source is exported again (except a witnessed rewrite of
  # `check`, the source's stated check): the
  #               fourteen protocol fields and the two witnesses published beside them, gen-types'
  #               check witness and the rebuild's.
  #   datum     — the derivation's own record of what it was derived from.
  #
  # `nameCarried` fields are the only protocol fields a delta may restate. Every field outside these
  # classes is a caller's metadata, which a delta may set.
  deriveClasses = {
    behaviour = [
      "verify"
      "admits"
      "mergeDefs"
      "whenEmpty"
      "carries"
      "substructure"
      "deprecated"
      "unroledNested"
      "choose"
      "nests"
      "split"
      "specialArgs"
      "refusedArgs"
      "shorthandOnlyDefinesConfig"
      "__name"
      "__nameWithin"
    ];
    tied = [
      "typeMergeRel"
      "recarry"
      "retainedRelation"
      "withArgs"
      "_protoLeafMerge"
    ];
    identity = [
      "__mint"
      "__okAt"
      "__payload"
      "__sealed"
      "__typeSelf"
      "__witness"
      "__staleStamp"
      "__stampReads"
    ];
    derived = exportFields ++ [
      "_checkWitness"
      "_substSubModulesWitness"
      "_mergeWitness"
      "_asBuilt"
      "phraseClass"
      "__phraseWithin"
    ];
    datum = [ "__derivation" ];
  };

  # ── THE COMPARISON SUBJECT OF A VALUE THAT CAN CARRY A TYPE RECORD ────────────
  # An exported record is CYCLIC — `exportType` publishes `functor.type` as the record itself — and
  # Nix `==` walks an attrset in symbol-interning order, so a bare `==` between two distinct records
  # recurses until the evaluator aborts, uncatchably, whenever `functor` is interned before the first
  # attribute on which they differ. The subject puts each record's CLOSURES first: the fields of
  # `exportFields` that the record holds as functions, one prefix per record, ahead of the value
  # itself. List `==` decides index 0 before index 1, and `==` on two functions never enters either
  # closure, so two constructions — which differ in a closure, every `exportType` call deriving its
  # own `typeMerge` — answer `false` before the back-edge can be reached. The prefix selects from the
  # value, keeping every slot: one `==` over a subject that CONTAINS the reified value (ADR-0034's
  # compared limb), never a projection in its place. It is a redundant conjunct for every value
  # whose listed fields evaluate, and for no other (below).
  #
  # `records` are the type records sitting at positions the caller's grammar declares — `[ v ]` when
  # `v` is one. The field set is read off `exportFields`, so the protocol's names stay in this unit.
  #
  # ★ AN UNCATCHABLE ABORT, NOT ENUMERATED (ADR-0025 item 1 holds no item for it). The `==` can
  # still abort, depending on
  # interning order, where the prefix is EQUAL and the value then reaches a back-edge before a
  # difference: (1) a GRAFT — every closure slot shared and another attribute holding distinct
  # cyclic data, which only a hand `//` of such data onto one construction produces; (2) a record at
  # a position `records` does not name, which caller content open to any shape can hold. (2) is not
  # a contrived position: it is ORDINARY MODULE CONTENT — a module in a component whose grammar
  # fixes no record position (declared `records = [ ]`), or a facet's `module`, that declares an
  # option typed by a per-call `mkOptionType`. Two such components abort in the order that interns
  # `functor` first, and in every order when the type carries a back-edge under `description`.
  # Closing either needs an evaluator-observable value identity (a visited set), which pure Nix does
  # not expose; a walk that collected every record would force content the slot shortcut skips and
  # so change which values compare equal. That is an unmet requirement, not a proof that no
  # construction exists.
  #
  # ★ ENUMERATED VALUE MOVE (not an abort). The prefix forces each listed field to WHNF before the
  # value is compared, so a record whose listed field throws propagates that throw where a bare `==`
  # would have decided on another attribute first: two declarations `g` and `g // { typeMerge =
  # throw …; }` merged on the name before `mkOptionType`'s relation compared through this subject,
  # and are now the throw, in both orders.
  #
  # A member of `records` that is not an attrset carries no closures and contributes `{ }`: a grammar
  # position declared to hold a type can hold a caller's string or lambda (`type = "str"`, the NixOS
  # spelling), and `intersectAttrs` over it is an evaluator type error that `tryEval` does not catch.
  # Such a value has no back-edge, so the `==` over `v` decides it.
  closuresOf =
    let
      # `exportFields` less `description` and `descriptionClass`: a type's PHRASE is data by the protocol, and a nesting
      # type's phrase reads its own evaluation's declarations (`unroledNested`), so testing it for a closure would evaluate
      # the module set it describes. A literal, as the `assert` below spells the same twelve, and bound
      # inside this binding: built from `exportFields` it cost an evaluation that compares a record ~1.8 KB, and as a slot
      # beside it one thunk per evaluation
      fields = {
        _type = null;
        name = null;
        deprecationMessage = null;
        check = null;
        merge = null;
        emptyValue = null;
        getSubOptions = null;
        getSubModules = null;
        substSubModules = null;
        typeMerge = null;
        nestedTypes = null;
        functor = null;
      };
    in
    r:
    if !(isAttrs r) then
      { }
    else
      # By primops alone: the function-valued fields' values in name order, the present fields' names, and which of
      # them are functions. Two prefixes are equal exactly where the present fields agree by name and the
      # function-valued ones by value: finer than the function-valued fields alone (one closure under two names is two
      # prefixes), and the same `==` over the subject wherever `r` is drawn from `v`, since a present-name difference
      # among `r`'s fields is one in `v` as well. Each present field is forced to WHNF first, in `exportFields` order
      # (the `assert`, whose `==` against `null` decides on the type alone and allocates nothing), so of two throwing
      # fields the earlier one's throw surfaces, never the earlier name's (ADR-0025 item 1)
      let
        c = builtins.intersectAttrs fields r;
        vs = builtins.attrValues c;
      in
      assert
        ((r._type or null) == null || true)
        && ((r.name or null) == null || true)
        && ((r.deprecationMessage or null) == null || true)
        && ((r.check or null) == null || true)
        && ((r.merge or null) == null || true)
        && ((r.emptyValue or null) == null || true)
        && ((r.getSubOptions or null) == null || true)
        && ((r.getSubModules or null) == null || true)
        && ((r.substSubModules or null) == null || true)
        && ((r.typeMerge or null) == null || true)
        && ((r.nestedTypes or null) == null || true)
        && ((r.functor or null) == null || true);
      [
        (builtins.filter isFunction vs)
        (builtins.attrNames c)
        (map isFunction vs)
      ];
  # ONE VALUE, AS THE ENGINE ASKS IT OF TWO TYPE RECORDS (`modules.nix`'s merge steps): Nix `==` over
  # `closuresFirst`'s subject over the record WITHOUT ITS PHRASE (`description`, `descriptionClass`) and, on a record
  # stating a module set, without its own evaluation's outputs (`sameValue.subject`). The phrase is
  # display data by the protocol, never what makes two records one value (two records departing only there fold, check
  # and merge alike), and for a nesting type it is an output of its own module set's declarations, so comparing it
  # evaluates the module set it describes. `sameValue a b` decides it; `sameValue.kept m
  # a b` is what a pair that is one value merges to: its first operand, which carries every check either states,
  # publishing the phrase nixpkgs' merge publishes in either declaration order, the join's (`m`, nixpkgs' functor
  # rebuild) where the two phrases differ (owner-ruled 2026-10-12). Each phrase field is read
  # lazily, so the merge step never forces one. The two share one binding, so the library's load pays for one. An
  # ad-hoc override (`adHocChecked`) is no type of the algebra, so it gets no idempotence: its pair is met as two values
  # are (`metWith`), the constructor's join owing its check.
  sameValue = {
    # ── WHICH NIXPKGS CONTAINERS FORWARD THEIR ELEMENT: ONE TABLE ─────────────────────
    # nixpkgs decides it in each constructor's own body, never by a name: `listOf` states
    # `getSubModules = elemType.getSubModules` and `substSubModules = m: listOf (elemType.substSubModules m)`.
    # A record carries that decision sealed in its closures, and this library takes no nixpkgs, so the decision
    # is stated here once, keyed by the constructor's identity as nixpkgs' own relation reads it
    # (`defaultTypeMerge`: `f.name != f'.name`, the functor's name). It is a dependence fact no reader can derive
    # (ADR-0013): it would become derivable, and this table would go, if nixpkgs' records stated the role each
    # sub-protocol read forwards to as data beside their `nestedTypes`, or if this library took nixpkgs'
    # constructors as an input to apply to marker elements. `ci/tests/forwarding-table.nix` derives every row
    # from nixpkgs' constructors by their behaviour and holds the two equal. A row states:
    #   forward : the `nestedTypes` role all three sub-protocol reads forward to;
    #   level   : whether that forward adds a segment to `getSubOptions`' prefix (a key or index level);
    #   reads   : the roles whose `getSubModules` the record's own forces, which is the frontier nixpkgs'
    #             `fixupOptionType` reaches (`coercedTo` asserts on its `coercedType`); `attrTag` reads every tag;
    #   spine   : the spine steps it (`forwardStep` carries the row to the spine). ★ `attrListOf` forwards but is
    #             NOT stepped: stepping it spends the fuel on a finite chain nixpkgs serves, and refuses it
    #             (ADR-0039 rule 2 forbids that move). So a cycle through it alone aborts uncatchably, at parity
    #             with nixpkgs' twin, which aborts too, where one through `listOf` refuses by name. The fuel's
    #             refusal of a finite chain nixpkgs serves is an open defect (rule 1).
    # A member of `sameValue`, beside `modules` (the module set its `reads` reach), so the library's load pays no
    # binding for it.
    foreignForwarding = {
      listOf = {
        forward = "elemType";
        level = true;
        reads = [ "elemType" ];
        spine = true;
      };
      attrListOf = {
        forward = "elemType";
        level = true;
        reads = [ "elemType" ];
        spine = false;
      };
      attrsWith = {
        forward = "elemType";
        level = true;
        reads = [ "elemType" ];
        spine = true;
      };
      nullOr = {
        forward = "elemType";
        level = false;
        reads = [ "elemType" ];
        spine = true;
      };
      unique = {
        forward = "elemType";
        level = false;
        reads = [ "elemType" ];
        spine = true;
      };
      functionTo = {
        forward = "elemType";
        level = true;
        reads = [ "elemType" ];
        spine = true;
      };
      coercedTo = {
        forward = "finalType";
        level = false;
        reads = [
          "coercedType"
          "finalType"
        ];
        spine = true;
      };
      attrTag = {
        forward = null;
        level = null;
        reads = null;
        spine = false;
      };
    };
    # ★ THE MODULE SET A DECLARATION STATES. nixpkgs reads a declaration's module set off its
    # `getSubModules` alone (`mergeOptionDecls` collects a declaration's set only where it is not `null`, and
    # `fixupOptionType` mounts a type stating `null` as it is), so a declaration stating `null` contributes no module
    # to its option. A `//` copy that core a record's module set (`// { getSubModules = null; }`) carries its base's
    # `substructure`, which still states the set, so the five readers of a declaration's contribution to its option
    # (`modules.nix` `fixupModuleSets`' own sets and mount test, `spineModules`, `sameValue.kept`, the published
    # doors, `homedRootFixed`'s rebuild over the fold's list) read the statement, not the carried substructure. A copy stating another list is not read here.
    # `modules` and `dropped` are members of `sameValue` under names the library already interns, so the library's
    # load pays nothing for them; an evaluation pays their two members where it first asks one.
    modules =
      t:
      if isAttrs t && t ? getSubModules && t.getSubModules == null then
        null
      else
        (importedSubstructure t).modules;
    # A door's return states no module set where its input states none: a door re-derives every
    # protocol field from the record's gen data, and the module set it re-derives is the substructure the input's copy
    # carried, not the `null` it states. The return is the same departure, stated over the door's record.
    # A record forwarding its module set to an element (a container) is answered LAZILY: its `getSubModules` is its
    # element's, and a type whose element is the door's own return (`s = defineType (listOf s)`) would read the return
    # while it is being built. Any other record states its set itself, read at the door.
    dropped =
      t: r:
      if !(isAttrs t && isAttrs r && t ? getSubModules && r ? substructure) then
        r
      # a gen container states that it forwards (`forwardStep`'s gen arm, read without building the step)
      else if
        (
          if t ? substructure then t.substructure ? forward && t ? carries.element else forwardStep t != null
        )
      then
        r // { getSubModules = if t.getSubModules == null then null else r.getSubModules; }
      else if t.getSubModules == null && isList (r.getSubModules or null) then
        r // { getSubModules = null; }
      else
        r;
    __functor =
      _: x: y:
      sameValue.subject x == sameValue.subject y;
    # `closuresFirst`'s subject over the record less what one value never forces: its phrase, and, on a record stating
    # a module set (`evaluatesOwnRoles`, ADR-0014's laziness recogniser), the outputs of its own evaluation
    # (`ownEvaluation`), as the doors' copy tests leave them (`doorUnread`). nixpkgs' fold never reads them; read on a
    # partly merged declared type they evaluate a module set no evaluation holds, refusing a sibling's definition.
    # The module set decides each and the subject compares the set, so
    # only a `//` copy departing at them alone answers otherwise. The prefix is taken over the same record, so it
    # never probes them on the record compared; a module-set element nested in it is fenced by the prefix's closures.
    # Its `emptyValue` is left out there too: the module set evaluated over no definitions, decided by the set the
    # subject compares, and deep, so `==` over two evaluations of one set forces their options; outside
    # `ownEvaluation`, whose fields a door's WHNF read forces, because `emptyValue`'s WHNF forces nothing.
    subject =
      let
        phrase = [
          "description"
          "descriptionClass"
          # the slot's mark is what `kept` empties, never what the record is; its `merge` is compared itself
          "_mergeWitness"
          "_asBuilt"
        ];
        own = [
          "description"
          "emptyValue"
        ]
        ++ ownEvaluation;
      in
      v:
      let
        r =
          if !(isAttrs v) then v else builtins.removeAttrs v (if evaluatesOwnRoles v then own else phrase);
      in
      [
        (closuresOf r)
        r
      ];
    kept =
      m: a: b:
      if adHocChecked a then
        metWith.core false m [
          a
          b
        ]
      else
        a
        // {
          # nixpkgs' join is its functor's rebuild, which states the constructor's module set: a kept operand stating
          # none (a nulled copy) publishes the join's
          ${if a ? getSubModules then "getSubModules" else null} =
            if a.getSubModules == null then m.getSubModules or null else a.getSubModules;
          # and the rebuild's empty value, never a `//` the rebuild drops
          ${if a ? emptyValue then "emptyValue" else null} = keptEmpty m;
          # the rebuild states no merge an author replaced. A leaf's slot is put back; a container's or a union's is marked
          # empty, for a merge replaced at it or below it, and no author's merge is read for that here (`standing`)
          ${if builtins.isList (a._protoLeafMerge or false) then "merge" else null} = head a._protoLeafMerge;
          ${if a ? _mergeWitness then "_mergeWitness" else null} = [ ];
          ${if a ? description then "description" else null} =
            if a.description == b.description or null then a.description else m.description or a.description;
          ${if a ? descriptionClass then "descriptionClass" else null} =
            if a.descriptionClass == b.descriptionClass or null then
              a.descriptionClass
            else
              m.descriptionClass or a.descriptionClass;
        };
  };
  closuresFirst = records: v: [
    (map closuresOf records)
    v
  ];

  # ── THE FOREIGN PROTOCOL'S SPELLING OF WHAT A TYPE CARRIES ──────────────────────────────────────
  # A gen type says what it wraps in ROLES: `element` for the one-parameter containers, `alternatives`
  # for a union's members, `moduleSet` for a submodule's modules. The foreign protocol says the same
  # thing TWICE and not always the same way — once in a functor payload (the row two types must agree
  # on before they may merge) and once in the `nestedTypes` introspection alias — and for a union the
  # two disagree with each other: the payload carries a positional list under the container's own key
  # while the alias names the members. Holding both spellings here is the reason this table exists;
  # a role with no entry is a finding rather than a default, so the map is total by refusal.
  roleSpelling = {
    element = {
      payloadKey = "elemType";
      nested = v: { elemType = v; };
    };
    alternatives = {
      payloadKey = "elemType";
      nested = v: {
        left = head v;
        right = elemAt v 1;
      };
    };
    moduleSet = {
      payloadKey = "modules";
      nested = _v: { };
    };
  };

  # ── WHERE A GEN CONSTRUCTOR'S PARAMETERS EMBED IN A RICHER FOREIGN ONE ───────────────────────────
  # The foreign protocol keys a redeclaration on the FUNCTOR name, and for seven of gen's types it states
  # the construction under another name or with more parameters: `attrsOf`/`lazyAttrsOf` are one
  # `attrsWith` discriminated by `lazy` (at the default `placeholder`), `deferredModule` is
  # `deferredModuleWith` with no `staticModules`, gen-types' `string` is `str`, `path`/`pathLike`
  # are one `pathWith` at `absolute = true` and at no constraint, and gen-types' `number` is
  # `either int float` (a row whose parameters are TYPES, `members`; `rowOver`). Each gen type's parameters are a point
  # of that richer payload, so the export publishes the functor under the richer name with the fixed
  # parameters beside the role's key, and a gen relation facing a partner under that name joins it in
  # the partner's own relation over the same embedding (`joinCarriedInStatedRelation`). A row with no
  # `params` publishes a NULL payload (the protocol asserts two payloads agree on null-ness) and is
  # joined as a leaf at the richer name (`joinLeafInStatedRelation`). `joinsAs` names the record the
  # partner's join bears where it is not this type's own, and the witness reads names modulo it
  # (`joinRenames`). A ROW IS A CLAIM THAT THIS TYPE'S CHECK IS THE PARTNER'S AT THE EMBEDDED
  # PARAMETERS: both orders answer with the partner's record, so a row whose checks part swaps them.
  #
  # ★ A ROW IS REACHED BY THE CONSTRUCTION IT STANDS FOR, NEVER BY A NAME. A type's
  # name is the caller's wherever the vocabulary takes one (gen-types' `enum`, `struct`, `typedef`,
  # `mkOptionType`), so a name-keyed row served `enum "path" [ … ]` as nixpkgs' `path` with its own
  # check dropped. Every row is handed to the export (`types.nix` `defineEmbedded`) and to the
  # type's own relation by the gen-merge constructor that builds the type: the three container rows
  # by `attrsOf`/`lazyAttrsOf`/`deferredModule`, and the four leaf rows by the completion of the
  # leaf vocabulary (`default.nix` `completedLeaves`), which selects one by the MINT of the gen-types
  # leaf it completes (`embedsOf`; ADR-0034: a minted identity is consumable as a key). The
  # published `defineType` and `mkOptionType` hand none, so no caller-written record reaches a row:
  # a type of no row publishes under its own name, as before.
  embeddings = {
    # gen-types' `enum`: nixpkgs' `enum` is gen-types' `enum` under no name,
    # both checks `elem v <members>`. Its parameter is an INSTANCE's, so this is the row's template:
    # the completion of the vocabulary's `enum` states it at the members it hands the constructor
    # (`default.nix` `completeParametric`), never read off a payload or a name.
    enum = {
      name = "enum";
      joinsAs = "enum";
      params.values = [ ];
    };
    attrsOf = {
      name = "attrsWith";
      params = {
        lazy = false;
        placeholder = "name";
      };
    };
    lazyAttrsOf = {
      name = "attrsWith";
      params = {
        lazy = true;
        placeholder = "name";
      };
    };
    deferredModule = {
      name = "deferredModuleWith";
      params.staticModules = [ ];
    };
    # leaves: no role, and the check is gen-types' (`checkers.nix` states the `pathWith` predicates)
    string = {
      name = "str";
      joinsAs = "str";
    };
    path = {
      name = "path";
      params = {
        absolute = true;
        inStore = null;
      };
    };
    pathLike = {
      name = "path";
      joinsAs = "path";
      params = {
        absolute = null;
        inStore = null;
      };
    };
    number = {
      name = "either";
      joinsAs = "either";
      members = [
        "int"
        "float"
      ];
    };
  };
  # A row whose parameters are TYPES (`members`: the vocabulary's leaves it is a union of) states
  # them at the completion, over the completed leaves `completed`, under the alternatives role's
  # payload key; every other row is its own. A members row therefore answers `? params` too, with
  # parameters that are not data: every `? params` reader asks `? members` FIRST (`types.nix`
  # `nullaryRel`, the export's `extrasAgree`), and that order is load-bearing, because the data join
  # (`joinCarriedInStatedRelation`) aborts uncatchably on a member list.
  rowOver =
    completed: row:
    if row != null && row ? members then
      row
      // {
        params.${roleSpelling.alternatives.payloadKey} = map (k: completed.${k}) row.members;
      }
    else
      row;
  # The functor names a row publishes (`attrsWith`, `deferredModuleWith`, `str`, `path`, …): a
  # completed record publishing none was completed under no row, so re-completing it loses nothing.
  rowFunctorNames = builtins.listToAttrs (
    map (r: {
      inherit (r) name;
      value = null;
    }) (builtins.attrValues embeddings)
  );
  # Whether `t` is a record this boundary completed under a row and still the record it completed
  # (its completion stamp holds), so re-completing it would lose the row (`types.nix` `defineType`).
  # The stamp, a cell-wise comparison of the whole record, is asked last.
  completedUnderRow =
    t:
    rowFunctorNames ? ${(t.functor or { }).name or ""}
    && builtins.isFunction (t.__typeSelf or null)
    && stampOk t;
  # Whether `other` is keyed under the name row `e` embeds in: the one place a relation asks it.
  keyedUnderEmbedding = e: other: e != null && (keyOf other) == e.name;
  # The leaf row `t`'s mint reaches, read only off the record its constructor (or this boundary)
  # COMPLETED: a `//` copy keeps its base's mark while changing what that mark stands for, so it
  # reaches none (gen-types' completion stamp, `stampOk`, which `restamp` re-ties at the import door).
  # The stamp is asked only of a record whose mint IS a leaf's. Read by the leaf completion
  # (`default.nix` `completedLeaves`) and by the join witness (`joinRenames`).
  embedsOf =
    let
      # The leaf rows by the digest of the leaf each stands for, bound once. A vocabulary lacking a leaf
      # or minting none for it reaches no row through it, and neither does one lacking a row's MEMBER or
      # minting none for it: the row is never formed, so the leaf publishes under its own name.
      leafEmbeddings =
        let
          mintOfLeaf = k: (types.${k} or { }).__mint.minted or null;
        in
        builtins.listToAttrs (
          prelude.concatMap
            (
              k:
              let
                d = mintOfLeaf k;
              in
              if
                builtins.isString d
                && builtins.all (m: builtins.isString (mintOfLeaf m)) (embeddings.${k}.members or [ ])
              then
                [
                  {
                    name = d;
                    value = embeddings.${k};
                  }
                ]
              else
                [ ]
            )
            [
              "string"
              "path"
              "pathLike"
              "number"
            ]
        );
      embedsOf =
        t:
        if t ? carries then
          null
        else
          let
            r = leafEmbeddings.${t.__mint.minted or ""} or null;
          in
          # the record its completion produced (its stamp holds), or a `//` copy of it restating only
          # NAME-CARRIED fields (`exportClasses.nameCarried`, the fields a delta may restate, translating
          # nothing: the nixpkgs idiom `t // { description = …; }`), whose stamp holds once those are read
          # off its completion. Its check, fold and relation are its completion's, so it reaches the row
          # its mint does; a copy changing any other field (`verify`, `check`, a mint) does not.
          if
            r != null
            && builtins.isFunction (t.__typeSelf or null)
            && (
              stampOk t
              || stampOk (
                builtins.removeAttrs t exportClasses.nameCarried
                // builtins.intersectAttrs (builtins.listToAttrs (
                  map (n: {
                    name = n;
                    value = null;
                  }) exportClasses.nameCarried
                )) (t.__typeSelf null)
              )
            )
          then
            r
          else
            null;
    in
    embedsOf;
  # Two member lists agree position by position, each pair by its minted identity; pointer
  # equality is that regime's fast path (an equal record has an equal stamped mint), never a second
  # regime. A member with no mint (a foreign leaf) agrees with none of gen's.
  membersAgree =
    let
      # A completed record's mint, `null` for any other: the leaf identity a row's TYPE-valued
      # parameter is decided by (ADR-0034's MINTED regime), read under the completion stamp exactly as
      # `embedsOf` reads a leaf's, so a raw `//` copy keeping its base's mark reaches none. The stamp
      # detects a raw copy and a copy re-completed through the published `defineType`, which keeps the
      # stale stamp a copy arrives with (`keepStamp`).
      completedMintOf =
        t:
        let
          d = (t.__mint or { }).minted or null;
        in
        if isAttrs t && builtins.isString d && builtins.isFunction (t.__typeSelf or null) && stampOk t then
          d
        else
          null;
      membersAgree =
        xs: ys:
        isList xs
        && isList ys
        && length xs == length ys
        && prelude.all (
          i:
          let
            x = elemAt xs i;
            y = elemAt ys i;
            dx = completedMintOf x;
            dy = completedMintOf y;
          in
          x == y || (dx != null && dy != null && dx == dy)
        ) (prelude.genList (i: i) (length xs));
    in
    membersAgree;
  # The embedded payload: the role's key beside the embedding's fixed parameters. The one source for
  # the export's published payload and for the join (`joinCarriedInStatedRelation`).
  embeddedPayload =
    e: role: carried:
    if role == null && !(e ? params) then
      null
    else
      (if role == null then { } else { ${roleSpelling.${role}.payloadKey} = carried; })
      // (e.params or { });
  # What a partner stating its own relation (raw, or a door return stating `retainedRelation`) under
  # row `e`'s richer name offers at `role`:
  # the role's key read out of that payload, beside parameters gen does not carry. `null` where `e`
  # is no row or the partner is not stated under that name. Read only to NAME a refused pair, so
  # its reason is the element pair's, never a merge path of its own.
  embeddedOffered =
    e: role: t:
    let
      pf = t.functor or { };
    in
    if
      e == null
      || t ? carries && !(t ? retainedRelation)
      || (pf.name or null) != e.name
      || !isAttrs (pf.payload or null)
    then
      null
    else
      pf.payload.${roleSpelling.${role}.payloadKey} or null;

  roleOf =
    name: carries:
    let
      roles = attrNames carries;
    in
    if !(isAttrs carries) then
      throw (import ./carries-text.nix name "carries")
    else if length roles != 1 then
      throw (
        "gen-merge: the type `${name}' declares ${toString (length roles)} carried roles ("
        + concatStringsSep ", " (map (r: "`${r}'") roles)
        + "); a type carries exactly one, because the foreign protocol has exactly one payload slot"
      )
    else if !(roleSpelling ? ${head roles}) then
      throw (
        "gen-merge: the type `${name}' carries the role `${head roles}', which this boundary has no "
        + "foreign spelling for. Add its payload key and introspection shape, or carry a known role"
      )
    else
      head roles;

  # ── THE IMPORT ENVIRONMENT ──────────────────────────────────────────────────────────────────────
  # gen-merge meets foreign option types BY CONSTRUCTION and in two directions at once: a gen type
  # mounted in a real `lib.evalModules` can face a same-named foreign type declared for the same
  # option, and the engine itself runs unmodified foreign types when a consumer injects them. Every
  # read of a foreign record goes through this half, so the engine and the vocabulary above never
  # have to know how the other side spells anything.

  # Did this type bring a FOLD OF ITS OWN, and if so what is it? The marker is consulted because the
  # export half publishes a leaf fold for every type that lacks one: past that point the presence of
  # a fold no longer answers "is this the type's own?", and the marker records the answer at the only
  # point that knew it. Absent marker reads as `false` — right for a genuinely foreign type, which
  # owns whatever fold it published.
  #
  # A foreign fold is the foreign engine's CHECKED merge: where the type states its domain as a
  # foreign `check`, every definition passes that `check` before the fold sees it — nixpkgs
  # `mergeDefinitions`' `checkedAndMerged`. The check wraps the descriptor's OWN fold, whichever
  # spelling states it, and reaches `leafFold` only for a descriptor that states none. A `verify`
  # beside the `check` exports a gen leaf, whose `check` is curried and which the spine already
  # applies, only on a record that carries gen's check witness or completion stamp. A FOREIGN
  # record carrying a `verify` (`np.attrs // { verify }`) carries neither, and its `check` is still
  # the foreign one: `verify` judges the MERGED value, so it cannot stand in for the
  # per-definition check, and a definition outside the base reaches the raw merge as a primop error
  # no `tryEval` catches. Such a record keeps the check, refused by name as nixpkgs refuses it.
  #
  # A type whose `merge` carries `v2` is checked by the v2 PROTOCOL instead, as nixpkgs checks it:
  # its `check` is refused unless it is the coherent one the constructor shipped, and the verdict is
  # the `headError` its own merge computes, never the record's `check` (`v2Fold`), and an ad-hoc
  # `check` on one is refused by name (`adHocFold`). A submodule-bearing v2 type keeps the checked fold,
  # an ad-hoc `check` included, which is enforced as any `check` is: nixpkgs rebuilds such a type at
  # declaration (`substSubModules`), which erases the override silently, and a silent erasure is the
  # one answer this side does not reproduce (owner-ruled 2026-10-09).
  importedFold =
    t:
    # gen-types' `rewritesCheck`, restated inline for cost: a call here is an environment on every
    # leaf fold. The construction door holds this spelling to the protocol (`lib/default.nix`).
    # a met record over a v2 join judges its own definitions (`meetOf`)
    if t ? __meetJoin && isV2 t then
      v2Fold t
    else if
      !(t ? typeMergeRel)
      && t ? merge.v2
      && (t.getSubModules or null) != null
      && (t.check.isV2MergeCoherent or false)
    then
      checkedFold (
        if t.check ? __verifyProjection then t // { check = t.check.__verifyProjection; } else t
      ) (v2Fold t)
    else if
      t ? _checkWitness
      && t ? check
      && (
        t.check != t._checkWitness
        ||
          (t ? split || t ? choose)
          && !(t ? verify)
          && (t.mergeDefs.completed._checkWitness or null) != t._checkWitness
      )
    then
      checkedFold
        (if t.check ? __verifyProjection then t // { check = t.check.__verifyProjection; } else t)
        (
          # nixpkgs' `addCheck` rewrites a union's merge with its check, so only what is below it is asked
          (
            if
              t ? _mergeWitness
              && (
                t ? mergeDefs.headJudge
                || t._mergeWitness == [ ]
                || ({ merge, ... }: [ merge ] != t._mergeWitness) t
              )
              && (t._asBuilt or null) != null
            then
              constructed t
            else
              t
          ).mergeDefs or leafFold
        )
    else if (t._protoLeafMerge or false) != false then
      null
    # ★ A FOLD A GEN LEAF STATES. A gen-types record not yet completed here (its
    # `verify` and completion stamp, no gen relation) carrying the protocol's `merge` (`typedef { merge; }`)
    # folds as nixpkgs' `mergeDefinitions` folds a `mkOptionType`: each definition passes the type before
    # the fold, blamed on its file; `merge loc` must be a function before `defs` is applied; and the
    # result passes the type again, refused by name naming the type's `merge`. The caller's own throw
    # propagates as itself. The test is restated inline at `importType0`'s `checked` and the fold is
    # built on this branch only, for cost: a binding here is a thunk per process and a call an
    # environment on every leaf fold (hub perf-bench's load and alloc rows).
    else if t ? verify && t ? merge && t ? __typeSelf && !(t ? typeMergeRel) && !(isV2 t) then
      (
        loc: defs:
        let
          bad = filter (d: t.verify d.value != null) defs;
          m = t.merge loc;
          v = m defs;
          e = t.verify v;
        in
        if bad != [ ] then
          throw "gen-merge: a definition for option `${showOption loc}' is not of type `${describe t}', in `${(head bad).file}': ${t.verify (head bad).value}"
        # a functor is a function here: a caller's fold is called, never classified (gen-prelude's reader)
        else if !(prelude.isFunction m) then
          throw "gen-merge: the option `${showOption loc}' has a type `${describe t}' whose `merge', applied to the location, is of type `${builtins.typeOf m}', not a function of the definitions"
        else if e != null then
          throw "gen-merge: the option `${showOption loc}' has a type `${describe t}' whose `merge' returned a value outside it: ${e}"
        else
          v
      )
    else if adHocChecked t then
      adHocFold t
    else if isV2 t && (t.getSubModules or null) == null then
      v2Fold t
    # a foreign `check` beside a stated `admits` judges each definition with it, as the import's domain conjoins them
    # (`importedAdmits`). `modules.nix` `ownFold` restates the arm for a record stating neither `admits` nor a gen field
    else if checksDefs t then
      (if t ? admits then checkedFold (t // { check = v: t.check v && t.admits v; }) else checkedFold t) (
        importedRawFold t
      )
    else
      importedRawFold t;

  # The same type's UNCHECKED fold: the foreign engine's raw `merge`, which nixpkgs calls with no
  # check, no coherence guard and no `headError` wherever it merges outside `mergeDefinitions` — the
  # freeformType site. `checkedFold` wraps it; `v2Fold` reads the same `merge` value's `v2` half.
  importedRawFold =
    t:
    if rewritesCheck t then
      t.mergeDefs.unchecked or t.mergeDefs or leafFold
    else if (t._protoLeafMerge or false) != false then
      null
    else if checksDefs t || isV2 t then
      t.merge or t.mergeDefs or leafFold
    else if t ? merge then
      t.merge
    else
      null;

  isV2 = t: (t.merge or { }) ? v2;
  # a v2 type whose `check` is not the coherent one its constructor shipped: `type // { check = ...; }`,
  # over a type stating no module set; over a module set the override is a check, enforced as one
  adHocChecked =
    t: isV2 t && !(t.check.isV2MergeCoherent or false) && (t.getSubModules or null) == null;
  checksDefs = t: t ? check && !(t ? verify && (t ? _checkWitness || t ? __typeSelf));
  describe = t: if builtins.isString (t.description or null) then t.description else nameOf t;

  adHocFold =
    t: loc: _defs:
    throw "gen-merge: the option `${showOption loc}' has a type `${describe t}' that uses an ad-hoc `type // { check = ...; }' override, which the v2 merge protocol refuses; state the check with `addCheck' instead";

  # nixpkgs reads a v2 merge's answer through a CLOSED pattern, so an answer missing `headError` or
  # carrying anything beyond the three fields aborts there; it aborts here the same way.
  v2Result =
    {
      headError,
      value,
      valueMeta,
    }@r:
    r;

  v2Fold =
    t: loc: defs:
    # the answer destructured by v2Result's closed pattern, applied here so no slot holds it
    (
      {
        headError,
        value,
        valueMeta,
      }:
      if headError != null then
        # a record whose walk did not complete (`__stockKnot`: `true` from the B3 hold, the B4a write's lazy answer, forced
        # only here) is refused without its description. The text is spelled again in `metaGuarded`'s knot arm, and
        # `ci/tests/stock-knot-copies.nix` pins both copies
        (
          let
            k = t.__stockKnot or false;
          in
          throw "gen-merge: a definition for option `${showOption loc}' is not of type `${
            if k then nameOf t else describe t
          }'. TypeError: ${
            if k then
              "its description is not rendered: the engine's walk of the type did not complete (it nests deeper than the walk's fuel of ${toString importedTypeWalkFuel}, or the walk refused it), and the description of such a type need not terminate; nor is the stock merge's message, which renders it"
            else
              headError.message
          }"
        )
      else
        value
    )
      (t.merge.v2 { inherit loc defs; });

  # nixpkgs' v2-merge metadata for an option of type `t` over its final definitions `defs`, as nixpkgs'
  # `mergeDefinitions` builds it (`checkedAndMerged.valueMeta`): a v2 merge's own `valueMeta` with the type
  # beside it under `_internal`, and `{ }` for a merge stating no `v2`. It is served only where it is a
  # projection of the fold: a FOREIGN merge stating no `v2`, whose metadata is `{ }` whatever it folds, and a
  # FOREIGN v2 type that `importedFold` folds by this same `merge.v2` call over the fold's own definitions
  # (filed as nixpkgs files them: a default under its declaration), with nothing below it that gen's fold
  # judges beyond that call (`throughout`). Like nixpkgs' it is pre-`apply`. An ad-hoc `check` refuses here
  # as its fold does (`adHocFold`). Below a module set (`sets`) it is the same call over definitions the type's
  # `check` admits, as `importedFold` checks a module set's (`checkedFold`), and each configuration in it is the
  # merged value that call returned, behind the guard gen's fold puts on that value. Everywhere else it is refused by name (open defects under ADR-0039's parity-defect
  # rule): a record gen constructed (`own`, below) states no such metadata, below a gen record the metadata's merged
  # values would be a second evaluation without the checks gen's fold enforces there, and so would a module set
  # below an option of a configuration, whose value gen's guard folds again (`guardedAt`).
  foreignValueMeta = {
    # a record gen constructs: a completion (`__typeSelf`, a met record over a gen join among them) or a relation
    # (`typeMergeRel`); every record gen constructs states one of the two. One predicate, read here and by the engine's
    # declaration classifier; a slot of this functor rather than a binding, which the load would pay
    own = x: x ? __typeSelf || x ? typeMergeRel;
    __functor =
      self: sets: t: loc: defs:
      let
        # every type reachable through `nestedTypes` is foreign and carries no `verify`, and states no module set
        # unless `sets` admits one (its own `sets`, not the caller's: a name already interned costs no load); a
        # walk out of fuel answers `false`. A met record below the top is walked no further: the check it owes is
        # not in the metadata above it. A nested ad-hoc `check` is refused by the call itself, as at nixpkgs.
        # `attrTag`'s `nestedTypes` are option records, not types, so a v2 `attrTag` would be walked no deeper than
        # its tags.
        throughout =
          sets: fuel: x:
          isAttrs x
          && fuel > 0
          && !(self.own x || x ? __meetJoin || x ? verify || !sets && (x.getSubModules or null) != null)
          && prelude.all (throughout sets (fuel - 1)) (builtins.attrValues (x.nestedTypes or { }));
      in
      if self.own t then
        throw "gen-merge: the option `${showOption loc}' does not answer `valueMeta': its type `${describe t}' is gen-merge's own, which states no v2-merge metadata"
      # a met record over a FOREIGN join is COMPARED, so not gen's own: its metadata is its join's, with
      # the met record as its type, served only where the meet admits every definition: each passes its check, and its
      # v2 merge, if it states one, reports no `headError` (a check or `verify` owed by another declaration)
      else if t ? __meetJoin then
        if
          builtins.all (d: t.check d.value) defs
          && (!(isV2 t) || (v2Result (t.merge.v2 { inherit loc defs; })).headError == null)
        then
          (
            let
              m = foreignValueMeta sets t.__meetJoin loc defs;
            in
            if m ? _internal then
              m
              // {
                _internal = {
                  type = t;
                };
              }
            else
              m
          )
        else
          throw "gen-merge: the option `${showOption loc}' does not answer `valueMeta': a definition is rejected by its met type `${describe t}', so its v2-merge metadata would describe a value gen-merge refuses"
      else if !(isV2 t) then
        { }
      else if adHocChecked t then
        adHocFold t loc defs
      else if !(throughout false importedTypeWalkFuel t) then
        (
          let
            # the metadata walked beside the merged value the same call returned, as `guardedMeta` walks it: each
            # configuration is that value's own, its `config` the value guarded at each option's own read, and it is
            # served only once that value is (a definition the element's merge rejects, its carried `addCheck`'s
            # among them, refuses the configuration as it refuses the value); each option serves its guarded value
            # and, where no module set or gen record is below it, its own metadata
            guarded =
              m: v:
              if m ? configuration then
                m
                // {
                  configuration = builtins.seq v (
                    m.configuration
                    // {
                      config = guardedMeta m v;
                      options = options m.configuration.options;
                    }
                  );
                }
              else if m ? attrs then
                m // { attrs = builtins.mapAttrs (k: x: guarded x v.${k}) m.attrs; }
              else if m ? list then
                m // { list = prelude.genList (i: guarded (elemAt m.list i) (elemAt v i)) (length m.list); }
              # `attrListWith`: one single-key set per element in `attrListValue`, whose values, and the definitions
              # carrying them, are each element's merged value
              else if m ? attrList then
                (
                  let
                    n = length m.attrList;
                    at = i: builtins.mapAttrs (_: guardedMeta (elemAt m.attrList i));
                  in
                  m
                  // {
                    attrList = prelude.genList (
                      i: guarded (elemAt m.attrList i) (head (builtins.attrValues (elemAt m.attrListValue i)))
                    ) n;
                    attrListValue = prelude.genList (i: at i (elemAt m.attrListValue i)) n;
                    definitions = prelude.genList (
                      i:
                      let
                        d = elemAt m.definitions i;
                      in
                      d
                      // {
                        value = d.value // {
                          content = at i d.value.content;
                        };
                      }
                    ) n;
                  }
                )
              else
                m;
            options =
              o:
              if o._type or null == "option" then
                o
                // {
                  value = guardedAt o o.value;
                  valueMeta = foreignValueMeta false o.type o.loc o.definitionsWithLocations;
                }
              else
                builtins.mapAttrs (n: if n == "_module" then (x: x) else options) o;
          in
          if sets && throughout true importedTypeWalkFuel t then
            checkedFold t (
              l: d:
              let
                r = v2Result (
                  t.merge.v2 {
                    loc = l;
                    defs = d;
                  }
                );
              in
              guarded r.valueMeta r.value
            ) loc defs
            // {
              _internal = {
                type = t;
              };
            }
          else
            throw "gen-merge: the option `${showOption loc}' does not answer `valueMeta': its type `${describe t}' holds a module set or a gen-merge type, whose v2-merge metadata gen-merge does not serve from the evaluation it folds"
        )
      else
        (v2Result (t.merge.v2 { inherit loc defs; })).valueMeta
        // {
          _internal = {
            type = t;
          };
        };
  };

  # `modules.nix` `ownFold` restates this fold for a foreign leaf the engine folds, where the refusal prints its values
  checkedFold =
    t: fold: loc: defs:
    let
      # a union's own check is its checked membership; this fold names the option, so it reads membership (a defect
      # is the fold's), and through a rewritten check it defers a defect to the fold the same way
      bad = filter (
        { value, ... }:
        if
          !(
            t ? mergeDefs.headJudge
            && (t ? carries.alternatives || (t.mergeDefs.container or null) == "nullOr" && t ? carries.element)
          )
        then
          !(t.check value)
        else if t.check == t._checkWitness then
          !(t.admits value)
        else
          !(builtins.isString (constructors.union.checkedMembership t value) || t.check value)
      ) defs;
    in
    # `adHocChecked` with the coherence mark read first, on a witnessed record: the law enforces an ad-hoc override
    # as a check over a module set alone, so this fold refuses it by name, as nixpkgs' coherence guard does
    if
      t ? _checkWitness
      && !(t.check.isV2MergeCoherent or false)
      && (t.getSubModules or null) == null
      && isV2 t
    then
      adHocFold t loc defs
    else if bad == [ ] then
      fold loc defs
    # a met record names its gen join's reason for the first rejected definition, where the join states one
    # and its check is still its verify's witness; any other record's `verify` is read only past its check,
    # so a value the check rejected never reaches it (read on the refusal path only, so a fold that holds
    # pays nothing)
    else if
      t ? __meetJoin
      && t.__meetJoin ? verify
      && t.__meetJoin ? _checkWitness
      && t.__meetJoin.check == t.__meetJoin._checkWitness
      && t.__meetJoin.verify (head bad).value != null
    then
      throw "gen-merge: a definition for option `${showOption loc}' is not of the expected type: ${t.__meetJoin.verify (head bad).value}"
    # The files alone, never the values, where nixpkgs prints both: this fold is also an import's published `mergeDefs`,
    # which an outside caller may hand values nothing has read, and printing one would force it, so an abort in it could
    # not be caught where this refusal can (`ci/tests-error/definition-values.nix`). Telling the engine's own call apart
    # costs bytes on every fold (an engine-only twin, measured), so the engine's refusals here name the files too.
    else
      throw "gen-merge: a definition for option `${showOption loc}' is not of type `${describe t}', in ${
        concatStringsSep ", " (map (d: "`${d.file}'") bad)
      }";

  # ── A CHECK A FOREIGN WRAPPER STATED OVER A GEN RECORD ─────────────────────────
  # On this side a type's domain is a gen datum (`verify` | `admits`) and the published `check` is
  # derived from it; nixpkgs refines a domain on the descriptor (`addCheck t p`, `t // { check }`),
  # so a gen record so wrapped states its domain twice and the two disagree. `exportType` binds its
  # `check` once and publishes it beside `_checkWitness`, which holds the same value, so a rewritten
  # `check` is detected BY CONSTRUCTION, never by comparing functions. The protocol is gen-types':
  # `witnessedCheck` builds the pair and `rewritesCheck` is the test (owner-ruled
  # arm (ii)), and this unit defines neither. The published `check` is a
  # functor RECORD, as nixpkgs publishes its own v2 checks (`{ __functor; isV2MergeCoherent; }`, the
  # same device for the same question: was this `check` rewritten by `// { check }`?), and the
  # witness is that same record, so `==` meets one set of bindings and answers by the pointers of
  # its slots, allocating nothing per test: the test is paid on every fold, so it may cost nothing
  # per fold (hub perf-bench's `wideFreeform` and `deepSubmodule` alloc ratchets). A rewritten
  # `check` is a function (`addCheck`'s `x: t.check x && p x`) or another record's, and compares
  # unequal. A record with no witness (a foreign descriptor) is not asked. A check rewritten over the
  # bare tree is carried too: both members of its threaded fold judge it (`modules.nix` `threadedAs`),
  # though nixpkgs' own engine erases it in its rebuild. A record re-bound by selection (`t // { inherit (t) check; }`) keeps the same
  # record and reads as its own on every evaluator. Four per-fold sites restate the test inline for
  # cost (`importedFold`, `modules.nix` `ownFold` and `threadedAs`, `types.nix` `isValid`), and the
  # library's construction door holds their spelling to this test (`lib/default.nix`).

  # Whether a value is inside a record's rewritten `check` as well as its gen domain: the member
  # choice of a union asks both (`types.isValid`), and the member's fold applies it (`checkedFold`).
  admitsCarried = t: v: !(rewritesCheck t) || t.check v;

  # What value does this type supply when nothing defined it? `{ }` is "it declares none" and is a
  # different fact from `{ value = null; }`, which is a declared null.
  importedEmpty = t: if (t.emptyValue or { }) ? value then { inherit (t.emptyValue) value; } else { };

  # The empty value nixpkgs reads: the `emptyValue` of the record nixpkgs KEEPS, so a `//` over a
  # record's protocol field is honoured where nixpkgs honours it and dropped where nixpkgs drops it.
  # A declared option's record stating a module set is rebuilt by `fixupOptionType`
  # (`substSubModules` over its `getSubModules`), so the rebuild's field is read; any other record's own.
  # A record carrying no foreign field (the engine's own bound records) states its empty value in
  # gen's word alone.
  # The rebuild reaches a record only from a ROOT that states a module set: a single-element step stating none
  # (`either`, `oneOf`, a nulled copy) states none for its root too, so every record below it is the one written there.
  # This read is position-free and answers as if the root rebuilt; the record written is read where the root is known,
  # the positions an evaluation's accessor (`modules.nix` `evAt`) folds (`threadedAs`' `whenEmpty`), and
  # at the bridge, whose accessor states the answer (`rootRebuilds`). The called fold (`mergeOption`)
  # knows no root. gen's fix-up of a foreign `attrTag` root reaches a tag stating no set, and its re-mint there keeps the
  # record's own `emptyValue` (`writtenSlice`). A multi-child step (`attrTag`) states a set when any child does, so a root
  # test reaches only single-element spines.
  rebuildsRecord = t: (t.getSubModules or null) != null;
  keptEmpty =
    t:
    if t == null then
      { }
    else if !(t ? emptyValue) then
      t.whenEmpty or { }
    else if t ? whenEmpty && rebuildsRecord t then
      importedEmpty (t.substSubModules t.getSubModules)
    # the record's own field, read as it is: its readers ask `? value` and `.value` alone
    else if t.emptyValue ? value then
      t.emptyValue
    else
      { };

  importedDeprecation = t: t.deprecationMessage or null;

  # A type's HEAD JUDGEMENT over a definition set: `null` when it takes them
  # whole, else why not. It is what nixpkgs' `merge.v2` reports as `headError` beyond the pointwise
  # check: a gen record states it beside its fold (`mergeDefs.headJudge`, published by the union
  # constructors), a foreign v2 type answers through its own `headError`, and any other type judges
  # no further than its definitions one by one.
  #
  # Staged by binding time: every arm tests the type alone, so the reader takes `t` and returns the judge. A caller's
  # `importedHeadJudge t loc defs` then applies it in one call, and where the judge is the member's own
  # `mergeDefs.headJudge` a nested union's judgement spends no frame per hop on the reader.
  importedHeadJudge =
    t:
    if t ? carries && (t.mergeDefs.container or null) == "unique" && t ? carries.element then
      loc: defs:
      if builtins.length defs != 1 then
        null
      else
        let
          refusal = importedHeadJudge t.carries.element loc defs;
        in
        if refusal != null then
          refusal
        else if t ? verify then
          rebuildClosed.guard.refuses t loc defs ((t.merge.__verifiedMerge or t.merge) loc defs)
        else
          null
    else if t ? verify && (!(t ? typeMergeRel || t ? __typeSelf) || t ? carries) then
      # a `verify` copy the choice cannot ask per definition (a foreign record's, whose verify judges the merged value):
      # its own head judgement, then its verify on the merged value, which the choice asks whole as nixpkgs asks a
      # member's `headError`
      loc: defs:
      (
        let
          r =
            if isV2 t then
              v2Result (t.merge.v2 { inherit loc defs; })
            else
              # a form-C copy's merge reads its verify itself and throws on a rejected value: the judgement reads
              # its base merge (`__verifiedMerge`) and asks the verify below, so a rejection is a reason the
              # choice moves on from, not a throw inside it
              {
                headError = null;
                value = (t.merge.__verifiedMerge or t.merge) loc defs;
              };
        in
        if t ? mergeDefs.headJudge && t.mergeDefs.headJudge loc defs != null then
          t.mergeDefs.headJudge loc defs
        else if r.headError != null then
          r.headError.message or "a definition is not of the member's type"
        else
          rebuildClosed.guard.refuses t loc defs r.value
      )
    else if
      t ? mergeDefs.headJudge
      && !(
        t ? _mergeWitness
        && (
          if t ? mergeDefs.headJudge then
            t.merge != t._mergeWitness
          else
            ({ merge, ... }: [ merge ] != t._mergeWitness) t
        )
      )
    then
      t.mergeDefs.headJudge
    else if t ? mergeDefs.headJudge && !(judgesItself t) then
      if (t._asBuilt or null) != null then importedHeadJudge (constructed t) else t.mergeDefs.headJudge
    else if isV2 t && (!(t ? typeMergeRel) || judgesItself t) then
      loc: defs:
      if t ? _mergeWitness && constructors.union.refusesPast loc defs t then
        importedHeadJudge (constructed t) loc defs
      else
        (v2Result (t.merge.v2 { inherit loc defs; })).headError.message or null
    else
      _: _: null;

  # The value predicate, as a gen-shaped one. A gen leaf's own `check` is CURRIED and must never be
  # applied as `v -> bool`, which is why `verify` is preferred rather than merely tried first.
  # A foreign `check` is the domain, conjoined with an `admits` the record states beside it; a gen
  # leaf's curried `check` (beside `verify` and gen's witness or stamp, `checksDefs` restated inline) is not, and its
  # `verify` is.
  importedAdmits =
    t:
    if t ? check && !(t ? verify && (t ? _checkWitness || t ? __typeSelf)) then
      if t ? admits then (v: t.check v && t.admits v) else t.check
    else if t ? verify then
      (v: t.verify v == null)
    else
      null;

  # What this type wraps AT A GIVEN ROLE, whichever spelling it uses to say so. A gen type answers
  # from its own `carries`; a foreign one from the carrying spellings `statedRoles` reads, the one
  # source the import fills `carries` from. Never from its functor payload: a payload is what a type
  # offers to MERGE on (`importedOffered` below), not what it carries.
  importedCarried =
    role: t: if t ? carries then t.carries.${role} or null else (statedRoles t).${role} or null;

  # What this type OFFERS TO MERGE ON at a given role: the parameter of the relation it merges by.
  # A gen type's relation is derived from its `carries`, so it offers what it carries; a type that
  # crossed STATING its own relation offers that relation's payload, which is not what it carries
  # (a refinement carries its base's element and offers nothing); a foreign one offers its functor
  # payload. A payload is read WHOLE and in its role's own shape, or it offers nothing.
  importedOffered =
    role: t:
    let
      payload =
        if t ? retainedRelation then
          t.retainedRelation.functor.payload or null
        else if t ? carries then
          null
        else
          (t.functor or { }).payload or null;
      key = roleSpelling.${role}.payloadKey;
    in
    if t ? carries && !(t ? retainedRelation) then
      t.carries.${role} or null
    else if payload == null || attrNames payload != [ key ] || payloadRole payload != role then
      null
    else
      payload.${key};

  # WHERE A TYPE DECLARES ITS ELEMENT, as the prefix it hands the element's declaration answer when
  # asked at `prefix`. The type is rebuilt over a probe element whose declaration answer IS the
  # prefix it was asked at, so the type's own `declares` states the path segment it adds: `attrsOf`
  # answers `prefix ++ [ "<name>" ]`, `listOf` `prefix ++ [ "*" ]`, a nullable `prefix` itself. No
  # name is consulted, so a wrapper this unit has never heard of answers for itself. `null` when the
  # type carries no single element or states no rebuild.
  #
  # ★ ONLY A GEN RECORD'S `recarry` REBUILDS IT. A raw foreign record states no rebuild, and its
  # functor payload is what it offers to MERGE on: handing that back to its constructor with the
  # element swapped would read the payload to learn where the record carries, which the payload does
  # not say (`importedCarried`). Such a record answers `null`, a position it does not state.
  #
  # THE PROBE IS NOT A TYPE RECORD: it has no `_type`, `name`, `check` or `merge`. A `recarry` that
  # reads its element when it is BUILT (rather than when it merges) throws here, and the warm read
  # that asked throws with it where cold serves. None of gen's element carriers does. The cost is
  # one type rebuild and one `declares` call per ask, paid by the identity walk once per declared
  # container position (per entry inside a registry element); a leaf never reaches it.
  importedElementPrefix =
    t: prefix:
    let
      probe = {
        substructure = {
          declares = p: p;
          modules = null;
          rebuild = _m: null;
        };
        getSubOptions = p: p;
      };
      rebuilt =
        if t ? carries && t.carries ? element && t ? recarry then t.recarry { element = probe; } else null;
    in
    if rebuilt == null then null else (importedSubstructure rebuilt).declares prefix;

  # WHETHER A FOREIGN TYPE HOLDS ITS MODULE SET AT ITS OWN POSITION, read off the declaration it hands
  # back when asked at `prefix`. `getSubModules` says which module set a type is built from, not where
  # its instances sit: nixpkgs' `listOf`/`attrsOf`/`attrListOf`/`functionTo` forward their element's
  # set, and `coercedTo` its final type's. The foreign protocol stamps every option record it builds
  # with its `loc`, so the placement is stated by the declaration stratum itself: the set sits at
  # `prefix` iff some option of `decl` is located at `prefix` followed by its own path in `decl`. A
  # container's options sit one placeholder segment below (`*`, `<name>`, `<function body>`) and none
  # qualifies. An option record stating no `loc` states no placement. `any`, not the first leaf: a
  # freeform submodule's `_freeformOptions` sits below its placeholder beside options that sit at
  # `prefix`.
  importedHeldAt =
    prefix: decl:
    let
      go =
        rel: d:
        if isAttrs d && (d._type or null) == "option" then
          (d.loc or null) == prefix ++ rel
        else
          isAttrs d && prelude.any (k: go (rel ++ [ k ]) d.${k}) (attrNames d);
    in
    go [ ] decl;

  # EVERY TYPE THIS ONE WRAPS, flattened, whichever vocabulary states it — a role may carry one type
  # or a positional list of them, and the foreign side says the same thing in its introspection alias.
  # For a walker that only wants to reach the wrapped types (the portable-subset lint's `functionTo`
  # scan is the consumer) this is the whole question, and asking it here is what keeps the alias's
  # name out of the walker.
  importedWrapped =
    t:
    let
      roles =
        if !(isAttrs t) then
          { }
        else if t ? carries then
          t.carries
        else if evaluatesOwnRoles t then
          { }
        else
          t.nestedTypes or { };
    in
    # A change to this flatten changes declaredWrapped with it.
    if isAttrs roles then
      prelude.concatMap (v: if isList v then v else [ v ]) (prelude.attrValues roles)
    else
      throw (import ./carries-text.nix (nameOf t) "carries");

  # Does this element have a substructure of its own to substitute INTO? Presence, not truthiness — a
  # container rebuilding over a module set passes the set to its element, and an element with nothing
  # to substitute into rebuilds unchanged rather than aborting on a missing attribute. A bare
  # parametric constructor is not a record at all and has none, which is the true answer for it.
  importedRebuilds = t: isAttrs t && (t ? substructure || t ? substSubModules);

  # The three sub-protocol answers, as gen's `substructure`. A type that answers none of them is a
  # leaf and gets a leaf's three answers — it declares nothing, it has NO module-set concept (which
  # is what `null` says, and the only thing it says), and it has nothing to rebuild.
  # ── THE SPINE: A FORWARDING CONTAINER'S MODULE SET AND DECLARATIONS, WITHIN FUEL ─
  # A one-element container answers `getSubModules` and `getSubOptions` with its element's, the
  # second under the segment it adds. Both are observations of the TYPE, with no value to consume, so
  # on a cycle through containers alone (`r = nullOr (listOf r)`, contractive, so every value
  # observation of it serves) the forward never meets a node that answers for itself, and nixpkgs'
  # twin diverges on the same reads. The walk follows each forwarding step within the walk's fuel and
  # REFUSES BY NAME at exhaustion: neither `null` (no module set) nor `{ }` (no declarations) is
  # available there, since either is a silent wrong answer for a finite chain that deep over a
  # submodule. The first node that does not forward (a submodule, a union, a leaf, an unrecognised
  # foreign record) answers from its own substructure, as before.
  #
  # TWO KINDS OF STEP, AND ONLY ONE IS AN ANSWER. A gen container's step (`substructure.forward`, the
  # segment it adds on its way to `carries.element`) IS its answer, stated as data, so the walk answers
  # for it. A stock foreign record that forwards both reads to one element (a `sameValue.foreignForwarding`
  # row stating `spine`) is stepped for TERMINATION ONLY: once the rest of its chain is shown to bottom out,
  # the record answers for itself, so one whose sub-protocol was overridden after construction answers
  # its override, as nixpkgs' own container over it does. A cycle that crosses the import boundary on
  # every lap is bounded, because each crossing is a step of the same walk.
  #
  # ★ THE PRICE, STATED: a FINITE chain of more than `importedTypeWalkFuel` forwarding steps below a
  # container is refused on these two reads where it was answered, and so is a cycle passing through a
  # stock foreign container whose override stops forwarding (base answered the override). Both are
  # refusals by name. The finite chain is refused where nixpkgs serves it: an open defect (ADR-0039
  # rule 1). ★ THE ESCAPE HATCH (S2's posture): a record whose `substructure`
  # states no `forward` answers for itself, so stating a container's substructure ends the walk there.
  # So does one stating `forward` but carrying no element (a `carries` given by hand over a constructed
  # container): a container is told by what it carries, and its own substructure,
  # which its fold reads, is its answer.
  forwardStep =
    e:
    if !(isAttrs e) then
      null
    else if e ? substructure then
      if e.substructure ? forward && e ? carries.element then
        {
          name = nameOf e;
          element = e.carries.element;
          seg = if e.substructure.forward == null then [ ] else [ e.substructure.forward ];
        }
      else
        null
    else
      let
        n = (e.functor or { }).name or null;
        r = if builtins.isString n then sameValue.foreignForwarding.${n} or null else null;
        element =
          if r != null && r.forward != null then (e.nestedTypes or { }).${r.forward} or null else null;
      in
      # its row rides along unforced: a result that builds no field of its own costs no thunk per step
      if isAttrs element then
        {
          inherit element;
          row = r;
        }
      else
        null;
  # ── WHICH DECLARED POSITION AN ELEMENT A FOREIGN REBUILD HANDS BACK IS FOLDED AT ──────────────────
  # Does a type forward its `getSubModules` to a nesting type's module set: a chain of forwarding steps
  # (`forwardStep`, a gen container's or a stock one's) ending at a nesting type? nixpkgs locates a module
  # set only there (`mergeOptionDecls`), and a union forwards none (`either', `oneOf'). Walked by steps,
  # never by reading `getSubModules`, which refuses past the walk's fuel.
  forwardsModuleSet =
    t:
    isNesting t
    || (
      let
        st = forwardStep t;
      in
      st != null && forwardsModuleSet st.element
    );
  # ── A CARRIAGE GEN CANNOT READ ─────────────────────────────────────────────────
  # A gen type's `carries` states what it wraps by role, written by its constructor beside the `recarry`,
  # `substructure` and fold it states over the same parameter, and the readers below take the role they ask
  # for as present. A `carries` stated by hand (a `//` over a constructed type, or a descriptor's own) can
  # state another role, none, or a value that is not a set. Where such a read has an answer of the record's
  # own it serves it (`forwardStep`); where it has none the read itself refuses by name, catchably, rather
  # than aborting on a missing attribute: `roleOf`, `importedWrapped`, `joinRenames`, and each constructor's
  # `recarry` (`types.nix`, and `evalModuleTree`'s in `modules.nix`), one text written at each. Only a read
  # that would abort is guarded.
  forwardSpentRefusal =
    field: name:
    "gen-merge: cannot read `${field}' of the option type `${name}': its element chain forwards through "
    + "more containers than the walk's fuel (${toString importedTypeWalkFuel}), as a cycle through "
    + "containers alone does and as a finite chain nested that deep does. Close a cycle through a "
    + "union (either, oneOf) or a submodule, which answer for themselves; nest a finite chain less "
    + "deeply";
  # Does the chain from `e` reach a node that answers for itself within `fuel`? `true`, or the refusal.
  spineEnds =
    field: fuel: e:
    let
      st = forwardStep e;
    in
    if st == null || !(st.row.spine or true) then
      true
    else if fuel <= 0 then
      throw (forwardSpentRefusal field (st.name or e.functor.name))
    else
      spineEnds field (fuel - 1) st.element;
  spineModules =
    fuel: e:
    let
      st = forwardStep e;
    in
    if st == null || !(st.row.spine or true) then
      # the module set the record states (`sameValue.modules`, spelled in place)
      (if e ? getSubModules && e.getSubModules == null then null else (importedSubstructure e).modules)
    else if fuel <= 0 then
      throw (forwardSpentRefusal "getSubModules" (st.name or e.functor.name))
    else if e ? substructure then
      # a gen container answers its own `getSubModules = null` (a nulled copy), asked once the rest of its chain is
      # shown to bottom out, as a stock container's override is
      (rest: if rest != null && e ? getSubModules && e.getSubModules == null then null else rest) (
        spineModules (fuel - 1) st.element
      )
    else
      builtins.seq (spineEnds "getSubModules" (fuel - 1) st.element) (importedSubstructure e).modules;
  spineDeclares =
    fuel: e: prefix:
    let
      st = forwardStep e;
    in
    if st == null || !(st.row.spine or true) then
      (importedSubstructure e).declares prefix
    else if fuel <= 0 then
      throw (forwardSpentRefusal "getSubOptions" (st.name or e.functor.name))
    else if e ? substructure then
      spineDeclares (fuel - 1) st.element (prefix ++ st.seg)
    else
      builtins.seq (spineEnds "getSubOptions" (fuel - 1) st.element) (
        (importedSubstructure e).declares prefix
      );

  importedSubstructure =
    t:
    if t ? substructure then
      t.substructure
    else
      {
        # A field read only in its protocol's shape: a `getSubOptions` that cannot be called states
        # no declaration, and calling it would abort where the fold never reads it. Callable is a
        # lambda or a functor set, as the foreign protocol's own reader calls it.
        declares =
          let
            g = t.getSubOptions or null;
          in
          if isFunction g || (isAttrs g && g ? __functor) then g else (_prefix: { });
        modules = t.getSubModules or null;
        rebuild = t.substSubModules or (_m: null);
      };

  # THE WARM IDENTITY WALK'S READ OF WHAT A TYPE DECLARES, handed the type and its
  # `importedSubstructure`. Every type answers its own `declares`, except a raw foreign record whose
  # `getSubOptions` is a functor set reaching no function (gen-prelude's `applicability`, verdict
  # `false`): that field is the docs read alone, since nixpkgs' value path never reads it and an
  # instance's declarations are those of the module set the record states. So the walk reads the
  # record's rebuild over that set (`substSubModules`), as nixpkgs' declaration merge holds it
  # (`evalSingleOptionDecl`, `fixupOptionType`) and as `fixupModuleSets` reads a redeclared option,
  # each module located as `mergeOptionDecls` hands it (`attrTag`'s rebuild destructures
  # `{ _file, imports }`), at nixpkgs' label for a module stating no file (`unknownModule`): a type
  # record states no location, and the unmodified record's own modules read the same label. A rebuild
  # that states no callable declaration (no `substSubModules`, or one returning no type record) is not
  # read: the record's own field is called, the class the walk read before.
  # Only a `false` verdict takes the rebuild, the builtin tested first, as `importedOwnSubstructure`
  # guards its rewritten rebuild: a chain the verdict's fuel does not reach is applied as given.
  importedWalkDeclares =
    let
      importedWalkFile = "<unknown-file>";
      importedWalkDeclares =
        t: sub:
        # a stated `substructure` first, binding nothing: a gen record or a door copy pays the call alone
        if t ? substructure then
          sub.declares
        else if !((t.getSubOptions or null) ? __functor) then
          sub.declares
        else if (prelude.applicability t.getSubOptions).verdict != false then
          sub.declares
        else
          let
            rebuilt = sub.rebuild (
              map (m: {
                _file = importedWalkFile;
                imports = [ m ];
              }) sub.modules
            );
          in
          if isAttrs rebuilt && (rebuilt ? substructure || isFunction (rebuilt.getSubOptions or null)) then
            (importedSubstructure rebuilt).declares
          else
            sub.declares;
    in
    importedWalkDeclares;

  # The rebuild of a nesting type for an option-group declared beneath it (nixpkgs'
  # `optionTreeToOption`): the type over the group's module, stating no `specialArgs`, as nixpkgs'
  # converted declaration (`submoduleWith { specialArgs = { }; }`) states none. A foreign
  # `submoduleWith` is rebuilt through its own functor with its `specialArgs` emptied, since its
  # `substSubModules` keeps them and its relation refuses two declarations sharing one; a gen type's
  # `rebuild` already joins, its relation comparing the slots the rebuild shares.
  importedGroupRebuild =
    t:
    if !(t ? substructure) && (t.functor.payload or null) ? specialArgs then
      m:
      t.functor.type (
        t.functor.payload
        // {
          modules = m;
          specialArgs = { };
        }
      )
    else
      (importedSubstructure t).rebuild;

  # A descriptor carrying a `substructure` BESIDE a callable `substSubModules` is a copy of a built
  # record (`base // Δ`), and the copy states its rebuild in one of the two fields, carrying the
  # other from the base. Which one the author overrode is read off the witness `exportType`
  # publishes beside `substSubModules` (`_substSubModulesWitness`, the check-witness pair's
  # construction): a `substSubModules` that no longer holds its witness was rewritten (gen-schema's
  # `refined`), and is the copy's own rebuild, the one nixpkgs' `fixupOptionType` calls on the outer
  # type; the `substructure.rebuild` the base's export derived it from is TIED, closed over the base
  # (`deriveType`'s note), and would drop the copy's layer. A `substSubModules` still holding its
  # witness is the base's, carried along stale, so the copy's `substructure` decides, as it does for
  # a copy that restated its rebuild there. The module set and the declarations are data, not tied,
  # and cross as carried. The fields are bound as formals, so the rebuild is the descriptor's own
  # value and the import allocates no thunk for it: this runs once per imported instance (perf-bench
  # `schemaHosts`).
  importedOwnSubstructure =
    {
      substructure ? null,
      substSubModules ? null,
      _substSubModulesWitness ? null,
      ...
    }@t:
    # gen-types' `rewritesCheck`, restated inline for cost over the rebuild's pair.
    if
      substructure != null
      && _substSubModulesWitness != null
      && t ? substSubModules
      && substSubModules != _substSubModulesWitness
    then
      # A rewritten rebuild that cannot be applied (gen-prelude's `applicability`, which follows a functor
      # to what it returns) is refused by name when it is called, where nixpkgs aborts on the same call.
      # The test is the rebuild's own thunk, so a functor's body runs only where nixpkgs calls the field,
      # over a stated module set (ADR-0039 (2), (3)). Only a `false` verdict refuses: a chain the walk's
      # fuel does not reach is applied as given, as nixpkgs applies it, since a depth refusal is barred at
      # this interface (ADR-0033); a functor returning itself therefore aborts here as in nixpkgs.
      # The builtin first: a lambda, the common rewrite, pays no call (+16 B per option without it).
      if isFunction substSubModules then
        substructure // { rebuild = substSubModules; }
      else
        substructure
        // {
          rebuild =
            if (prelude.applicability substSubModules).verdict != false then
              substSubModules
            else
              _m:
              throw (
                "gen-merge: `mkOptionType': the option type `${nameOf t}' is a copy of a built record whose `substSubModules' "
                + "is rewritten to a value that cannot be applied (not a function, nor a functor returning one). "
                + "The copy states a module set (`getSubModules'), and an option of its type is rebuilt over that set "
                + "by that `substSubModules', as in the module system it comes from. Make `substSubModules' a function "
                + "returning an option type, or state `getSubModules = null' where the copy carries no module set"
              );
        }
    else
      importedSubstructure t;

  # ── AN OPERAND'S NAME, AS A REFUSAL SAYS IT ─────────────────────────────────────────────────────
  # The one reader every refusal in this library names a merge operand through — gen's relations
  # (./types.nix), the parametric-leaf refusals (./default.nix), the declaration plane's reasons
  # (./modules.nix) and `foreignRel` below — and it lives here because this is the lowest unit all of
  # them reach. Total over anything that can arrive as a merge operand, whichever vocabulary built it.
  #
  # ★ TOTAL MEANS THE NAME IS READ, NEVER COERCED. An operand whose `.name` is not a string would
  # otherwise be interpolated, and a coercion error is not a throw: `tryEval` does not contain it, so
  # the refusal it belongs to would abort uncatchably instead of being reported. For such an operand
  # the discriminating fact is what its name IS.
  nameOf =
    t:
    if !(isAttrs t) then
      "<not a type>"
    else if !(t ? name) then
      "<unnamed>"
    else if builtins.isString t.name then
      t.name
    else
      "<a name of type ${builtins.typeOf t.name}>";

  # ── THE IDENTITY A RELATION KEYS ON ─────────────────────────────────────────────
  # A type's `name` is its VALUE VOCABULARY, the word its messages speak, and for every type a
  # constructor builds it is also the identity a relation decides on. A DERIVATION
  # (`types.deriveType`) keeps its base's name and carries its own identity in `__derivation.id`, so a
  # relation reading the name would merge it with its base and drop it silently. Every gen relation
  # that decides by identity reads it here — one total reader, as `nameOf` is for a refusal's wording
  # — and `exportType` publishes the same identity as the functor name a foreign engine keys on. On
  # a record without the datum it is the name, so nothing built otherwise moves.
  keyOf =
    x: if isAttrs x && x ? __derivation then "derivation:${x.__derivation.id}" else x.name or null;

  # ── THE NAME THAT GOVERNED ──────────────────────────────────────────────────────────────────────
  # The foreign protocol keys a redeclaration on the FUNCTOR name, not the type name (`protoTypeMerge'
  # below, and the derived `typeMerge' in `exportType'). A type derived from another keeps its base's
  # `name', the value vocabulary its messages speak, and distinguishes only its functor. So a refusal
  # naming the pair by type name alone reads "`int' and `int'" in exactly the case the functor names
  # decided, which looks like a self-contradiction. Where both operands state a functor name and the
  # two differ, this answers them, read through `nameOf'; otherwise `null' and the refusal is
  # unchanged.
  functorNamesOf =
    a: b:
    let
      functorOf =
        x: if isAttrs x && isAttrs (x.functor or null) && x.functor ? name then x.functor else null;
      fa = functorOf a;
      fb = functorOf b;
    in
    if fa == null || fb == null || fa.name == fb.name then
      null
    else
      {
        first = nameOf fa;
        second = nameOf fb;
      };

  # ── THE TYPES nixpkgs' `internalModule` DECLARES ─────────────────────────────────────────────────
  # Whether a module's re-declaration of an engine-owned `_module.<k>` states a type nixpkgs'
  # `mergeOptionDecls` merges with that module's own: `args` is `lazyAttrsOf raw`, `check` `bool`,
  # `freeformType` `nullOr optionType`. Each own type's `typeMerge` is a test of functor names (and,
  # for `attrsWith`, of `lazy`), so this reads the declared type's names in both vocabularies'
  # spellings. `specialArgs` declares no type, so every type merges there.
  moduleOwnTypeAdmits =
    k: t:
    let
      named = n: (t.functor.name or null) == n;
      elem = t.nestedTypes.elemType.name or null;
    in
    {
      args =
        elem == "raw" && (named "lazyAttrsOf" || named "attrsWith" && (t.functor.payload.lazy or false));
      check = named "bool";
      freeformType = named "nullOr" && elem == "optionType";
      specialArgs = true;
    }
    .${k};

  # The sub-options a `submodule`-typed `_module` leaf's own submodule declares at `loc`, as
  # `{ judged; options; }`. gen's `types.submodule` states a record's fields as they were declared,
  # so its records are judged by the caller as they stand. A nixpkgs record states
  # `type = unspecified` for a declaration that states none, so an explicit `unspecified` cannot be
  # told from no type there, and a nixpkgs leaf is judged by nixpkgs, as nixpkgs judges it: the
  # engine's own declarations (`own`, which of `default` and `description` each states, beside the
  # type every key but `specialArgs` declares) are read off nixpkgs' own `_module` options in the
  # same evaluation and added last to its modules, where nixpkgs adds its `internalModule`, so they
  # fold first. An owned key's record is kept only where a leaf module declares it too, so reading
  # it runs nixpkgs' `mergeOptionDecls` over both. What that leaves the caller is the fields the
  # engine itself runs; a merged type is not one of them, so the `unspecified` one is taken off.
  moduleLeafSubOptions =
    own: t: loc:
    if t ? carries then
      {
        judged = false;
        options = t.getSubOptions loc;
      }
    else
      let
        ownModule = {
          _file = "<the engine's own _module options>";
          options = builtins.mapAttrs (
            k: fields:
            {
              _type = "option";
            }
            // builtins.intersectAttrs (
              if k == "specialArgs" then fields else fields // { type = true; }
            ) sub._module.${k}
          ) own;
        };
        sub = (t.substSubModules (t.getSubModules ++ [ ownModule ])).getSubOptions loc;
      in
      {
        judged = true;
        # Per key, so a reader of one key forces one record; `null` where no leaf module declares it.
        options = builtins.mapAttrs (
          k: _:
          if length sub.${k}.declarations == 1 then
            null
          else if sub.${k}.type.name == "unspecified" then
            builtins.removeAttrs sub.${k} [ "type" ]
          else
            sub.${k}
        ) own;
      };

  # ── THE DECIDABILITY PRE-CHECK THE FOREIGN MERGE IS GUARDED BY ──────────────────────────────────
  # A foreign `typeMerge` recurses through its own structure and bounds nothing: `types.json` is
  # self-referential, so `json.typeMerge json.functor` unfolds forever and dies with
  # `stack overflow; max-call-depth exceeded` — an interpreter error, NOT a `throw`, which escapes
  # `builtins.tryEval` and kills the evaluation rather than refusing. gen cannot bound a call once it
  # is inside foreign code, so the only available construction is to decline to make it: ask whether
  # the structure bottoms out BEFORE handing it over, and answer `null` — this binding's documented
  # "not mergeable" — when it does not.
  #
  # The walk is `lib/lint.nix`'s shipped `scanType` over the same accessor, deliberately: same
  # `importedWrapped`, same fuel shape, same named refusal at exhaustion. `importedWrapped` is the
  # boundary's own question ("what types does this one wrap"), answering `carries` for a gen record
  # and `nestedTypes` for a foreign one, so the walk asks in gen's vocabulary and not in nixpkgs'
  # spelling. It terminates by construction at `fuel` — a visited-set cycle guard is not available
  # here, because Nix has no reference equality and `==` on two distinct self-referential values
  # diverges the same way.
  #
  # ★ THE PRICE, STATED: a FINITE type nested `importedTypeWalkFuel` or more containers deep is
  # refused where an unguarded merge would have answered. The deepest real family measured in
  # nixpkgs' own vocabulary is 2, so the constant carries 16x headroom; raising it is a one-constant
  # change and this is the only site that states it. Its readers include this pre-flight, which is
  # also the gen relation's at each of its entries (`lib/modules.nix` `relationMerge`,
  # `exportType`'s `typeMerge` and `binOp`), and the spine (`spineModules`, `spineDeclares`).
  importedTypeWalkFuel = 32;
  # a record declaring the record it `wraps` (a wrapper owed whole, gen-schema `refined`) is parameterised by
  # that record: its constructor and parameters are the wrapped record's, its own check stays owed. Bound
  # once here, not per meet, so a meet allocates nothing for it.
  wrappedBase = t: if t ? wraps && isAttrs t.wraps then wrappedBase t.wraps else t;
  # THE MEET OF A WRAPPER WITH ITS OWN BARE BASE IS THE WRAPPER'S TO ANSWER: `w` declares the record it `wraps`,
  # `t` declares none and is of that record's key, so `t` is the unrefined form of `w`'s parameters and its own
  # relation knows nothing of what `w` adds. The wrapping operand's relation is asked instead, with `t` as its
  # partner, and it asks its base's relation for the base join (gen-schema `refined`).
  wrapsKeyOf = w: t: w ? wraps && isAttrs w.wraps && !(t ? wraps) && keyOf (wrappedBase w) == keyOf t;
  # A record whose retained author relation states one nullary functor (no `payload`, no `wrapped`) named as the record's
  # own key: nixpkgs' decider keys it by that functor name and gen's leaf relation by the type name, and here the two are
  # one, so a redeclaration step need not ask its relation (`lib/modules.nix` `bandedLeaves`). Of the functor, `name` and
  # `payload` are what nixpkgs' decider reads of the same operand, and `wrapped` what import reads of one stating `binOp`
  # (`functorRefusal`).
  retainsOwnKey =
    t:
    (t.retainedRelation.functor.payload or null) == null
    && (t.retainedRelation.functor.wrapped or null) == null
    && (t.retainedRelation.functor.name or null) == keyOf t;

  importedDecidable =
    let
      go =
        fuel: t:
        if !(isAttrs t) then
          true
        else if fuel <= 0 then
          false
        # A gen nesting type's relation unions module SETS and descends into no type, so the walk
        # stops there as it does at a foreign record evaluating its own roles: its carried modules
        # are not types and are not forced (the gen relation's pre-flight).
        else if evaluatesOwnRoles t || isNesting t then
          true
        # A gen record carrying its element alone (a one-element container) steps straight to it, the
        # node `importedWrapped` would list alone, without building that list (the
        # walk is the gen relation's pre-flight on every redeclaration, so its per-level constant is
        # paid there). A record with more than one role takes the general arm.
        else if t ? carries.element && attrNames t.carries == [ "element" ] then
          go (fuel - 1) t.carries.element
        # A record that wraps nothing (no `carries`, no `nestedTypes`) is a leaf, decidable at once:
        # `importedWrapped` would answer `[ ]` for it, so the walk answers without building that list
        # (every declared-type fold step asks this of both operands). `{ }` stands on
        # the left as in `importType0`: `==` first asks whether its LEFT operand is a derivation, which
        # would force a `nestedTypes.type` member the general arm does not force first.
        else if !(t ? carries) && { } == (t.nestedTypes or { }) then
          true
        else
          all (go (fuel - 1)) (importedWrapped t);
    in
    go importedTypeWalkFuel;

  # ── A RECORD WHOSE `nestedTypes` IS AN OUTPUT OF ITS OWN EVALUATION ─────────────
  # nixpkgs' `submoduleWith` states `nestedTypes = optionalAttrs (freeformType != null) { … }` with
  # `freeformType = base._module.freeformType`, `base` the type's own module set evaluated with NO
  # definitions. Any read of that field, even `? elemType` or `== { }`, is a checked `evalModules` of
  # a set complete only once the definitions and the other declarations join it, and nixpkgs never
  # takes it: the read refuses "option does not exist" where nixpkgs yields the value. So no walk
  # reads it. The record's one role stays the module set, read off `getSubModules` (`readRoles`), and
  # what `nestedTypes` states crosses as `unroledNested`, an unforced thunk (`importType`).
  #
  # ★ THE RIDER'S ONE EXCEPTION (ADR-0014, owner-ruled 2026-10-01): the record is recognised by its
  # payload stating `modules` (the parameter set it MERGES on is a module set, so its roles are a
  # function of that set) AND by stating its module set in a carrying spelling (`getSubModules`), for
  # LAZINESS ONLY. What it carries is never read off the payload. `getSubModules` is read only once
  # the payload test holds: a container forwards it to its element, and is never asked.
  #
  # ★ THE GEN RECOGNISER, outside the rider (it reads no payload): a record stating
  # `carries.moduleSet` in gen's own carrying spelling states `nestedTypes` as a function of that set
  # too (a gen submodule's freeform is its module set evaluated, and gen-merge's import of a nixpkgs
  # submodule keeps that field as `unroledNested`), so a copy re-entering this door (gen-schema's
  # `refined`, a `//` wrapper, a second `mkOptionType`) is recognised by the one presence test and
  # its role stays the carried module set. ADR-0033's first clause: the door never consumes the
  # in-flight evaluation of the set the type is part of. At the sites that read `carries` first
  # (`importedWrapped`, `declaredWrapped`, `statesWrapped`, the identity walk's `roles`) it changes
  # nothing; it acts at `readRoles`, `importedDecidable` and `importType`'s `unroled` test, refusal
  # and publish.
  #
  # ★ THE STATED RESIDUE: a record stating both and ALSO a static role in `nestedTypes` is served as
  # a module set with that role unread (no test that leaves `nestedTypes` unread can separate it);
  # one whose payload states no `modules`, or which states no `getSubModules`, is not recognised and
  # keeps the operand-alone evaluation and its refusal. "Served" holds for an HONEST record only: a
  # recognised record answers `importedDecidable` without a walk, so its own `typeMerge` runs
  # unguarded, and a hand-built one recursing through itself overflows the stack uncatchably where
  # the fuel refused it by name. What its `freeformType` wraps is unread too: a gen nesting type
  # there evaluates standalone through the bridge, and the lint does not scan it. The gen recogniser
  # carries the same price: a hand-built record stating `carries.moduleSet` is served as a module set
  # with any static `nestedTypes` role unread, and one stating no sub-protocol, refused by name before
  # as a carrier missing `getSubModules`, is served with its `carries.moduleSet` crossing unvalidated.
  evaluatesOwnRoles =
    t:
    (t ? carries.moduleSet)
    || (
      !(t ? carries)
      # nixpkgs' own guard first (`fixupOptionType`: `getSubModules or null == null`), the field its read forces; the
      # payload is read only of a record stating a module set (forcing inclusion)
      && (t.getSubModules or null) != null
      && ((t.functor or { }).payload or null) ? modules
    );

  # ── NESTING-NESS, AND THE TWO PREDICATES THAT READ IT ─────────
  # A NESTING TYPE is one whose value is a nested module tree: it states that tree as data (`nests`,
  # the module set and arguments its nested evaluation takes) and folds through the evaluation's
  # accessor (`mergeDefs.threaded`, the sibling of its called fold). ONE binding, read by every reader of
  # "is this a nesting type" but `canNest`, whose walk spells the same two presence tests inline because a
  # call per visit is its cost (ADR-0032); a change here changes `canNest`'s first arm with it, and
  # `ci/tests/cannest-readings.nix` compares the two live. A record carrying `nests` WITHOUT the sibling is not one,
  # whatever it copied: gen-schema's `refined` over a submodule keeps `nests` and loses the sibling,
  # and its fold is the copied exported `merge`. Presence only, so it forces nothing.
  isNesting = t: t ? nests && t ? mergeDefs.threaded;

  # MAY this type nest? The dispatch and key-walk predicate: a type that is nesting, or wraps one
  # at any depth, through what it declares it wraps: `declaredWrapped`'s reading, which the import refusal's
  # walk calls, spelled inline here (with `isNesting` and the module-set test of `evaluatesOwnRoles`) in the
  # same order and binding no list a branch does not read, because a call per visit is the walk's cost
  # (ADR-0032). The two predicates agree on what a record wraps only while the two texts read the same fields
  # in the same order, so a change to either reading changes the other with it: `ci/tests/cannest-readings.nix`
  # compares this walk with one over `declaredWrapped` and `isNesting` live, and `ci/tests/cannest-walk.nix`
  # pins its answers. Bounded by the
  # same fuel as `importedDecidable`, and `true` AT EXHAUSTION: a wrong `true` costs a walk over
  # types that carry no nesting (each falls back to its own fold), where a wrong `false` would send a
  # nesting option down the called path, whose nesting element refuses. Of the two, `true` is the
  # answer whose failure is visible. It is NOT the import refusal's predicate (`declaresNesting`,
  # below), which answers the same question with the opposite posture at exhaustion.
  #
  # ★ TWO FIELDS THE WALK READS ON A RECORD, NEITHER AN AUTHOR EXTENSION POINT:
  #   - `canNest`, a BOOL, read at any fuel as the record's answer. `postFold` stamps its element's answer there at the
  #     whole fuel (`types.nix`), and that bool is the walk's answer at that record by definition, not a fuel-exact
  #     cache. Any other type stating a bool is read as written, as it always was; an attrset there is refused by the
  #     evaluator (`expected a Boolean`), as it always was. Only that existing bool behaviour is supported.
  #   - `importedTypeWalkFuel`, the answer the ENGINE holds on a record `homedAt` returned as it is: `{ }` (`true`) or
  #     `{ fuel = h; }` (`false` at height `h`), the only two shapes the engine writes and the only two read; any other
  #     attrset there is refused by name. A type stating one of the two is read as the engine's own, where the base
  #     lib ignored the field: a forged answer is trusted, accepted under "errors, not forgery" for a name no author
  #     surface states.
  #
  # `canNestWith` is the walk with its reading of a stated bool supplied: `canNest` reads it as written, and `homedAt`'s
  # hold reads it as a throw (`statedUnread`), so a walk that meets one fails and the rebuild holds nothing.
  canNest = canNestWith (t: t.canNest);
  canNestWith =
    stated:
    let
      go =
        fuel:
        let
          # The walk one fuel level down, held once per level for the life of the library instance and shared by
          # every visit at this fuel, so a visit with a child allocates neither `go (fuel - 1)` nor `fuel - 1`. Its
          # price is fixed: +1 thunk at canNest's first force and up to +2 per level the walk reaches, the floor of
          # any shared recursive builder, held as an authorized rise under ADR-0032's bench-rise criterion (ledger
          # amendment 2026-10-07). Spelling it back as `go (fuel - 1)` at each use moves no answer, so no answer
          # cell reds, and costs about 2.3M thunks on a large NixOS host; the process plane's counts are its oracle.
          next = go (fuel - 1);
        in
        t:
        if !(isAttrs t) then
          false
        else if t ? nests && t ? mergeDefs.threaded || t ? __threadedForeign || t ? __openForeign then
          true
        # a `canNest` a record states (above): `postFold`'s stamp, or an author's bool, read as written
        else if t ? canNest then
          stated t
        # AN ANSWER THE ENGINE HOLDS, on a record `homedAt` returned as it is and under a name of the engine's own
        # (`importedTypeWalkFuel`: the fuel this walk needs there), so a `canNest` a type states is read as before
        # and never as this: `{ }` for `true`, `{ fuel = h; }` for `false` at height `h`. The walk is monotone in its
        # fuel: exhaustion answers `true`, and a `false` walked to its leaves answers `false` with any more. So a held
        # `true` (found at the whole fuel) is the walk's answer at any fuel it meets the record with, and a held
        # `false` answers `false` with at least its height left and its exhaustion `true` below, as the walk does
        # walking the record (`ci/tests/cannest-held.nix` compares the two at every fuel). Read without forcing the
        # height at the whole fuel, where it never exceeds it: `fuel != importedTypeWalkFuel` is a forcing guard only,
        # on which no answer depends, so no answer cell reds if it is dropped (the process plane's counts are its
        # oracle). The key walk (`threadedForeignWith`) does not read it
        else if t ? importedTypeWalkFuel then
          (
            if t.importedTypeWalkFuel == { } then
              true
            else if t.importedTypeWalkFuel ? fuel then
              fuel != importedTypeWalkFuel && fuel < t.importedTypeWalkFuel.fuel
            else
              throw "gen-merge: the option type `${nameOf t}' states `importedTypeWalkFuel', the walk's answer the engine holds, in a shape the engine does not write; it takes `{ }' or `{ fuel = <height>; }' and is not a field a type states"
          )
        # what the record declares it wraps (`declaredWrapped`), read inline in its order; a leaf binds nothing
        else if t ? carries then
          (
            let
              wrapped = importedWrapped t;
            in
            wrapped != [ ] && (fuel <= 0 || prelude.any next wrapped)
          )
        else if
          ((t.getSubModules or null) == null || !(((t.functor or { }).payload or null) ? modules))
          && { } != (t.nestedTypes or { })
        then
          (
            if isAttrs t.nestedTypes then
              (
                let
                  vs = prelude.attrValues t.nestedTypes;
                in
                if prelude.any isList vs then
                  (
                    let
                      wrapped = prelude.concatMap (v: if isList v then v else [ v ]) vs;
                    in
                    wrapped != [ ] && (fuel <= 0 || prelude.any next wrapped)
                  )
                else
                  fuel <= 0 || prelude.any next vs
              )
            else
              throw (import ./carries-text.nix (nameOf t) "carries")
          )
        else if t ? elemType then
          fuel <= 0 || next (statedRoles t).element
        else
          false;
    in
    go importedTypeWalkFuel;

  # Does this container's element chain end at a leaf? `canNest`'s `false`, read off the record by presence: each level
  # carries one element and states no other role and no nesting (`nests`, `__threadedForeign`), and the last element
  # declares nothing it wraps, read as `declaredWrapped` reads it and in its order (`carries`, then `nestedTypes` unless
  # the record evaluates its own roles, then `elemType`). Operators only, so the option root that asks it walks
  # nothing. Its fuel is `canNest`'s, spent the same way: a container reached with none left answers `false`, where
  # `canNest` answers its exhaustion `true`, so a chain too deep for the walk is handed to the walk. `false` on any
  # record it cannot read this way: the walk then answers. It reads the `element` role and refuses the two other
  # named ones (`alternatives`, `moduleSet`); a hand-built `carries` stating a role outside the vocabulary beside
  # `element` is read as its element chain, which is what every gen container's fold reads of it.
  chainEndsAtLeaf =
    let
      go =
        fuel: t:
        fuel > 0
        && t ? carries.element
        && !(
          t ? nests
          || t ? __threadedForeign
          || t ? carries.alternatives
          || t ? carries.moduleSet
          || t ? __openForeign
        )
        && (
          !(
            t.carries.element ? carries
            || t.carries.element ? nests
            || t.carries.element ? __threadedForeign
            || t.carries.element ? __openForeign
          )
          && (
            # nixpkgs' guard first (`getSubModules or null == null`), so a leaf stating no module set is answered
            # without its functor (forcing inclusion)
            (t.carries.element.getSubModules or null) != null
            && ((t.carries.element.functor or { }).payload or null) ? modules
            || (t.carries.element.nestedTypes or { }) == { }
          )
          && !(t.carries.element ? elemType)
          || t.carries.element ? carries.element && go (fuel - 1) t.carries.element
        );
    in
    go importedTypeWalkFuel;

  # What a record DECLARES it wraps, read by the readers that already exist, with one copy: `canNest`'s walk
  # reads the same fields in the same order inline, because it visits every option the engine folds and a
  # call per visit is its cost (ADR-0032). A change here changes that inline reading with it, and
  # `ci/tests/cannest-readings.nix` compares the two live. Its roles in either vocabulary (`importedWrapped`: `carries`, else every `nestedTypes` value, so
  # `coercedTo`'s `finalType` counts), and, where it states none there, the element or members the
  # carrying spellings state (`statedRoles`, which there reaches only a top-level `elemType`). Never
  # its functor payload: a payload is what a type offers to MERGE on (`payloadOffered` below), not
  # what it carries.
  declaredWrapped =
    t:
    # Bind roles only after selecting carries or a non-empty nestedTypes this record
    # does not evaluate itself. A malformed roles value takes importedWrapped's refusal.
    # Otherwise only a top-level elemType needs statedRoles.
    # forcing inclusion: a record stating no module set (nixpkgs' guard, `getSubModules or null == null`) evaluates no
    # roles of its own, answered without its functor
    if
      t ? carries
      || (((t.getSubModules or null) == null || !(evaluatesOwnRoles t)) && { } != (t.nestedTypes or { }))
    then
      let
        roles = if t ? carries then t.carries else t.nestedTypes;
      in
      # A change to this flatten changes importedWrapped with it.
      if isAttrs roles then
        prelude.concatMap (v: if isList v then v else [ v ]) (prelude.attrValues roles)
      else
        importedWrapped t
    else if t ? elemType then
      [ (statedRoles t).element ]
    else
      [ ];

  # ★ THE DECLARED OPT-OUT (S2, RULED (i) with the escape hatch, 2026-09-27; the
  # pattern is ADR-0023's "declared opt-out as the interim"). An author states the answer the walk
  # below cannot reach by setting `declaresNesting = false` on the foreign type — the container or
  # the self-referential element, either one. It is taken at its word: that type answers `false`
  # with no walk and no fuel. THE PRICE, stated beside it: a marked type that DOES forward to a gen
  # nesting type becomes a silent standalone evaluation through the exported `merge` (OQ11 (d)'s
  # stated price, now taken by name). Only `false` is a door; any other value is refused by name
  # (a declared `true` is not an opt-in, *defaulted, reversible*). ONE text, read by `importType`
  # at construction and by the walk wherever the walk runs. The walk does not run below a gen
  # container: at a position, and for a gen-merge completion at `mkOptionType`, an element there is
  # bound as gen's own container binds it, so neither this refusal nor the payload-offer refusal
  # fires on it at construction.
  declaresNestingMarkerRefusal =
    t:
    if !(t ? declaresNesting) || t.declaresNesting == false then
      null
    else
      "gen-merge: the option type `${nameOf t}' states `declaresNesting' as "
      + (if t.declaresNesting == true then "`true'" else "a ${builtins.typeOf t.declaresNesting}")
      + "; the field is a declared opt-out and takes only `false'. A type that wraps a gen nesting "
      + "type states it by carrying that type as its element, not by this field";

  # DOES this type declare a gen nesting type as an element? The IMPORT REFUSAL's predicate (OQ11
  # (d)): a foreign container outside the recognised six that declares one cannot thread the
  # evaluation to a nested tree. Transitive over what each type declares, presence only, bounded by
  # `importedTypeWalkFuel`. The marker above is read on every type BEFORE the walk descends.
  #
  # ★ AT EXHAUSTION IT REFUSES BY NAME (S2, RULED (i)). Whether a cyclic type graph reaches a nesting
  # type is only semi-decidable, and Nix has no reference equality to find the cycle: nixpkgs'
  # `types.json` shape (`valueType = nullOr (oneOf [ str (attrsOf valueType) (listOf valueType) ])`)
  # cannot be told from a deep one. THE PRICE, stated: a recursive or fuel-deep element under an
  # unrecognised container (`uniq`, `coercedTo`, `functionTo`, …) is refused even where it would not
  # nest. The refusal names the remedy — the same three the README and AGENTS.md sections carry.
  # Depth-first with `any`, so the first exhausted path refuses and a cyclic type costs one walk of
  # the fuel, never the whole unfolded tree.
  #
  # ★ A RECORD THAT DECLARES NOTHING BUT WHOSE PAYLOAD OFFERS A NESTING ELEMENT IS REFUSED BY NAME
  # (`nestingOfferRefusal`, OQ1 arm (ii-a), *defaulted, reversible*). Its payload answers only what it
  # merges on (the 2026-09-25 ruling), so it declares nothing; its own fold would then evaluate the
  # nested tree standalone, and nothing in the record says so.
  declaresNestingAt =
    let
      # What a record's functor payload OFFERS to merge on as an element or members; `[ ]` for a record
      # with `carries`. Read only where `declaredWrapped` is empty, and only to
      # JUDGE the offer: the walk below refuses a record offering a type that declares a gen nesting type
      # while stating none (OQ1 arm (ii-a), *defaulted, reversible*), and never takes the offer as a
      # declaration.
      payloadOffered =
        t:
        let
          payload = (t.functor or { }).payload or null;
          role = payloadRole payload;
        in
        if t ? carries then
          [ ]
        else if role == "element" then
          [ payload.elemType ]
        else if role == "alternatives" then
          payload.elemType
        else
          [ ];
      # The offer refusal's text (OQ1 arm (ii-a)): a record stating no element whose functor payload
      # offers one that declares a gen nesting type, raised inside the walk with its caller's door.
      nestingOfferRefusal =
        door: loc: t:
        "${doorAt door loc}the option type `${nameOf t}' offers a type declaring a gen nesting type to merge on "
        + "(its functor payload's `elemType') but states no element it carries; a payload says what a "
        + "type merges on, not what it carries, so its fold would evaluate the nested tree standalone "
        + "and nothing would say so. State the element in `nestedTypes.elemType' or a top-level "
        + "`elemType', or state `declaresNesting = false' on the type and take that stated price";
      declaresNestingAt =
        door: loc: root:
        let
          go =
            fuel: t:
            if !(isAttrs t) then
              false
            else if t ? declaresNesting then
              (
                let
                  marker = declaresNestingMarkerRefusal t;
                in
                if marker == null then false else throw marker
              )
            else if isNesting t then
              true
            else
              let
                wrapped = declaredWrapped t;
              in
              if wrapped == [ ] then
                # presence first, inline: the walk ends at every leaf here, and the judging is paid only
                # where a payload offers an element at all. nixpkgs' guard first: an `mkOptionType` record stating
                # `getSubModules = null` offers nothing nixpkgs' read forces (forcing inclusion); a hand-rolled one
                # stating no `getSubModules` at all is judged as before
                (
                  if
                    (!(t ? getSubModules) || t.getSubModules != null)
                    && ((t.functor or { }).payload or null) ? elemType
                    && prelude.any (go (fuel - 1)) (payloadOffered t)
                  then
                    throw (nestingOfferRefusal door loc t)
                  else
                    false
                )
              else if fuel <= 0 then
                throw (
                  "gen-merge: cannot decide whether the option type `${nameOf root}' declares a gen nesting "
                  + "type as an element: its type structure nests deeper than the walk's fuel ("
                  + toString importedTypeWalkFuel
                  + "), as a self-referential element does. Wrap the element in a recognised container "
                  + "(attrsOf, lazyAttrsOf, listOf, nullOr, either, oneOf), declare no gen nesting element, "
                  + "or state the answer with `declaresNesting = false' on the type"
                )
              else
                prelude.any (go (fuel - 1)) wrapped;
        in
        go importedTypeWalkFuel root;
    in
    declaresNestingAt;

  # ── RE-HOMING: A STOCK FOREIGN CONTAINER, RECOGNISED (F2 elaboration, RULED "take (i)") ───────
  # Which of gen's own containers a foreign record IS, as `{ container; element; }` (or `{ container
  # = "either"; alternatives; }`), or `null` when it is none of the six. RECOGNISED on the functor,
  # the relation the record merges by; its element or members read from the carrying spellings
  # (`statedRoles`), never from the payload, and a record stating none is not recognised. Keyed on the functor NAME
  # and the payload's KEY SET, as nixpkgs spells them: `attrsOf` and `lazyAttrsOf` are one
  # `attrsWith` discriminated by `lazy`, and `oneOf` is `either`s nested to the LEFT (nixpkgs folds
  # it with `foldl'`). A non-default `placeholder` is unrecognised, because gen's container has none
  # and would silently change what introspection reports (*defaulted, reversible*). The constructors
  # live above this unit, so this answers the recognition and the rebuild over gen's own
  # constructor happens where they are in scope.
  #
  # ★ A STOCK CONTAINER WHOSE OVERRIDE NIXPKGS' MOUNT KEEPS IS NOT RECOGNISED (below).
  # The stated price (owner, 2026-09-25: an overridden `merge` cannot be told from the stock
  # one, and is re-homed silently) stands only where the test below does not tell the override: there
  # the record is still re-homed and loses the override silently, an open defect.
  # A record the test does tell threads, and its `declAt` is refused by name, the price
  # the owner states (2026-10-09: `declAt` kept → refused). The classes are
  # enumerated below.
  #
  # ★ A RECOGNISED RECORD WHOSE PAYLOAD OFFERS A DIFFERENT ELEMENT THAN IT STATES IS REFUSED BY NAME
  # (`rehomeDisagreementRefusal`, OQ2 arm (b), *defaulted, reversible*): it would carry one type and
  # merge on another, whether or not it is then re-homed, so it is refused before `canNest` is asked
  # (asking `canNest` first would let a record stating `str` over a nesting payload fold standalone,
  # silently). A stock record states one value in both places (`rehomeAgreed`).
  importedRehomeAt =
    let
      # A recognition `r` of `t`, or the disagreement refusal where its payload offers another element
      # than the carrying spelling states. Two elements are the same type when their `check` and `merge`
      # are the same closures: a stock record states one value in both places, so the two are
      # pointer-equal there, and two separate constructions differ. Only those two slots are compared,
      # never the records whole: `==` on two distinct type records forces every attribute, and a
      # self-referential `description` (nixpkgs' `types.json` shape) then recurses uncatchably; a
      # compared record's `type` would be forced as well. `closuresOf` is not used here: it filters the
      # export fields by `isFunction`, which forces that same `description`.
      rehomeAgreed =
        let
          # The re-homing disagreement's text (OQ2 arm (b)): the record, both statements, and the way out.
          rehomeDisagreementRefusal =
            door: loc: t:
            "${doorAt door loc}the option type `${nameOf t}' states "
            + (if (statedRoles t) ? alternatives then "its members" else "its element")
            + " in a carrying spelling and offers a different one to merge on in its functor payload's "
            + "`elemType'; it would carry one type and merge on another, so no reading of it is the type it "
            + "states. State the same type in both";
          slots =
            x:
            builtins.intersectAttrs {
              check = null;
              merge = null;
            } x;
          same = a: b: isAttrs a && isAttrs b && (slots a == slots b);
          rehomeAgreed =
            door: loc: t: r:
            if door == recognitionDoor then
              r
            else
              let
                offered = t.functor.payload.elemType;
              in
              if
                (
                  if r ? alternatives then
                    isList offered
                    && length offered == 2
                    && same (elemAt offered 0) (elemAt r.alternatives 0)
                    && same (elemAt offered 1) (elemAt r.alternatives 1)
                  else
                    same offered r.element
                )
              then
                r
              else
                throw (rehomeDisagreementRefusal door loc t);
        in
        rehomeAgreed;
      importedRehomeAt =
        door: loc: t:
        # the functor's name is read in place at each test, never bound, and everything else is bound only past the
        # name test: a door asks this of every foreign record stating an element, so a binding ahead of it is paid per
        # instance. `t.functor.name or null` is `(t.functor or { }).name or null`: `or` answers a missing or
        # non-attrset `functor` alike
        if
          !(isAttrs t)
          || t ? carries
          || !(
            (t.functor.name or null) == "attrsWith"
            || (t.functor.name or null) == "listOf"
            || (t.functor.name or null) == "nullOr"
            || (t.functor.name or null) == "either"
          )
        then
          null
        else
          let
            payload = t.functor.payload or null;
            keys = if isAttrs payload then attrNames payload else [ ];
            roles = statedRoles t;
          in
          # ★ AN OVERRIDE NIXPKGS' MOUNT KEEPS IS THE RECORD'S OWN FOLD (ADR-0039's serve half,
          # ADR-0025 item 1). nixpkgs folds a record by `merge.v2` where it states one and by its `merge`
          # otherwise. A record stating no `v2` whose own functor rebuilds one that states it (this lib's
          # constructor folds by v2) is a `//` override of that constructor's fold, whatever its `check` (an
          # `addCheck` or a copied `check` over the override changes nothing). nixpkgs' mount rebuilds a record
          # stating a module set through its own `substSubModules` (`fixupOptionType`, and every stock
          # container's rebuild below it), which erases an override the rebuild does not forward. A record
          # stating a module set whose rebuild forwards the override is therefore not one of the six: it threads
          # (`threadedForeign`) and its own merge folds it, as nixpkgs' does. Asked inline, last, and only of a
          # record the payload test recognises; the functor and the rebuild only of a record whose merge states
          # no `v2`. NOT DETECTED, OPEN DEFECTS, each re-homed and losing its override
          # silently: (1) an override spelled in `merge.v2` (the record states a `v2`, as the stock one does),
          # `addCheck`-wrapped or not; (2) any override on a release whose constructor states no `v2`: every
          # container on nixpkgs 25.05, and `nullOr` on nixos-25.11 and nixos-26.05; (3) an `either` or `oneOf`,
          # which states no module set and so cannot thread: unrecognised, it would refuse the
          # override that preserves the value (`t // { merge = loc: defs: t.merge loc defs; }`) where re-homing
          # serves it.
          if
            (t.functor.name or null) == "attrsWith"
            &&
              keys == [
                "elemType"
                "lazy"
                "placeholder"
              ]
            && payload.placeholder == "name"
            && roles ? element
            && !(
              !(isV2 t)
              && isV2 (t.functor.type t.functor.payload)
              && isList (t.getSubModules or null)
              && !(isV2 (t.substSubModules t.getSubModules))
            )
          then
            rehomeAgreed door loc t (
              roles
              // {
                container = if payload.lazy then "lazyAttrsOf" else "attrsOf";
              }
            )
          # listOf and nullOr test alike and are spelled apart, so the `container` each states is a constant, not a thunk
          else if
            (t.functor.name or null) == "listOf"
            && keys == [ "elemType" ]
            && roles ? element
            && !(
              !(isV2 t)
              && isV2 (t.functor.type t.functor.payload)
              && isList (t.getSubModules or null)
              && !(isV2 (t.substSubModules t.getSubModules))
            )
          then
            rehomeAgreed door loc t (roles // { container = "listOf"; })
          else if
            (t.functor.name or null) == "nullOr"
            && keys == [ "elemType" ]
            && roles ? element
            && !(
              !(isV2 t)
              && isV2 (t.functor.type t.functor.payload)
              && isList (t.getSubModules or null)
              && !(isV2 (t.substSubModules t.getSubModules))
            )
          then
            rehomeAgreed door loc t (roles // { container = "nullOr"; })
          else if (t.functor.name or null) == "either" && keys == [ "elemType" ] && roles ? alternatives then
            rehomeAgreed door loc t (roles // { container = "either"; })
          else
            null;
    in
    importedRehomeAt;
  importedRehome = importedRehomeAt null null;

  # THE RECOGNITION DOOR: asked through it, `importedRehomeAt` answers its recognition and never
  # judges the payload's offer (`rehomeAgreed`), so it refuses nothing. The type-time mark
  # (`mayFoldNested`) asks through it, so the mark's foreign arm is the exact complement of what
  # re-homing recognises: ONE recognition, and a stock-named record whose payload or statement it
  # does not recognise is threaded, and is marked. A door rather than a second binding, so
  # re-homing's own call pays nothing for it (`homedAt` asks per position).
  recognitionDoor = "the type-time mark";

  # A refusal's opening: the door and the option where the caller named them (R6), as
  # `nestingImportRefusal` opens; bare where it asked the interface directly.
  doorAt =
    door: loc:
    if door == null then
      "gen-merge: "
    else
      "gen-merge: `${door}'${if loc == null then "" else " at option `${showOption loc}'"}: ";

  # ── HOMING: WHAT A TYPE BOUND TO A POSITION FOLDS AS ──────────
  # The type itself when it is gen's own — it states `carries`, is a nesting type, or is a checker
  # stating `verify` — and gen's own container when it is one of the six stock foreign containers
  # (`importedRehome` above) and MAY nest or holds an owed copy (a stock container over no nesting
  # element and no owed copy keeps its own fold: re-homing buys a tree to thread to, or a fold that reads
  # the copy's `verify`, and nothing else, *defaulted, reversible*), rebuilt over
  # gen's constructor with its elements homed in turn, lazily,
  # so a self-referential stock type is unfolded only as deep as a fold reaches. Otherwise the type
  # itself — UNLESS IT DECLARES A GEN NESTING ELEMENT. Then the container outside the six is
  # rebuilt through its own `substSubModules` so the evaluation threads to the nested tree
  # (`threadedForeign`), and where that rebuild does not state the element it
  # is THE IMPORT REFUSAL, by name, before any fold is taken. `door` names what the caller
  # invoked (R6): `evalModuleTree` at the engine's sites, which also carry the option's `loc`,
  # and `mkOptionType` at `importType`, which keeps the refusal (`importType`).
  #
  # ★ THE STATED PRICE OF THE IMPORT REFUSAL (owner, 2026-09-25): a foreign container that
  # forwards to a gen nesting type it does NOT declare is unobservable, and becomes a silent
  # standalone evaluation through the bridge (`bridge`, below). So does a type carrying the declared
  # opt-out `declaresNesting = false`, by name.
  homedAt =
    let
      # A foreign container re-homing does not recognise, rebuilt by its own functor over its element completed,
      # and restricted by its own `check` as every foreign rebuild is (`carryBy`). A record
      # whose functor rebuilds nothing but whose merged value is typed by the copy itself (nixpkgs `coercedTo`'s
      # `finalType`) keeps its own fold, its merged value restricted by the copy completed, as gen's spine
      # restricts a merged value by its `verify`; one whose copy is on its coercion side alone (`coercedType`)
      # keeps it too, a definition it coerces restricted by that side completed, so a definition the copy
      # rejects is refused by name where the stale `check` would coerce it. Under a container that side
      # completed reads its head alone, as `coercedTo` reads a check copy's there (both engines). Any other
      # owing record is refused by name: a container's `check` reads its head alone (nixpkgs' and gen's
      # alike), so no predicate over a merged value reaches a copy below one; that is a `finalType` holding
      # the copy under a container, and a record outside the stock vocabulary whose `nestedTypes` hold one.
      # A record holding only copies whose `check` was rewritten is folded as it is: its fold reads the
      # check they state.
      completedOver =
        let
          # an owed copy whose `check` is still its completion's witness, so a foreign fold reads its base's domain
          # alone; a copy whose `check` was rewritten (the published door's, or an author's) states its own
          staleCopyAt = copyAt (x: replacesVerify x && !(rewritesCheck x));
          owedCopyRefusal =
            door: loc: t:
            "${doorAt door loc}the option type `${nameOf t}' wraps a copy of a type with a changed `verify', and gen cannot confirm that this fold enforces it. "
            + "State the condition with the stock `types.addCheck' on the original type instead of `verify'; "
            + "it is asked of each definition, before they are merged. "
            + "For a submodule, or a type that holds one outside `either' and `oneOf', put the condition on the submodule's own options.";
          completedOver =
            door: loc: t:
            let
              e = carriedAt "element" t;
              x = if e == null then null else rebuiltOverAt "element" (completedElement door loc e) t;
              final = t.nestedTypes.finalType or null;
              coerced = t.nestedTypes.coercedType or null;
            in
            if isAttrs x && x ? merge && x ? check then
              # the record's own empty value rides on its functor's rebuild, as its check does: the functor rebuilds the
              # constructor, not a `//` over it (nixpkgs `nonEmptyListOf`'s `{ }` over `listOf`'s)
              carryBy false t (if t ? emptyValue then x // { inherit (t) emptyValue; } else x)
            else if e == null && replacesVerify final && !(owedCopyAt coerced) && t ? merge then
              # a container copy as the final type: what is below it is judged on the value the fold built
              if
                ((final.getSubModules or null) != null || { } != (final.nestedTypes or { }))
                && rebuildClosed.pending.copied final
              then
                rebuildClosed.guard.marked t
              else
                valueRestrictedBy (completedElement door loc final) t
            else if e == null && owedCopyAt coerced && !(owedCopyAt final) && t ? merge then
              coercionRestrictedBy (completedElement door loc coerced) t
            # nixpkgs `attrTag`: its functor rebuilds it over its tags, each tag's type completed
            else if t ? functor.payload.tags && builtins.isFunction (t.functor.type or null) then
              carryBy false t (
                t.functor.type {
                  tags = builtins.mapAttrs (
                    _: o: if isAttrs o && o ? type then o // { type = completedElement door loc o.type; } else o
                  ) t.functor.payload.tags;
                }
              )
            # the stock owner judges a copy at demand, along the record's frontier, and walks no type for it
            else if door ? stock && t ? merge.v2 then
              frontierCompleted loc t
            else if prelude.any staleCopyAt (declaredWrapped t) then
              throw (owedCopyRefusal door loc t)
            # a stock module set below a v2 record no rebuild above reaches (`either`, `coercedTo`, `attrListOf`): its fold
            # kept, its value guarded through the metadata that fold returned, which records the member it chose
            else if t ? merge.v2 then
              metaGuarded t
            else
              t;
        in
        completedOver;
      # A child every walk of `homedAt` ends at answering `false`: it states nothing it wraps or offers
      # (`statesWrapped`), no nesting, no answer of its own, no `verify`, and it is neither an option record nor a stock
      # submodule. `canNest` stops at it at its role reading, whose test is `statesWrapped`'s (same fields, same order);
      # `copyAt` needs an owed copy, an option record or something wrapped; `declaresNestingAt` needs the marker,
      # nesting, something wrapped or a payload `elemType`; `guardedAmong` an owed copy or a stock submodule; the held
      # height something wrapped or a held answer.
      plainLeaf =
        e:
        isAttrs e
        && !(
          statesWrapped e
          || e ? nests
          || e ? __threadedForeign
          || e ? canNest
          || e ? importedTypeWalkFuel
          || e ? declaresNesting
          || e ? verify
        )
        && (e._type or null) != "option"
        && !(isStockSubmodule e);
      # `canNest`'s walk with a stated bool read as a throw, for the hold on a re-homed record (`homedAt`)
      statedUnread = canNestWith (_: throw "gen-merge: a stated `canNest' bool, read by the hold's walk");
      # The left reader returns a private selector. False reads the type, true asks
      # whether this call rebuilt an either. A type supplied by a caller, including
      # a copy of a previous result, never carries that permission.
      left = go true;
      go =
        pair: door: loc: t:
        # a record holding `importedTypeWalkFuel` in a shape the engine writes (`{ }` or `{ fuel = h; }`) is homedAt's own
        # output (no other code writes it), and homing is idempotent there: it passed every test below, which read the
        # type alone (`ci/tests/homed-idempotent.nix`); a record stating another shape is walked, and `canNest` refuses it
        # by name, as before. Idempotence holds for an UNCHANGED, engine-internal record: no public accessor hands one out
        # (an option's `type` is the declared record, and the import door writes none: `hold`), and a `//` copy that
        # rewrites its payload keeps the field and is returned as it is, as a `//` copy of a re-homed record (`carries`) is
        if
          !(isAttrs t)
          || t ? verify
          || t ? carries
          || t ? __threadedForeign
          || t ? __openForeign
          || t ? importedTypeWalkFuel && (t.importedTypeWalkFuel == { } || t.importedTypeWalkFuel ? fuel)
          || isNesting t
        then
          (
            # a stock record stating its own `verify` keeps its fold, what is below it judged (`rebuildClosed.guard.stated`); the
            # public door hands its record out to nixpkgs' engine too, so it lays nothing
            if
              t ? verify
              && !(t ? typeMergeRel && !(t ? mergeDefs.unchecked) || t ? __guardedSubmodule || isNesting t)
              # a leaf is answered here, by presence
              && ((t.getSubModules or null) != null || { } != (t.nestedTypes or { }))
              && (door != "mkOptionType")
            then
              (
                if pair then
                  (role: if role then false else rebuildClosed.guard.stated t)
                else
                  rebuildClosed.guard.stated t
              )
            else if pair then
              (role: if role then false else t)
            else
              t
          )
        else if
          (t.getSubModules or null) == null
          && (t.nestedTypes or { }) == { }
          && !(t ? elemType)
          && (t ? getSubModules || !(((t.functor or { }).payload or null) ? elemType))
          && (t.name or null) != "submodule"
        then
          (if pair then (role: if role then false else t) else t)
        else if !(statesWrapped t) then
          (if pair then (role: if role then false else guardedSubmodule t) else guardedSubmodule t)
        else
          let
            r = importedRehomeAt door loc t;
            # what `t` declares it wraps, read once and shared by every walk below that starts at `t`
            wrapped = declaredWrapped t;
            # `canNest`'s walk with a stated bool read as a throw (`statedUnread`): it reads what `canNest t` reads, in
            # its order, up to the first stated bool. Where it answers, that is `canNest t`'s answer, and no stated bool
            # stands behind it; where it throws (a stated bool, or a refusal of the walk's own), `canNest t` is asked,
            # and raises any refusal as before. Forced only where `r` is a recognised container
            unstated = builtins.tryEval (statedUnread t);
            # ★ THE PUBLIC DOOR WRITES NO HELD ANSWER: what `importType` re-homes (`mkOptionType`, the only caller passing
            # that door) is handed out, its rebuilt elements with it, so no record on that path holds
            # `importedTypeWalkFuel`; it is walked where a walk meets it, as a record without the field is. Answers are
            # unchanged: the field only spares a walk (`ci/tests/homed-idempotent.nix`)
            # Use the former door-test slot to hold the fallback. Both readers share
            # this scope, so plain homing needs no extra value thunk or frame.
            hold =
              if
                door ? stock
                && (door != "mkOptionType")
                && r == null
                && !(builtins.tryEval (declaresNestingAt door loc t)).success
              then
                (frontierCompleted loc (
                  t
                  // {
                    importedTypeWalkFuel = if canNest t then { } else { fuel = 0; };
                    __stockKnot = true;
                  }
                ))
              else if
                (
                  # Reaching hold with r != null and unstated.success already ran canNestWith to false within fuel and
                  # with no stated canNest bool, so declaresNestingAt cannot return true and stock tryEval swallows its
                  # throws; skipping it also removes gen-added divergence on declaresNesting and leaf functor (ADR-0033).
                  if door ? stock then
                    !(r != null && unstated.success)
                    && (
                      let
                        d = builtins.tryEval (declaresNestingAt door loc t);
                      in
                      d.success && d.value
                    )
                  else
                    declaresNestingAt door loc t
                )
              then
                (
                  if
                    door ? stock
                    && !(
                      let
                        s = builtins.tryEval (threadsAt door loc t);
                      in
                      s.success && s.value
                    )
                  then
                    # B4a: a record that declares nesting it cannot thread holds, lazily, whether its declared structure
                    # exhausts the walk's fuel (`__stockKnot`, the B3 hold's field, here the answer and not `true`), read by
                    # `v2Fold`'s refusal alone: `declaresNestingAt`'s walk asked where it exhausts, a leaf ending it at any fuel,
                    # crossing a `declaresNesting` record as `describe` does. Spelled again in `metaGuarded`'s knot arm
                    # (`ci/tests/stock-knot-copies.nix`). No name is new to the file: an interned symbol costs every evaluation
                    (
                      if (door != "mkOptionType") && r == null then
                        (frontierCompleted loc (
                          t
                          // {
                            importedTypeWalkFuel = { };
                            __stockKnot =
                              let
                                go =
                                  fuel: x:
                                  isAttrs x
                                  && !(isNesting x)
                                  && (
                                    if fuel <= 0 then declaredWrapped x != [ ] else prelude.any (go (fuel - 1)) (declaredWrapped x)
                                  );
                              in
                              go importedTypeWalkFuel t;
                          }
                        ))
                      else
                        t
                    )
                  else if foreignBelow t then
                    threadedForeign door loc t
                  else
                    openForeign null null door loc (selfAnsweringOver door loc t)
                )
              # ★ A RECORD RETURNED AS IT IS HOLDS THE WALK'S ANSWER (`importedTypeWalkFuel`, read by `canNest`). A
              # recognised container's (`r`) is past the arm above only where `canNest` walked it to `false`, so it is not
              # walked again. It is held only where it is deep (an element that is not a leaf: the walk's own reading at
              # fuel 1). That predicate is a PROXY for "a walk will meet it again", not the fact: a walk over a container
              # re-homing rebuilds above it reads it at whatever fuel it has left, but a deep record at an option's root
              # (`nullOr (listOf (listOf str))`) is read again only by `modules.threadedIn`, once, and is held all the same.
              # A container over leaves costs a walk of one level, less than the copy holding it. An unrecognised
              # record is held only as a `true` (a `false` is read again only by the caller, `modules.threadedIn`, once).
              # A `false` is held as its height, the fuel its walk needs (`canNest`), unforced until a walk meets it below
              # the whole fuel; the walk answered `false`, so no nesting, held `true` or exhaustion lies below it
              else if r == null && canNest t then
                if (door != "mkOptionType") then t // { importedTypeWalkFuel = { }; } else t
              else if
                (
                  # Reaching hold past the rebuild arm with r != null means owedCopyAt already answered false for wrapped.
                  if r == null then guardedAmong wrapped else guardedAmong wrapped
                )
              then
                completedOver door loc t
              else if
                r == null
                || door == "mkOptionType"
                || !(prelude.any (
                  e: isAttrs e && !(e ? canNest) && (e ? importedTypeWalkFuel || declaredWrapped e != [ ])
                ) wrapped)
              then
                t
              else
                t
                // {
                  importedTypeWalkFuel.fuel =
                    let
                      go =
                        e:
                        if !(isAttrs e) || e ? canNest then
                          0
                        else if e ? importedTypeWalkFuel then
                          e.importedTypeWalkFuel.fuel
                        else
                          builtins.foldl' (
                            n: w:
                            let
                              m = go w;
                            in
                            if m < n then n else m + 1
                          ) 0 (declaredWrapped e);
                    in
                    go t;
                };
          in
          # ★ A WRAPPER OVER PLAIN LEAVES IS RETURNED AS IT IS, decided in one presence pass over what it declares it
          # wraps: every walk below ends at each child answering `false` (`plainLeaf`), so each arm returns `t`. A record
          # wrapping nothing is not one: only a payload offer made it wrap, and `declaresNestingAt` judges that offer. A
          # record stating an answer of its own (`canNest`, the held `importedTypeWalkFuel`, the `declaresNesting`
          # opt-out) is walked. `r` is forced first, as the first arm below forces it, so the re-homing disagreement
          # refusal is raised in the same order. A record whose element (or first wrapped type) states `carries`, `nests`,
          # roles of its own or a stock submodule's name skips the pass, which it would fail, and pays the walks alone:
          # a recognised one is not read for what it wraps before `canNest` answers
          if
            !(t ? canNest || t ? importedTypeWalkFuel || t ? declaresNesting)
            # nixpkgs' guard first: a record stating a module set is not asked its roles (forcing inclusion)
            && (
              if r != null && r ? element then
                !(
                  r.element ? carries
                  || r.element ? nests
                  || (r.element.name or null) == "submodule"
                  || (r.element.getSubModules or null) == null && (r.element.nestedTypes or { }) != { }
                )
              else
                wrapped != [ ]
                && !(
                  builtins.head wrapped ? carries
                  || builtins.head wrapped ? nests
                  || ((builtins.head wrapped).name or null) == "submodule"
                  ||
                    ((builtins.head wrapped).getSubModules or null) == null
                    && ((builtins.head wrapped).nestedTypes or { }) != { }
                )
            )
            && wrapped != [ ]
            && prelude.all plainLeaf wrapped
          then
            (if pair then (role: if role then false else t) else t)
          # an element below may owe a verify the foreign fold cannot read (`owedCopyAt`), asked only of a record
          # `canNest` walked to its end
          else if
            r != null
            && (
              (if (door != "mkOptionType") && unstated.success then unstated.value else canNest t)
              || prelude.any owedCopyAt wrapped
            )
          then
            (
              let
                check =
                  if t.check.isV2MergeCoherent or false || isV2 t then
                    t.check
                  else
                    witnessRecord t.check // { isV2MergeCoherent = true; };
                merge =
                  if isV2 rebuilt then rebuildClosed.verifiedMerge.lifted t.check rebuilt.merge else rebuilt.merge;
                rebuilt =
                  if r.container == "either" then
                    if
                      (
                        { alternatives, ... }:
                        # the module-set clause: coh exempts such a member, so opening the gate for it builds a no-op rebuild
                        !((elemAt alternatives 0).check.isV2MergeCoherent or false)
                        && ((elemAt alternatives 0).merge or { }) ? v2
                        && ((elemAt alternatives 0).getSubModules or null) == null
                        ||
                          !((elemAt alternatives 1).check.isV2MergeCoherent or false)
                          && ((elemAt alternatives 1).merge or { }) ? v2
                          && ((elemAt alternatives 1).getSubModules or null) == null
                      )
                        r
                    then
                      # ★ A DEFINITION AN INCOHERENT v2 MEMBER'S CHECK ADMITS, AT A RE-HOMED NIXPKGS `either`, IS REFUSED
                      # AS NIXPKGS' `either` REFUSES IT (ADR-0039 rule (2), narrow application): pinned nixpkgs coherence
                      # holds at the stock-host merge.v2 boundary with a gen member participating. One the member's check
                      # rejects and another member takes is served where nixpkgs refuses it, an open divergence. The member
                      # is judged by `adHocChecked`, gen's own rule, so one stating a module set keeps that rule's exemption:
                      # gen folds such a record and no stock-owned merge.v2 refusal path exists for it, which is what the
                      # exception requires. Those members (a module set, or a container over one, gen's or nixpkgs') are
                      # HELD served as they are today, not because ADR-0039 b1 licenses them.
                      let
                        coh =
                          x:
                          if isAttrs x && adHocChecked x && isAttrs (x.mergeDefs or { }) then
                            x
                            // {
                              mergeDefs = (x.mergeDefs or { }) // {
                                headJudge = l: _: adHocFold x l [ ];
                              };
                            }
                          else
                            x;
                      in
                      constructors.either (coh (homedAt door loc (elemAt r.alternatives 0))) (
                        coh (homedAt door loc (elemAt r.alternatives 1))
                      )
                    else
                      constructors.union.rebuild (left door loc (elemAt r.alternatives 0)) (
                        homedAt door loc (elemAt r.alternatives 1)
                      )
                  else
                    constructors.${r.container} (homedAt door loc r.element);
              in
              # ★ THE RECORD'S OWN `check` RIDES ON THE REBUILD: a functor rebuilds
              # the container and its element, and a refinement `{ x : F e | p x }` is not part of the
              # functor, so `addCheck` over a stock container is rebuilt away unless carried. A foreign
              # record has no witness, so a rewritten check cannot be told from the stock one; the
              # record's check is carried on every re-home, and gen's own fold applies it as a
              # rewritten check (`checkedFold`). One that reaches the nested tree reads the tree's
              # `check`, its module-value domain.
              # Stated where a fold asks it too: nixpkgs' fold reads `merge.v2`'s `headError`, never `check`, so the
              # check rides there as nixpkgs' `addCheck` places it, after the rebuild's own (`verifiedMerge.lifted`).
              # It is one lazy binding in the one update: gen's fold never asks `merge.v2`, so it pays that binding alone.
              # The rebuild is v2 where the declared record may not be (a `//` override of its `merge`), and v2-ness is
              # the declared record's: a check carried from a record that is not v2 is no ad-hoc override, so it is
              # marked coherent, as nixpkgs' protocol reads it there (`adHocChecked`). The mark is read first, so a
              # record already marked never forces its `merge`.
              # ★ A RECORD RE-HOMED FOR `canNest`'s `true` HOLDS THAT ANSWER (`importedTypeWalkFuel = { }`), so a walk over
              # the rebuild answers at once and homes none of its elements to ask; over a self-referential type (nixpkgs'
              # `pkgs.formats` value types) that walk otherwise homes element after element to its exhaustion, at every
              # level a fold re-homes. The rebuild preserves the answer: an element that nests is returned as it is or
              # threaded, a re-homed one answers as its foreign record did, and a record returned as it is holds the
              # walk's own answer or none, so the walk over the rebuild answers `true` wherever the walk over `t` did.
              # Except where that walk read a bool a record states (`canNest`, read as written), at `t` or below it: the
              # rebuild drops the bool, so such a record holds nothing and is walked, as the base lib walks it. The test
              # is `unstated`, the walk with a stated bool read as a throw, which answered the arm's `canNest t` where it
              # met none; a `false` (re-homed for an owed copy below alone) holds nothing either
              # (`ci/tests/cannest-rehomed.nix`)
              # ★ A RECORD THIS ARM WRITES AT A PRIVATE DOOR HOLDS ITS TYPE-ONLY ANSWERS (`homedTypeAnswers`): what `canNest`,
              # `containerAt` and `isNesting` answer of the record itself, each a lazy field computed by that predicate over
              # this record. None reads this record's own answers, and `containerAt`'s member test reads a member's (an
              # alternative's, never an element's: it stops at `t ? split`), so no answer reads its element's and a cycle
              # through `carries.element` cannot black-hole. The answers depend on the type alone: `loc` reaches only
              # refusal text, and every child this record carries was homed at this `loc` already. The key walk
              # (`modules.keyWalk`) and the member test read them in place of a walk per value node. Engine-internal, as
              # `importedTypeWalkFuel` is: no public accessor hands one of these records out (private door), and no engine
              # reader compares whole re-homed records or enumerates their attributes (`ci/tests/union-fold.nix`, the
              # census), so the field is seen by its readers alone. Its price is one lazy field per record this arm
              # writes, and the binding that names the record
              (
                if (door != "mkOptionType") then
                  let
                    # a union's or a nullable's slot is the record's own `merge`, a container's the rebuild's
                    homed =
                      rebuilt
                      // (
                        # A walk for a merge replaced below (`asBuilt`) asks the members as nixpkgs states them: asked of the
                        # rebuild, they would be re-homed first. So no member of gen's own, no merge below is another's
                        if
                          r.container != "either"
                          && unstated.success
                          && unstated.value
                          && !(r.element ? _mergeWitness || rebuilt ? mergeDefs.headJudge)
                        then
                          {
                            inherit check;
                            _asBuilt = null;
                            importedTypeWalkFuel = { };
                            homedTypeAnswers = answers;
                          }
                        else if r.container != "either" then
                          {
                            inherit check;
                            ${if r.element ? _mergeWitness then null else "_asBuilt"} = null;
                            ${if rebuilt ? mergeDefs.headJudge then "merge" else null} = merge;
                            ${if rebuilt ? mergeDefs.headJudge then "_mergeWitness" else null} = merge;
                            ${if unstated.success && unstated.value then "importedTypeWalkFuel" else null} = { };
                            homedTypeAnswers = answers;
                          }
                        else if unstated.success && unstated.value then
                          {
                            inherit check merge;
                            _mergeWitness = merge;
                            _asBuilt = if holdsSlot r then rebuilt._asBuilt else null;
                            importedTypeWalkFuel = { };
                            homedTypeAnswers = answers;
                          }
                        else
                          {
                            inherit check merge;
                            _mergeWitness = merge;
                            _asBuilt = if holdsSlot r then rebuilt._asBuilt else null;
                            homedTypeAnswers = answers;
                          }
                      );
                    answers = {
                      canNest = canNest homed;
                      containerAt = containerAt loc homed;
                      isNesting = isNesting homed;
                    };
                  in
                  if pair then (role: if role then r.container == "either" else homed) else homed
                else if pair then
                  (role: if role then false else rebuilt // { inherit check merge; })
                else
                  rebuilt // { inherit check merge; }
              )
            )
          else if pair then
            (role: if role then false else hold)
          else
            hold;
    in
    go false;

  # ── A VERIFY INSIDE A NIXPKGS SUBMODULE, READ WHERE NIXPKGS READS ──────────────────────────
  # A stock nixpkgs submodule's nested evaluation reads each option's `check` alone, so a `//` copy declared inside
  # it is not read there. Its merge is kept, its headError untouched, and its value served with each option guarded
  # AT ITS OWN READ (`guardedConfig`), on what nixpkgs' read of that option checks: its final definitions, before
  # `apply`, along the members nixpkgs forces. Undeclared keys are guarded at their own read, using the merged
  # value because nixpkgs publishes no definitions for them. Sibling reads inside the evaluation see its raw config.
  guardedSubmodule =
    t:
    if !(isStockSubmodule t) || t ? __guardedSubmodule then
      t
    else
      t
      // {
        __guardedSubmodule = true;
        substSubModules = m: guardedSubmodule (t.substSubModules m);
        # the stock called form reads `self.v2`, so it serves the guarded value too
        merge = t.merge // {
          v2 =
            args:
            let
              v = t.merge.v2 args;
            in
            # A configuration gen's own engine evaluated (its result alone publishes `provenance`, read by presence)
            # has judged every copy at its own fold, the same instance on the same demand: that discharges the
            # verification this guard owes, so its value is served as folded. nixpkgs' engine nested is guarded.
            if v.valueMeta.configuration or { } ? provenance then
              v
            else
              v
              // {
                value =
                  if (v.valueMeta.configuration.options._module.freeformType.value or null) == null then
                    guardedConfig (v.valueMeta.configuration.options or { }) v.value
                  else
                    rebuildClosed.guard.configuration v;
              };
        };
      };
  # an evaluated configuration's value, each option guarded at its own read; `_module` and a freeform value are
  # nixpkgs'. No binding per key or per option: each is paid on every read of every stock submodule's option.
  guardedConfig =
    opts: cfg:
    if !(isAttrs cfg) then
      cfg
    else
      builtins.mapAttrs (n: if opts ? ${n} && n != "_module" then guardedAt opts.${n} else (v: v)) cfg;
  # An option of a stock submodule's evaluation, at its read, judged only through what nixpkgs' own read of it
  # forces: the type's frontier (`frontierAt`, the members nixpkgs' `fixupOptionType` forces through
  # `getSubModules`), the `either` member nixpkgs' merge chose (`eitherChosen`), and the metadata nixpkgs' merge
  # built (`valueMeta`). A record gen completed itself (a gen leaf, a gen container) folds its own `verify`. A `//`
  # copy of one does not: its `merge` is its base's and never reads the `verify` it replaced (`replacesVerify`), so
  # it is judged as the copy, here and in `frontierCompleted`. A plain gen container states no `verify`, so it is
  # asked `? verify` first and pays no call. A copy of a gen container over a gen nesting element (`listOf
  # (submodule …)`) is reached by neither binding and is still served (an open defect).
  guardedAt =
    let
      guardedOption =
        let
          owesAtFrontier = x: replacesVerify x || isStockSubmodule x || isEither x;
          # an option whose type owes along its frontier, folded over its final definitions by the type completed there, then
          # its `apply`: the value nixpkgs' read would give, its checks those of the type as declared
          guardedOwed =
            l: ty: defs: applied: v:
            applied (foldCompleted l ty defs);
          guardedOption =
            o: t: defs: v:
            if
              !(isAttrs t) || defs == [ ] || (t ? carries && !(t ? verify && replacesVerify t)) || isNesting t
            then
              v
            # the copy itself: its `verify` over its own fold, as gen's engine applies one declared bare; nixpkgs' value kept
            # and what is below it judged as an option stating none, on the value that reads
            else if replacesVerify t then
              guardedVerify o.loc (t.verify (t.merge o.loc defs)) (
                if rebuildClosed.guard.stated t ? __guardedSubmodule then
                  guardedOption o (builtins.removeAttrs t [ "verify" ]) defs v
                else
                  v
              )
            # an owed copy, a module set or an `either` on the frontier: the option folded again over nixpkgs' final
            # definitions by its type completed along that frontier (`frontierCompleted`), then its `apply`. That fold
            # reads no option-level `check`, so an ad-hoc override (`adHocChecked`) is first judged as gen's root judges
            # the same declared type: refused by name, as at the root (`adHocFold`). Inline: a binding costs every load a
            # thunk
            else if frontierAt owesAtFrontier t then
              (
                if !(adHocChecked t) then
                  guardedOwed o.loc t defs (if o ? apply then o.apply else (x: x)) v
                else
                  adHocFold t o.loc defs
              )
            else
              v;
        in
        guardedOption;
      guardedAt =
        o: v:
        if !(isAttrs o) then
          v
        else if o._type or null != "option" then
          guardedConfig o v
        # an option over a plain leaf owes nothing: answered by presence, as `guardedOption` answers it
        else if
          o ? type.nestedTypes
          && !(o.type ? verify)
          && (o.type.getSubModules or null) == null
          && { } == o.type.nestedTypes
        then
          v
        else
          guardedOption o (o.type or null) (o.definitionsWithLocations or [ ]) v;
    in
    guardedAt;
  # the member nixpkgs' `either` merge folds these definitions by: the left one where it admits them, else the right
  # one, each asked as nixpkgs asks it (a v2 member by its merge's `headError`, which states a carried `verify`
  # (`verifiedMerge`), any other by its `check` on every definition); `null` where neither admits them (nixpkgs' own
  # refusal) or the member is itself an `either` whose choice it makes in turn
  eitherChosen =
    loc: t: defs:
    let
      l = t.nestedTypes.left;
      r = t.nestedTypes.right;
      admits =
        m:
        if isV2 m then
          (m.merge.v2 { inherit loc defs; }).headError == null
        else
          prelude.all (d: m.check d.value) defs;
    in
    # an `either` member admits exactly where one of its own members does, so it is asked by its own choice, once
    if admits l then
      (if isEither l then eitherChosen loc l defs else l)
    else if admits r then
      (if isEither r then eitherChosen loc r defs else r)
    else
      null;
  isEither = x: isAttrs x && x.name or null == "either" && x ? nestedTypes.left && !(x ? carries);
  # Does `p` hold at a record on `t`'s FRONTIER: `t`, and the members nixpkgs' `fixupOptionType` forces when the
  # option is read, through `getSubModules` (nixpkgs `lib/types.nix`: `listOf`, `attrListOf`, `attrsWith`, `nullOr`,
  # `unique`, `functionTo` forward it to their element, `coercedTo` to `finalType` and asserts on `coercedType`,
  # `attrTag` asks every tag's type)? An `either` forwards nothing, so its members are not on it; a record outside
  # that vocabulary is not walked (OPEN DEFECT: a `//` copy below a hand-rolled record whose merge reads it is served,
  # inside a stock submodule, at a value the copy's `verify` rejects).
  #
  # FORCING INCLUSION: a foreign record's `functor` is a field nixpkgs' evaluation of one declaration never forces
  # (`fixupOptionType` reads `getSubModules`; `typeMerge` reads the functor only from a second declaration), so the walk
  # first asks the record's STATED structure (`nestedTypes`, an option record read as its `type`) whether anything owed
  # at the frontier (a copy, a stock submodule, an `either`) sits below it. Where nothing does, the walk answers
  # `false` with no functor read, as nixpkgs' read leaves it; a copy reachable only through a functor's payload is
  # one nixpkgs' evaluation never reaches (ADR-0039 Not covered, read as forcing inclusion).
  frontierAt =
    let
      owesAtFrontier =
        fuel: x:
        isAttrs x
        && (
          if x._type or null == "option" then
            owesAtFrontier fuel x.type
          else
            replacesVerify x
            || isStockSubmodule x
            || isEither x
            ||
              fuel > 0
              && !(x ? carries || x ? verify || isNesting x)
              && prelude.any (owesAtFrontier (fuel - 1)) (builtins.attrValues (x.nestedTypes or { }))
        );
    in
    p:
    let
      go =
        fuel: t:
        isAttrs t
        && (
          p t
          ||
            fuel > 0
            && !(t ? carries || t ? verify || isNesting t || isStockSubmodule t)
            && prelude.any (go (fuel - 1)) (frontierOf t)
        );
    in
    t: owesAtFrontier importedTypeWalkFuel t && go importedTypeWalkFuel t;
  frontierOf =
    t:
    let
      n = (t.functor or { }).name or null;
      e = (t.functor.payload or { }).elemType or (t.nestedTypes.elemType or null);
    in
    # a container whose constructor ships a v2 merge, stating none, is a `//` override of its fold, which reads its
    # element as it chooses; it is not walked. Whether the constructor ships one is a fact of the release in hand
    # (`nullOr` ships none on nixos-26.05), so it is read off the record: nixpkgs exports its `check`
    # `isV2MergeCoherent` beside every v2 merge it ships, and a merge override keeps that check; an override of the
    # check too is told by the functor's own rebuild (`coercedTo`'s rebuilds nothing, its check states it). The row is
    # selected in place at each read: a binding for it, or an argument to a call, costs a thunk on every option's
    # frontier.
    if
      !(builtins.isString n && sameValue.foreignForwarding ? ${n})
      ||
        !(t ? merge.v2)
        # the constructor's own rebuild says whether it ships a v2 merge (`unique` ships none on 26.05 and states its
        # element's coherent check); where it rebuilds no record (`coercedTo`), the coherent check does
        && (
          let
            rb = if isFunction (t.functor.type or null) then t.functor.type t.functor.payload else null;
          in
          if isAttrs rb then isV2 rb else t.check.isV2MergeCoherent or false
        )
    then
      [ ]
    else if sameValue.foreignForwarding.${n}.reads == null then
      map (o: o.type) (builtins.attrValues (t.nestedTypes or { }))
    else if sameValue.foreignForwarding.${n}.forward == "elemType" then
      (if isAttrs e then [ e ] else [ ])
    else
      map (k: t.nestedTypes.${k}) sameValue.foreignForwarding.${n}.reads;
  foldCompleted =
    l: ty: defs:
    let
      c = frontierCompleted l ty;
      r =
        if c ? merge.v2 then
          c.merge.v2 {
            loc = l;
            inherit defs;
          }
        else
          null;
    in
    if r != null then
      (
        if r.headError != null then
          throw "gen-merge: a definition for option `${showOption l}' is not of the expected type: ${r.headError.message}"
        else
          r.value
      )
    else if prelude.all (d: c.check d.value) defs then
      c.merge l defs
    else
      throw "gen-merge: a definition for option `${showOption l}' is not of the expected type `${nameOf ty}'";
  # A type completed along its frontier only, lazily: a copy completed (`completedElement`'s copy arm, which walks
  # nothing), a stock submodule guarded, an `either` and a `coercedTo` kept and their value guarded through the member
  # nixpkgs' fold chose (`metaGuarded`), a `coercedTo` whose final member holds a copy below it judged along that
  # member (`judgedBelow`), an `attrTag` and a stock element container rebuilt by their own functor over their
  # frontier members completed, each member completed only when the rebuilt record forces it.
  frontierCompleted =
    let
      # `r`'s fold, its merged value judged along `e`'s frontier (`rebuildClosed.guard.judged`)
      judgedBelow =
        e: r:
        r
        // {
          merge = r.merge // {
            v2 =
              args:
              let
                x = r.merge.v2 args;
              in
              x
              // {
                value = rebuildClosed.guard.judged 0 args.loc e x.value (map (d: d.value) args.defs);
              };
          };
        };
      attrListVerified =
        e: t:
        t
        // {
          merge = t.merge // {
            v2 =
              args:
              let
                r = t.merge.v2 args;
                bad = prelude.foldl' (
                  acc: el:
                  if acc != null || !(isAttrs el) then
                    acc
                  else
                    prelude.foldl' (a: k: if a != null then a else judged e el.${k}) null (attrNames el)
                ) null (if isList r.value then r.value else [ ]);
              in
              if r.headError == null && bad != null then r // { headError.message = bad; } else r;
          };
        };
      frontierCompleted =
        l: t:
        if
          !(isAttrs t)
          || (t ? carries && !(t ? verify && replacesVerify t))
          || isNesting t
          || (t ? verify && !(replacesVerify t))
        then
          t
        else if replacesVerify t then
          completedElement "evalModuleTree" l t
        else if isStockSubmodule t then
          guardedSubmodule t
        else if isEither t && t ? merge.v2 then
          metaGuarded t
        else if t.functor.name or null == "coercedTo" && t ? merge.v2 then
          (
            let
              f = t.nestedTypes.finalType;
              k = t.nestedTypes.coercedType;
              # a copy below `finalType` (a container's element, an `either`'s member): the merged value judged along
              # `finalType`'s frontier, each element at its own read (`judgedBelow`, asked of `t`, which knows whether a definition
              # was coerced)
              final =
                if replacesVerify f then
                  valueRestrictedBy (completedElement "evalModuleTree" l f) t
                else if frontierAt judgedAt f then
                  judgedBelow t (metaGuarded t)
                else
                  metaGuarded t;
            in
            if replacesVerify k then
              coercionRestrictedBy (completedElement "evalModuleTree" l k) final
            else
              final
          )
        else if
          t.functor.name or null == "attrTag"
          && t ? functor.payload.tags
          && isFunction (t.functor.type or null)
        then
          carryBy false t (
            t.functor.type {
              tags = builtins.mapAttrs (
                _: o: if isAttrs o && o ? type then o // { type = frontierCompleted l o.type; } else o
              ) t.functor.payload.tags;
            }
          )
        # a v2 container with no copy on its frontier keeps its own fold, its value guarded through its metadata; one
        # holding a copy is rebuilt by its functor over its element completed, as nixpkgs rebuilds it; one whose functor
        # rebuilds nothing (`attrListOf`) keeps its fold; over a copy its readers are judged by the copy's `verify`
        else if t ? merge.v2 && !(frontierAt judgedAt t) then
          metaGuarded t
        else if frontierOf t != [ ] then
          (
            let
              x = rebuiltOverAt "element" (frontierCompleted l (head (frontierOf t))) t;
            in
            if isAttrs x && x ? merge && x ? check then
              carryBy false t x
            # `attrListOf` rebuilds nothing by its functor: its fold kept, each element's merged value judged by the copy's
            # `verify`, as gen's spine judges a merged value
            else if
              t.functor.name or null == "attrListOf" && t ? merge.v2 && judgedAt (head (frontierOf t))
            then
              attrListVerified (head (frontierOf t)) t
            else if t ? merge.v2 then
              metaGuarded t
            else
              t
          )
        else
          t;
    in
    frontierCompleted;
  # gen's own refusal of a value its declared `verify` rejects (`modules.nix`, the spine's)
  guardedVerify =
    l: e: v:
    if e == null then
      v
    else
      throw "gen-merge: a definition for option `${showOption l}' is not of the expected type: ${e}";
  # a value through the metadata nixpkgs' merge built for it: a submodule's configuration, a container's elements
  guardedMeta =
    m: v:
    if m ? configuration then
      (
        # the value first: the metadata of one whose definitions were refused may abort. `?` forces it without a call.
        # A configuration gen's own engine evaluated judged its undeclared keys there
        if
          v ? _module
          || m.configuration ? provenance
          || (m.configuration.options._module.freeformType.value or null) == null
        then
          guardedConfig (m.configuration.options or { }) v
        else
          rebuildClosed.guard.configuration {
            valueMeta = m;
            value = v;
          }
      )
    else if m ? attrs && isAttrs v then
      builtins.mapAttrs (k: x: if m.attrs ? ${k} then guardedMeta m.attrs.${k} x else x) v
    else if m ? list && isList v && length m.list == length v then
      prelude.genList (i: guardedMeta (elemAt m.list i) (elemAt v i)) (length v)
    # nixpkgs `attrListWith`: one single-key set per element, its metadata in the same order
    else if m ? attrList && isList v && length m.attrList == length v then
      prelude.genList (i: builtins.mapAttrs (_: guardedMeta (elemAt m.attrList i)) (elemAt v i)) (
        length v
      )
    else
      v;
  isStockSubmodule =
    x:
    x.name or null == "submodule"
    && x ? merge.v2
    && x ? functor.payload.modules
    && !(x ? carries || x ? verify);

  # ── A VERIFY THE FOREIGN FOLD CANNOT READ ─────────────────────────────────────────
  # A `//` copy whose `verify` no completion vouches for (`replacesVerify`) publishes its base's `check`, and
  # a foreign container's fold reads an element's `check` alone (nixpkgs `mergeDefinitions`), so below one
  # the copy's `verify` is read by no one, where gen's own fold reads it bare and under a gen container. So
  # a foreign container over such a copy, at any depth, is re-homed where re-homing recognises it, and
  # otherwise rebuilt by its own functor over its element completed (`completedOver`); one whose functor
  # rebuilds nothing is refused by name. Bounded by `importedTypeWalkFuel` and `false` AT EXHAUSTION, and
  # asked only of a record `canNest` walked to its end (`homedAt`), so it walks no more than `canNest`
  # did: a walk over a self-referential type exhausts `canNest` first, whose `true` re-homes or threads as
  # before. THE PRICE, stated: a copy below a type `canNest` cannot decide, or below a gen nesting element,
  # is not reached by this walk.
  copyAt =
    owed:
    let
      # an option record (nixpkgs `attrTag`'s tags) wraps its declared type
      go =
        fuel: t:
        isAttrs t
        && (
          owed t
          ||
            fuel > 0
            && (
              if t._type or null == "option" then
                go (fuel - 1) t.type
              else if
                !(t ? carries || t ? elemType) && (t.getSubModules or null) == null && { } == (t.nestedTypes or { })
              then
                false
              else
                prelude.any (go (fuel - 1)) (declaredWrapped t)
            )
        );
    in
    go importedTypeWalkFuel;
  owedCopyAt = copyAt replacesVerify;
  # an owed copy, or a stock submodule whose nested options may hold one (`guardedSubmodule`)
  # over what a record declares it wraps (`declaredWrapped`), read once by the caller
  guardedAmong =
    let
      guardedCopyAt = copyAt (x: replacesVerify x || isStockSubmodule x);
    in
    prelude.any guardedCopyAt;
  # Is `e` a foreign container `homedAt` completes (`completedOver`) or re-homes for an owed copy below it?
  # A gen container asks it of its element ONCE, when it is built, and folds an element so answering
  # through `homedAt` at its position, as the threaded twin homes every element (`modules.mergeDefsThreaded`):
  # its called fold otherwise hands the foreign record to the foreign fold, which reads no `verify`.
  owesThroughForeign =
    e:
    isAttrs e
    && e ? verify
    && !(e ? typeMergeRel && !(e ? mergeDefs.unchecked) || e ? __guardedSubmodule || isNesting e)
    && ((e.getSubModules or null) != null || { } != (e.nestedTypes or { }))
    && rebuildClosed.guard.stated e ? __guardedSubmodule
    ||
      isAttrs e
      && !(e ? verify || e ? carries || e ? __threadedForeign || isNesting e || e ? __openForeign)
      && statesWrapped e
      && !(canNest e)
      && guardedAmong (declaredWrapped e)
    || isAttrs e && isStockSubmodule e;
  # An element as a foreign fold must read it: an owed copy as the published door carries it, its declared
  # domain published as its `check` (`carriedCopy`), or the same domain (`copyDomain`) over a record the
  # door does not carry; any other element homed at its own position, so a foreign container below is
  # re-homed in turn.
  completedElement =
    door: loc: e:
    if !(isAttrs e) then
      e
    else if replacesVerify e then
      (
        e:
        let
          c = carriedCopy e;
        in
        (
          if c != null then
            c
          else
            e
            // {
              check =
                witnessRecord (if e ? _checkWitness && e.check == e._checkWitness then copyDomain e else e.check)
                // {
                  isV2MergeCoherent = true;
                };
            }
            // (
              if e ? merge.v2 then
                {
                  merge = e.merge // {
                    __functor =
                      self: loc: defs:
                      (self.v2 { inherit loc defs; }).value;
                    v2 =
                      args:
                      let
                        m = e.merge.v2 args;
                      in
                      m // { value = guardedVerify args.loc (e.verify m.value) m.value; };
                  };
                }
              else if e ? merge then
                {
                  merge =
                    l: defs:
                    let
                      m = e.merge l defs;
                    in
                    guardedVerify l (e.verify m) m;
                }
              else
                { }
            )
        )
      )
        # a container copy's own `verify` stands beside what its elements state (`rebuildClosed.guard.stated`)
        (
          if
            ((e.getSubModules or null) != null || { } != (e.nestedTypes or { }))
            && !(e ? typeMergeRel && !(e ? mergeDefs.unchecked))
          then
            rebuildClosed.guard.stated e
          else
            e
        )
    else
      (if door ? stock then homedAt "evalModuleTree" else homedAt door) loc e;
  # a merged value as a copy's `verify` judges it, through the `either` member nixpkgs' merge chose for it: the message
  # of the first rejection, or `null`
  judgedAt = x: replacesVerify x || isEither x;
  judged =
    e: v:
    if replacesVerify e then
      e.verify v
    else if isEither e then
      (
        let
          c = eitherChosen [ "<definition>" ] e [
            {
              file = "<definition>";
              value = v;
            }
          ];
        in
        if c == null then null else judged c v
      )
    else
      null;
  metaGuarded =
    t:
    t
    // {
      merge = t.merge // {
        v2 =
          args:
          let
            r = t.merge.v2 args;
          in
          let
            c = if isEither t then eitherChosen args.loc t args.defs else null;
          in
          r
          // {
            value =
              if c != null && replacesVerify c then
                guardedVerify args.loc (c.verify (c.merge args.loc args.defs)) r.value
              # the chosen member holds a copy or an `either` on its frontier: folded again by that member completed
              else if c != null && frontierAt judgedAt c then
                foldCompleted args.loc c args.defs
              # ★ BELOW A RECORD HOLDING `__stockKnot` (the B3 hold's `true` or the B4a write's lazy answer; presence only,
              # no walk forced), the stock fold's own refusal at a position is refused by name where the position's type exhausts
              # the walk's fuel: nixpkgs' message there renders that type's description, which need not terminate. A
              # position whose metadata states `headError` (nixpkgs `either`'s both-fail arm, the v2 protocol's channel
              # `v2Fold` reads at the root) is judged by the same walk as the B4a probe; within the fuel its value is
              # returned as it is, so forcing it raises the stock fold's own finite refusal. Every other position is
              # walked as `guardedMeta` walks it, an `attrList` element by `guardedMeta` itself. The refusal names the
              # option, not the position: a located one costs every served position below a knot a thunk and a call.
              # The walk and the text are the B4a write's and `v2Fold`'s, spelled again so no binding is added where native
              # evaluation allocates, under names the file already holds (`ci/tests/stock-knot-copies.nix` pins both copies)
              else if t ? __stockKnot then
                (
                  let
                    walk =
                      let
                        go =
                          fuel: x:
                          isAttrs x
                          && !(isNesting x)
                          && (
                            if fuel <= 0 then declaredWrapped x != [ ] else prelude.any (go (fuel - 1)) (declaredWrapped x)
                          );
                      in
                      go importedTypeWalkFuel;
                    guarded =
                      m: v:
                      if m ? headError && walk (m._internal.type or { }) then
                        throw "gen-merge: a definition below option `${showOption args.loc}' is not of type `${nameOf m._internal.type}'. TypeError: its description is not rendered: the engine's walk of the type did not complete (it nests deeper than the walk's fuel of ${toString importedTypeWalkFuel}, or the walk refused it), and the description of such a type need not terminate; nor is the stock merge's message, which renders it"
                      else if m ? headError then
                        v
                      else if m ? configuration then
                        guardedMeta m v
                      else if m ? attrs && isAttrs v then
                        builtins.mapAttrs (k: x: if m.attrs ? ${k} then guarded m.attrs.${k} x else x) v
                      else if m ? list && isList v && length m.list == length v then
                        prelude.genList (i: guarded (elemAt m.list i) (elemAt v i)) (length v)
                      else if m ? attrList && isList v && length m.attrList == length v then
                        prelude.genList (i: builtins.mapAttrs (_: guardedMeta (elemAt m.attrList i)) (elemAt v i)) (
                          length v
                        )
                      else
                        v;
                  in
                  guarded (r.valueMeta or { }) r.value
                )
              else
                guardedMeta (r.valueMeta or { }) r.value;
          };
      };
    };
  # `r`'s fold, its merged value refused by name outside `f`'s domain: `f`'s `verify` where it states one,
  # and its `check`
  valueRestrictedBy =
    f:
    restrictedBy "the merged value is outside the domain of `${nameOf f}'" (
      _: v: !((!(f ? verify) || f.verify v == null) && f.check v)
    );
  # `r`'s fold, refused by name where a definition its stale `coercedType` admits, so the fold coerces it,
  # is outside `f`'s domain (that side completed)
  coercionRestrictedBy =
    f: r:
    restrictedBy "a definition it coerces is outside the domain of `${nameOf f}'" (
      defs: _:
      prelude.any (
        d:
        r.nestedTypes.coercedType.check d.value
        && !((!(f ? verify) || f.verify d.value == null) && f.check d.value)
      ) defs
    ) r;
  # `r`'s fold, refused by name with `message` where `refuses defs value` holds
  restrictedBy =
    message: refuses: r:
    r
    // {
      merge =
        if isV2 r then
          {
            __functor =
              self: loc: defs:
              (self.v2 { inherit loc defs; }).value;
            v2 =
              args:
              let
                v = r.merge.v2 args;
              in
              if v.headError != null || !(refuses args.defs v.value) then
                v
              else
                v
                // {
                  headError.message = message;
                  # a caller of the merge alone (`uniq`'s) reads the value and no `headError`
                  value = throw "gen-merge: option `${showOption args.loc}': ${message}";
                };
          }
        else
          loc: defs:
          let
            v = r.merge loc defs;
          in
          if refuses defs v then throw "gen-merge: option `${showOption loc}': ${message}" else v;
    };

  # MAY this type be a CONTAINER NODE at an exact container's element, at its own position or
  # through a container below it? Gen's own union, or the stock foreign `either` that `homedAt`
  # re-homes as one; a split container other than a `nullOr` stating its element and the
  # attribute-keyed two (a `listOf`, another split container such as gen-aspects' `aspectsRoot`, or
  # a `nullOr` copy stating none, which `modules.containerAt` keys where read), or the stock `listOf`; an
  # `attrsOf` whose element may be a container (`mayBeContainer`), which `modules.keyedOverAt` makes
  # a node where that element would itself key over-approximately; a foreign container re-homing does not recognise (`importedRehomeAt`, asked through
  # `recognitionDoor`), which `homedAt` threads; through a gen container's element and a stock
  # foreign `nullOr`'s, which over-approximates, since `nullOr` is the one container besides a union
  # that adds no step. Read without homing, so it refuses nothing: an exact container asks it once,
  # when it is built, to decide whether its elements carry the container-node mark
  # (`types.exactThread`). The mark may over-approximate the walk's nodes, never under-approximate
  # them: the fold re-asks the walk's own predicate where the mark is set (`modules.unionNodeAt`).
  # Bounded by `importedTypeWalkFuel` and `true` AT EXHAUSTION, `canNest`'s posture: a wrong `true`
  # marks a position that folds no union, which allocates the mark and nothing else, where an
  # unbounded descent through a cycle of containers alone never returns.
  mayFoldNested =
    let
      # MAY this element be a container the key walk's `containerMemberAt` holds? The type-time
      # answer, read without homing, which over-approximates: a split container other than a `nullOr`
      # stating its element (a
      # gen union states `split`, so every union answers yes), or one looked through `nullOr`; a foreign
      # record answers yes. An `attrsOf` over such an element may be a container node at an exact
      # container's element (`modules.keyedOverAt`), so it is marked. Bounded as `mayFoldNested` is.
      mayBeContainer =
        let
          go =
            fuel: e:
            isAttrs e
            && !(isNesting e)
            && canNest e
            && (
              if e ? carries then
                (e ? split && !((e.mergeDefs.container or null) == "nullOr" && e ? carries.element))
                || (e ? carries.element && (fuel <= 0 || go (fuel - 1) e.carries.element))
              else
                true
            );
        in
        go importedTypeWalkFuel;
    in
    let
      go =
        fuel: t:
        isAttrs t
        && !(isNesting t)
        && canNest t
        && (
          if t ? carries then
            t ? choose
            || (
              t ? split
              && !((t.mergeDefs.container or null) == "nullOr" && t ? carries.element)
              && !(builtins.elem (t.mergeDefs.container or null) [
                "attrsOf"
                "lazyAttrsOf"
              ])
            )
            || (
              (t.mergeDefs.container or null) == "attrsOf"
              && t ? carries.element
              && mayBeContainer t.carries.element
            )
            || (t ? carries.element && (fuel <= 0 || go (fuel - 1) t.carries.element))
          else
            let
              r = importedRehomeAt recognitionDoor null t;
            in
            # a record re-homing does not recognise is threaded (`threadedForeign`), and is keyed where
            # read under an exact container, as a union is (`keyWalk`, `unionNodeAt`)
            r == null
            || r.container == "either"
            || r.container == "listOf"
            || (r.container == "attrsOf" && mayBeContainer r.element)
            || (r.container == "nullOr" && (fuel <= 0 || go (fuel - 1) r.element))
        );
    in
    go importedTypeWalkFuel;

  # ── THE ROOT FIX-UP: WHERE NIXPKGS REBUILDS A TYPE, GEN DOES ─
  # nixpkgs' `fixupOptionType` mounts a declared option's type as `t.substSubModules` over the
  # declaration's module set when `t.getSubModules` is non-null, and `t` otherwise, at the option's
  # ROOT only; the rebuild reaches what the root's own `substSubModules` forwards to, and nothing
  # below a container stating no module set (`either`, `oneOf`). Gen's evaluation does the same at
  # the same place, for every foreign root stating a module set:
  #   - one declaring NO gen nesting element is mounted as that rebuild, whose merge is the one
  #     served, and its own `check` rides on it (`carriedCheck`); a rebuild that is not an option
  #     type is refused by name (`rootRebuildRefusal`); the rebuild is judged before any read of the
  #     record's roles, so a copied submodule's `nestedTypes` is never forced;
  #   - one declaring a gen nesting element its marker rebuild does not thread (`threadsAt`) is
  #     mounted as that rebuild where the result declares no gen nesting element; otherwise its
  #     homing threads or refuses by name as before.
  # `site` is the caller's own record, read only past the presence tests (`isOptionRoot`). A gen
  # record (`substructure`, `carries`, `verify`, a nesting type) is gen's own fold, unchanged.
  # The mount's cost, and its measured out (gen-merge 359a36f,
  # nix/Determinate/Lix): on
  # stock submodule roots, against nixpkgs' own evaluation of the same workload, the full mount costs
  # +4.8% thunks and +2.5-3.7% bytes. The alternative, skipping the rebuild for a recognised intact
  # v2 record (`unifiedR`), is 10% cheaper than nixpkgs there, and saves nothing on `attrsOf
  # submodule`. It is not taken: it serves nixpkgs' value silently wrong over a class no witness
  # detects, any record whose `substSubModules`, `getSubModules` or functor payload differs from its
  # rebuild, an override assembled from stock parts included (`ySub // intersectAttrs {
  # substSubModules = null; } donor` reads as intact). Adopting it needs a fresh owner reading, and
  # its ADR-0025 item 1 exception must name that whole class.
  homedRootAt =
    door: loc: site: t:
    # presence first, with no binding: every option's root passes here, and a gen root or a leaf
    # pays these tests and nothing else
    if
      !(isAttrs t)
      || t ? verify
      || (t ? carries || t ? substructure) && !(reachesModuleSet t)
      || isNesting t
      # a null module set (every leaf's) answered by `==`, in place, before the list test's argument thunk
      || (t.getSubModules or null) == null
      || !(isList (t.getSubModules or null))
    then
      # the plain-leaf test: `homedLeaf` below restates it with `canNest`'s `false` arm, so change the two together
      # (`ci/tests/homed-leaf-pass.nix`, test-homed-leaf-is-the-root-as-it-is)
      if
        isAttrs t
        && !(t ? verify || t ? carries || t ? __threadedForeign || t ? importedTypeWalkFuel || t ? nests)
        && (t.getSubModules or null) == null
        && (t.nestedTypes or { }) == { }
        && !(t ? elemType)
        && (t ? getSubModules || !(((t.functor or { }).payload or null) ? elemType))
        && (t.name or null) != "submodule"
      then
        t
      else
        homedAt door loc t
    else
      # a gen root (one stating `carries`) is native-owned on the stock entry: the strip is the presence test the
      # branch above already took for every other gen vocabulary
      (if door ? stock && t ? carries then homedRootFixed "evalModuleTree" else homedRootFixed door) loc
        site
        t;
  # A plain foreign leaf: `homedRootAt` answers it unchanged and `canNest` answers false, so a declared option's site
  # takes it as declared (`modules.mergeOptionWith`).
  homedLeaf =
    t:
    isAttrs t
    && !(
      t ? verify
      || t ? carries
      || t ? substructure
      || t ? __threadedForeign
      || t ? importedTypeWalkFuel
      || t ? nests
      || t ? canNest
      || t ? elemType
    )
    && (t.getSubModules or null) == null
    && (t.nestedTypes or { }) == { }
    && (t ? getSubModules || !(((t.functor or { }).payload or null) ? elemType))
    && (t.name or null) != "submodule";
  # Does this gen record state a `mount` (a module set that crossed the `mkOptionType` door,
  # `importType`), or carry an element that does? Its root is mounted as a foreign one is. A
  # container's module set IS its element's (`listOf`, `attrsOf`, `nullOr`), so it forwards the
  # mount as nixpkgs' `substSubModules` forwards to the element's; `either` carries no element and
  # states no module set, and is never mounted. The class is re-tested on the record handed in, never
  # trusted from the door: `importedSubstructure` copies a stated `substructure` wholesale, so a
  # crossed record passed through the door again with a `verify` (gen-schema's `refined`) or with its
  # module set nulled (`// { getSubModules = null; }`) still states the mark it was given at its first
  # crossing. An ad-hoc `// { check }` over the set is mounted, its check riding on the rebuild.
  #
  # Bounded by `importedTypeWalkFuel`, and `false` AT EXHAUSTION: a cycle through containers alone
  # (`cyclic-types`) reaches no crossed record, and `mountOf` follows only a walk that found one. THE
  # PRICE, stated: a crossed record nested that many containers deep keeps its own merge, as before
  # the mount.
  crossedRoot =
    let
      go =
        fuel: t:
        isAttrs t
        && (
          t ? substructure.mount && !(t ? verify) && isList (t.getSubModules or null)
          ||
            fuel > 0
            && t ? recarry
            && t ? carries.element
            && (t.carries.element ? substructure.mount || t.carries.element ? carries.element)
            && go (fuel - 1) t.carries.element
        );
    in
    go importedTypeWalkFuel;
  # Is this record mounted: does it state a crossed module set (`crossedRoot`), or carry, through gen
  # containers alone, one that crossed or a foreign one no gen constructor built and no door crossed? nixpkgs'
  # `fixupOptionType` rebuilds a gen container over a foreign set through the root's forward,
  # `substSubModules` over the declaration's located set, so the root is mounted as one carrying a crossed
  # set is (`mountOf`), and its element's modules are located at the declaring file. Where
  # that mount is not taken (the freeform group, a rebuild declaring a gen nesting element) the root is
  # folded as before.
  #
  # ONE walk for both classes, so a chain of gen records pays `crossedRoot`'s walk and no second one: a
  # level's element is a foreign set (no `substructure`, a stated `getSubModules`), or the walk descends
  # where `crossedRoot`'s does. Every gen record states `substructure`, so the foreign test answers a gen
  # element by presence alone; the set's own `getSubModules` is asked only after, since a cyclic gen
  # chain's refuses when asked. Bounded by `importedTypeWalkFuel`, `false` at exhaustion, as `crossedRoot`
  # is.
  reachesModuleSet =
    let
      go =
        fuel: t:
        isAttrs t
        && (
          t ? substructure.mount && !(t ? verify) && isList (t.getSubModules or null)
          ||
            fuel > 0
            && t ? recarry
            && t ? carries.element
            && (
              !(t.carries.element ? substructure) && isList (t.carries.element.getSubModules or null)
              ||
                (t.carries.element ? substructure.mount || t.carries.element ? carries.element)
                && go (fuel - 1) t.carries.element
            )
        );
    in
    go importedTypeWalkFuel;
  # Is the position an OPTION ROOT? An evaluation's option (its fold's mode states the `reader`) or
  # a declared option's group; not the freeform group, whose type is no option's, nor the value-only
  # `mergeOption`'s option. nixpkgs fixes up neither.
  homedRootFixed =
    let
      isOptionRoot = site: site ? reader || site ? hostMode && site.name != "freeform";
      rootRebuildRefusal =
        door: loc: t:
        "gen-merge: `${door}' at option `${showOption loc}': the option type `${nameOf t}' states a module "
        + "set (`getSubModules'), and its `substSubModules' rebuild over that set is not an option type. "
        + "An option root stating a module set is mounted as that rebuild (fixupOptionType), here as in "
        + "the module system it comes from. Make `substSubModules' return an option type, or state `getSubModules = null' "
        + "where the type carries no module set";
    in
    let
      # The mount over a module set: the door record's own rebuild with the record's own `check` riding on
      # it (`carriedCheck`), built from the record handed in, or the container rebuilt
      # over its element's (`recarry`, the container's own rebuild over another payload). A door record
      # that is a nixpkgs container rebuilds with its element's check carried (`carriedAtDepth`), as the
      # same container declared twice does: its root's check alone is not its element's.
      mountOf =
        t: m:
        if t ? substructure.mount then
          let
            r = carriedAtDepth false t m;
          in
          if isAttrs r && r ? merge && r ? check && t ? check then
            r
            // {
              check = {
                __functor = _: x: r.check x && t.check x;
                isV2MergeCoherent = true;
              };
            }
          else
            r
        else
          t.recarry (t.carries // { element = mountOf t.carries.element m; });
    in
    door: loc: site: t:
    let
      # a foreign container is rebuilt over its element's own rebuild carrying the element's check
      # (`carriedAtDepth`); a module set's own root rebuilds as it always did
      s =
        if crossedRoot t then
          mountOf t
        else if t ? carries then
          # a gen container over a foreign set: rebuilt through its own forward, every level's owed check
          # carried, as a foreign container is (`carriedAtDepth`)
          carriedAtDepth false t
        else if t ? functor.payload.elemType then
          carriedAtDepth false t
        else if
          t ? substSubModules
          # tag-ness first, by operators alone (a primop call would allocate its argument): a payload that is a
          # type or states a carried role's key holds no options
          && t ? functor.payload
          && t.functor.payload != null
          && !(t.functor.payload ? _type || t.functor.payload ? elemType || t.functor.payload ? modules)
          &&
            rebuiltOverAt "options" {
              from = [ ];
              over =
                _: _: o: _:
                o.type;
            } t != null
        then
          carriedAtDepth false t
        else
          t.substSubModules or null;
      # the shape `mergeOptionDecls` hands a rebuild, located at the declaring file as nixpkgs locates
      # `opt.options`: the file of the declaration that carries a type, since only a typed declaration
      # contributes `getSubModules`. A site stating no declarations (the public `mergeOption`, the freeform
      # group) has none, and keeps the label nixpkgs gives a module that states no file. One binding per
      # mount; spelled inline, `_file` would allocate one thunk per module instead.
      #
      # nixpkgs locates a declaration's module set once per `mergeOptionDecls` it passes, and the declaration fold
      # is that plane's location for a loc two or more typed declarations declare (`modules.nix`
      # `fixupModuleSets`). So where the fold rebuilt the loc, the mount rebuilds over the list the fold built, not
      # over the rebuilt type's set again: each typed declaration's own set, located at its own file, in authored
      # order (a foreign `getSubModules` restates a rebuilt set in its own shape, so it is not handed back). The
      # fold rebuilt it exactly when a shadowing declaration says so (`overridden`, as the nested groups' `root`
      # reads it), two or more of its sites are typed, and the merged type states a module set (the fold's own
      # condition; it returns the merged type unrebuilt otherwise). The fold tests `sub.modules == null ||
      # sameValue.modules merged == null`, one test here: `sameValue.modules` answers `null` or `sub.modules`, so its
      # `null` is the disjunction. The typed sites are walked once per such mount,
      # and an option that shadowed nothing keeps the label's one lazy binding.
      fixed =
        if site ? overridden && site ? sitesAt then
          let
            typed = filter (x: x.decl ? type) (site.sitesAt loc);
          in
          if length typed > 1 && sameValue.modules t != null then
            let
              own = prelude.concatMap (
                x:
                let
                  ms = sameValue.modules x.decl.type;
                in
                if ms == null then
                  [ ]
                else
                  map (m: {
                    _file = x.file;
                    imports = [ m ];
                  }) ms
              ) typed;
            in
            # nixpkgs' `fixupOptionType` keeps the merged type as it is where the declarations state no module set
            # (`opt.options == [ ]`, nixpkgs d17afff): the copies' carried sets, never an empty rebuild
            if own == [ ] then t else s own
          else
            s (
              let
                file = (head (typed ++ [ { file = "<unknown-file>"; } ])).file;
              in
              map (m: {
                _file = file;
                imports = [ m ];
              }) t.getSubModules
            )
        else
          s (
            let
              file =
                let
                  f = if site ? sitesAt.file && site.sitesAt.file != null then site.sitesAt.file loc else null;
                in
                if f != null then
                  f
                else if site ? sitesAt then
                  (head (filter (x: x.decl ? type) (site.sitesAt loc) ++ [ { file = "<unknown-file>"; } ])).file
                else
                  "<unknown-file>";
            in
            map (m: {
              _file = file;
              imports = [ m ];
            }) t.getSubModules
          );
      # a functor is followed to what it returns (gen-prelude's `applicability`); only a `false` verdict is
      # unmountable, so a chain the walk's fuel does not reach is applied as nixpkgs applies it (ADR-0033)
      mountable =
        (isFunction s || (prelude.applicability s).verdict != false)
        && isAttrs fixed
        && fixed ? merge
        && fixed ? check;
      # judged on the record as written (a re-homing disagreement), then mounted as the rebuild over
      # the real module set, whose merge is the one served, the record's own `check` riding on it
      mounted =
        if
          !(t ? carries)
          || t ? substructure.mount
          || t ? retainedRelation
          || !(!(t ? check || t ? admits) || t ? typeMergeRel.exact)
          || rewritesCheck t
        then
          builtins.seq (importedRehomeAt door loc t) (
            homedAt door loc (
              fixed
              // {
                check = {
                  __functor = _: x: fixed.check x && t.check x;
                  isV2MergeCoherent = true;
                };
              }
            )
          )
        else
          fixed;
    in
    # the rebuild first, before any read of the record's own roles (never take a read nixpkgs
    # never takes): at an option root, a rebuild that is an option type declaring no gen nesting
    # element is mounted, an ad-hoc `check` riding on it as any `check` does
    if
      isOptionRoot site
      && mountable
      && !(
        if door ? stock then
          (
            let
              d = builtins.tryEval (declaresNestingAt door loc fixed);
            in
            d.success && d.value
          )
        else
          declaresNestingAt door loc fixed
      )
    then
      mounted
    else if t ? carries && !(crossedRoot t) then
      # unmounted, a gen root is folded as the record it is, as one carrying no foreign set is
      # (`modules.nix`, the presence tests before `homedRootAt`)
      t
    else if
      !(
        statesWrapped t
        && (
          if door ? stock then
            (
              let
                d = builtins.tryEval (declaresNestingAt door loc t);
              in
              d.success && d.value
            )
          else
            declaresNestingAt door loc t
        )
      )
    then
      # no gen nesting element: a rebuild that is not an option type is refused by name
      (
        if !(isOptionRoot site) then
          homedAt door loc t
        else if !mountable then
          throw (rootRebuildRefusal door loc t)
        else
          mounted
      )
    else if !(isFunction s || isAttrs s && s ? __functor) then
      homedAt door loc t
    else
      let
        threads = (
          if door ? stock then
            (
              let
                d = builtins.tryEval (threadsAt door loc t);
              in
              d.success && d.value
            )
          else
            threadsAt door loc t
        );
      in
      if threads then
        # one verdict for the root: an unrecognised container threads with it, a recognised one is
        # re-homed as before
        (
          if importedRehomeAt door loc t == null then
            if foreignBelow t then
              threadedForeignWith threads door loc (selfAnsweringOver door loc t)
            else
              openForeign (isOptionRoot site) (
                if
                  !(isOptionRoot site)
                  || site ? overridden && site ? sitesAt && length (filter (x: x.decl ? type) (site.sitesAt loc)) > 1
                then
                  null
                else
                  {
                    _file =
                      let
                        f = if site ? sitesAt.file && site.sitesAt.file != null then site.sitesAt.file loc else null;
                      in
                      if f != null then
                        f
                      else if site ? sitesAt then
                        (head (filter (x: x.decl ? type) (site.sitesAt loc) ++ [ { file = "<unknown-file>"; } ])).file
                      else
                        "<unknown-file>";
                    key = "";
                    nk = "";
                    m0 = null;
                    content = null;
                  }
              ) door loc (selfAnsweringOver door loc t)
          else
            homedAt door loc t
        )
      else if
        isAttrs fixed
        && fixed ? merge
        && !(
          if door ? stock then
            (
              let
                d = builtins.tryEval (declaresNestingAt door loc fixed);
              in
              d.success && d.value
            )
          else
            declaresNestingAt door loc fixed
        )
      then
        homedAt door loc fixed
      else
        homedAt door loc t;

  # THE RECORD'S OWN `check` RIDES ON THE ROOT'S REBUILD, as on every re-home
  # (`homedAt`): a refinement `{ x : F e | p x }` is not part of the functor, so `addCheck` over a
  # module-set root is rebuilt away unless carried. The rebuild's own `check` stays, so the domain is
  # the meet of the two; a v2 merge reads it as the coherent check its constructor would ship.
  # `r` restricted by the owed record `o`'s check, or refused by name where `o` is an override: the carriage
  # `carriedAtDepth` applies at every depth, and `homedAt` applies to a foreign container it rebuilds over a
  # completed element (`completedOver`)
  carryBy =
    top: o: r:
    let
      holds = o.check.__verifyProjection or o.check;
    in
    (
      # The called form receives unjudged freeform pieces. Only the v2 result carries the check.
      # a foreign v2 element owing no `verify` and no override: the general arm's record below, built with no
      # branch inside its fields. TWIN of that arm's `check` and v2 `merge`: an edit to one is owed the other
      if top != true && isV2 r && !(r ? typeMergeRel) && !(o ? verify) && !(adHocChecked o) then
        r
        // {
          check = {
            __functor = _: holds;
            isV2MergeCoherent = true;
          };
          merge = {
            __functor =
              self: loc: defs:
              if self ? seen then
                self.seen (r.merge.v2 { inherit loc defs; })
              else
                (r.merge.v2 { inherit loc defs; }).value;
            v2 =
              args@{ defs, ... }:
              let
                v = r.merge.v2 args;
              in
              if
                v.headError != null
                || (
                  if builtins.length defs == 1 then
                    holds (builtins.head defs).value
                  else
                    builtins.all (d: holds d.value) defs
                )
              then
                if v.headError == null then
                  v
                else
                  v
                  // {
                    value = builtins.seq v.value (
                      throw "gen-merge: the value of option `${showOption args.loc}' was read past its own refusal: ${
                        v.headError.message or "its definitions are rejected"
                      }"
                    );
                  }
              else
                v
                // {
                  headError.message = "a definition is rejected by the check of a declaration of this option";
                  value = builtins.seq v.value (
                    throw "gen-merge: the value of option `${showOption args.loc}' was read past its own refusal: a definition is rejected by the check of a declaration of this option"
                  );
                };
          };
        }
      else if adHocChecked o then
        # a root keeps the override's own `check`, which routes the mount to the fold (`homedRootFixed`); an
        # element keeps its coherent one, so a foreign container's fold reaches the merge. Its rebuild is
        # refused the same way, so a later rebuild (the mount's, over the fixup's) does not erase it.
        r
        // {
          merge = {
            __functor =
              _: loc: defs:
              adHocFold o loc defs;
            v2 = args: adHocFold o args.loc args.defs;
          };
        }
        // (if top == true then { inherit (o) check; } else { })
      else
        r
        // {
          check = {
            # a FOREIGN carrier's own check is asked elsewhere: a declaration list's root is mounted, and
            # the mount meets its rebuild's (`homedRootFixed`); a v2 element's merge computes its own
            # `headError`. A gen carrier and a v1 element are asked it here.
            __functor =
              if r ? typeMergeRel || top != true && !(isV2 r) then _: x: r.check x && holds x else _: holds;
            isV2MergeCoherent = true;
          };
        }
        # a v2 record's `merge` judges its own definitions where nixpkgs reads it, inside a foreign container's fold
        # and at a root alike (`mergeDefinitions` reads only `merge.v2`'s `headError`, never `check`), so the owed checks
        # ride on its `headError` too, as nixpkgs' `addCheck` places its own: the `check` above is marked coherent, and
        # the mark is true only where the `headError` judges it. An owed `verify` is the element's to
        # read on its merged value; a root states it for gen's fold (`rebuildClosed.verify`)
        // (
          if isV2 r then
            (
              let
                m = {
                  __functor =
                    self: loc: defs:
                    if self ? seen then
                      self.seen (r.merge.v2 { inherit loc defs; })
                    else
                      (r.merge.v2 { inherit loc defs; }).value;
                  v2 =
                    args@{ defs, ... }:
                    let
                      v = r.merge.v2 args;
                    in
                    if
                      v.headError != null
                      || (
                        if builtins.length defs == 1 then
                          holds (builtins.head defs).value
                        else
                          builtins.all (d: holds d.value) defs
                      )
                    then
                      if v.headError == null then
                        v
                      else
                        v
                        // {
                          value = builtins.seq v.value (
                            throw "gen-merge: the value of option `${showOption args.loc}' was read past its own refusal: ${
                              v.headError.message or "its definitions are rejected"
                            }"
                          );
                        }
                    else
                      v
                      // {
                        headError.message = "a definition is rejected by the check of a declaration of this option";
                        value = builtins.seq v.value (
                          throw "gen-merge: the value of option `${showOption args.loc}' was read past its own refusal: a definition is rejected by the check of a declaration of this option"
                        );
                      };
                };
              in
              # TWIN: the branch-free arm above builds this `check` and `merge` for an element owing no `verify`
              # an owed `verify` is read once, on the merged value, in the same `headError`
              {
                merge = if top != true && o ? verify then rebuildClosed.verifiedMerge o.verify m else m;
              }
            )
          else if top != true && o ? verify && r ? merge then
            { merge = rebuildClosed.verifiedMerge o.verify r.merge; }
          else
            { }
        )
    )
    // (
      if r ? substSubModules then
        {
          substSubModules =
            m:
            let
              x = r.substSubModules m;
            in
            if isAttrs x then carryBy top o x else x;
        }
      else
        { }
    );
  # THE SAME CARRIAGE OVER A DECLARATION LIST AND AT EVERY DEPTH. `ts` is the list, or the one record where the
  # caller states one. Both read the coherence mark before handing the record to carryBy. `carriedAtDepth true ts
  # r` is the rebuild `r` restricted by every check in `ts` (the records it was rebuilt from) that it
  # cannot carry, its element rebuilt over the same carriage of their elements; `carriedAtDepth false t
  # m` is `t.substSubModules m` with its element so carried, as `fixupOptionType`'s rebuild forwards to
  # the element's. A rebuild erases a wrapper at the element as at the root, so neither depth is enforced
  # unless carried; a declaration fold's join is carried by every step (`metWith`), and the fixup's rebuild
  # over the authored module sets is carried again. A gen record
  # stating its own check owes nothing where gen's constructor built that check and the rebuild as one
  # (gen relations are exact); a foreign one is owed unconditionally, since a foreign wrapper states no
  # witness (`homedAt`'s carriage reads it the same way). A MOUNTED record — a module
  # set that crossed the `mkOptionType` door (`crossedRoot`'s class: the `mount` mark, no `verify`, a
  # module set) — is owed too, though the completion states a gen relation: its check and its rebuild
  # crossed as two values gen did not build as one, so its rebuild is not known to carry its check, and
  # the mount rides that check on it when the record is declared alone (`homedRootFixed`'s `mountOf`).
  # A redeclaration owes it for the same reason. The walk descends through a record
  # that owes nothing itself to an element that does, a gen container's included (`owesIn`). An owed
  # AD-HOC override (`type // { check = ...; }`) of a type stating no module set is refused by name at
  # any depth (`adHocFold`), as it is alone: the carried record is that override, so
  # each reader that folds it refuses it. Over a module set the override is owed as any check is. A
  # module set copied with a `// { verify }` is owed too: no rebuild reads `verify`, so a redeclaration would
  # drop it where the copy declared alone refuses; so is such a copy stating no module set while it
  # carries one, whose carried set a declaration list stating none mounts. The carried record states that `verify`,
  # read once on the MERGED value as gen's fold reads a copy's own; folded into each definition's check, it
  # would refuse two definitions whose merged value it admits. A record stating a RETAINED relation (a gen
  # completion over a relation the author stated, `retainedRelation`) is owed as well: its join is the
  # author's, not gen's exact one. Below a container the walk reads the REBUILT element as well as each
  # declared one, so a declared element stating no module set (a nulled copy) is still carried.
  #
  # Bounded by `importedTypeWalkFuel`. THE PRICE, stated: a wrapper nested that many containers deep is
  # not carried, as `crossedRoot` states for the mount.
  carriedAtDepth =
    let
      # The fields nixpkgs' fold reads off a type that carry no check, kept from the record a re-mint replaces
      # (`carriedAtDepth`'s `over`): `emptyValue` (`mergeDefinitions`, an option nothing defined) and
      # `deprecationMessage` with the `name` its warning prints (`evalOptionValue`). A constructor's re-mint states its
      # own `name`, which departs from the record's (`loaOf` is `attrsOf` under another name). Copied as slots, unforced.
      # `getSubModules` is absent: a re-carried element's module set is the rebuild's.
      writtenSlice = {
        emptyValue = null;
        deprecationMessage = null;
        name = null;
        description = null;
        descriptionClass = null;
      };
      owes =
        o:
        isAttrs o
        && (
          !(!(o ? check || o ? admits) || o ? typeMergeRel.exact)
          || rewritesCheck o
          || o ? substructure.mount && !(o ? verify) && isList (o.getSubModules or null)
          ||
            o ? verify
            && (
              isList (o.getSubModules or null)
              || o.getSubModules or [ ] == null && (importedSubstructure o).modules != null
            )
          || o ? retainedRelation
        );
      # `owes`, inlined: it is asked once per element of every rebuild
      owesIn =
        fuel: o:
        isAttrs o
        && (
          !(!(o ? check || o ? admits) || o ? typeMergeRel.exact)
          || rewritesCheck o
          || o ? substructure.mount && !(o ? verify) && isList (o.getSubModules or null)
          ||
            o ? verify
            && (
              isList (o.getSubModules or null)
              || o.getSubModules or [ ] == null && (importedSubstructure o).modules != null
            )
          || o ? retainedRelation
          || fuel > 0 && owesIn (fuel - 1) (carriedAt "element" o)
        );
      over =
        r: e:
        if r ? recarry && r ? carries.element then
          r.recarry (r.carries // { element = e; })
        else
          let
            x = rebuiltOverAt "element" e r;
          in
          # the phrase is the rebuild's own, the record nixpkgs serves here: a constructor stating its own over its
          # container's (`nonEmptyListOf`) keeps it through the re-carry. `r` is the record nixpkgs'
          # fold reads here (as written where no nixpkgs rebuild reached it, else that rebuild or join), so the re-mint
          # keeps its fields that carry no check (`writtenSlice`), as `rebuild` and `sameValue.kept` keep their record's
          # `emptyValue`
          if !(isAttrs x) then
            x
          # both phrase fields stated: one update, their slots copied beside the others'
          else if r ? description && r ? descriptionClass then
            x // builtins.intersectAttrs writtenSlice r
          else
            x
            // {
              inherit (r) description;
              descriptionClass = r.descriptionClass or null;
            }
            // builtins.intersectAttrs writtenSlice r;
      # `t` is a declaration list, or the one record its caller states: each test is written once, over either. A record
      # stating no element asks nothing more of the walk
      below =
        fuel: t: r:
        if
          fuel > 0
          && (
            isList t
            || (
              if t ? carries && !(t ? retainedRelation) then t ? carries.element else t ? functor.payload.elemType
            )
          )
        then
          let
            re = carriedAt "element" r;
            owed = e: owesIn fuel e && (isList (e.getSubModules or null) || isList (re.getSubModules or null));
            e = if isList t then filter owed (map (carriedAt "element") t) else carriedAt "element" t;
          in
          if (if isList t then e == [ ] else !(owed e)) || !(isAttrs re) then
            optioned fuel t r
          else
            let
              x = over r (go false (fuel - 1) e re);
            in
            if isAttrs x then optioned fuel t x else optioned fuel t r
        else
          optioned fuel t r;
      # the option records `r` holds, each type carried by the checks the same option states in every record `ts` it
      # was rebuilt from, as an element is, and re-carried through `r`'s own rebuild; a record gen built carries its
      # own (gen relations are exact)
      optioned =
        fuel: ts: r:
        # tag-ness first, read off the payload without a binding: a record gen built, a payload that is a type or
        # states a carried role's key, holds no options this walk carries
        if
          fuel <= 0
          || !(isAttrs r)
          || r ? typeMergeRel
          || !(r ? functor.payload)
          || r.functor.payload == null
          || r.functor.payload ? _type
          || r.functor.payload ? elemType
          || r.functor.payload ? modules
        then
          r
        else
          (
            x:
            if x == null then
              r
            else
              x
              // (
                if r ? substSubModules then
                  { substSubModules = m: optioned fuel ts (r.substSubModules m); }
                else
                  { }
              )
          )
            (
              rebuiltOverAt "options" {
                from = if isList ts then ts else [ ts ];
                # a held option is merged by nixpkgs' own option evaluation, which reads `check` and a merge, never
                # `verify`: an owed `verify` is read once, on the MERGED value, as gen's own fold reads it (a v2
                # merge's `headError`, else a merge refusing by name), so the walk below is handed the records
                # without it. Read per definition, it would refuse two definitions whose merged value it admits.
                # The step meeting a held option reads it the same way (`lib/modules.nix`, its held-option arm).
                over =
                  _: _: o: ds:
                  let
                    vs = filter (d: d ? verify) ds;
                    c = go false (fuel - 1) (map (
                      d: if d ? verify then builtins.removeAttrs d [ "verify" ] else d
                    ) ds) o.type;
                    verdict = v: builtins.foldl' (e: d: if e != null then e else d.verify v) null vs;
                  in
                  if vs == [ ] then
                    c
                  else if isV2 c then
                    c
                    // (if isNesting c then { } else { verify = verdict; })
                    // {
                      merge = {
                        __functor =
                          self: loc: defs:
                          (self.v2 { inherit loc defs; }).value;
                        v2 =
                          args:
                          let
                            v = c.merge.v2 args;
                            e = verdict v.value;
                          in
                          if v.headError != null || e == null then v else v // { headError.message = e; };
                      };
                    }
                  else
                    c
                    // (if isNesting c then { } else { verify = verdict; })
                    // {
                      merge =
                        loc: defs:
                        let
                          v = c.merge loc defs;
                          e = verdict v;
                        in
                        if e == null then
                          v
                        else
                          throw "gen-merge: a definition for option `${showOption loc}' is not of type `${describe c}'. TypeError: ${e}";
                    };
              } r
            );
      # `adHocChecked`, the coherence mark read first: every owed record is asked
      isAdHoc = o: !(o.check.isV2MergeCoherent or false) && isV2 o && (o.getSubModules or null) == null;
      # Whether an owed record's check is conjoined. A record gen built that states `verify` and no rewritten check (a
      # completion, whose `check` is that verify read per definition, or a raw gen `// { verify }` copy, whose `check` is
      # its base's) is not: its verify is carried on the merged value
      checked = o: !(o ? verify && o ? typeMergeRel && !(rewritesCheck o));
      go =
        top: fuel: t: r:
        let
          j = if top == null then optioned fuel t r else below fuel t r;
        in
        # one record: its own check carried over its own rebuild, re-handed and never minted (ADR-0014). The rebuild is
        # read before any field of the record, so a rebuild that throws is the first error, as nixpkgs' fixup answers
        # Asking isAdHoc here keeps a catchable check refusal ahead of a later abort.
        if !(isList t) then
          if !(owes t) then
            j
          else if isAttrs j && t ? verify then
            rebuildClosed.verify false (v: t.verify v) (
              if checked t then carryBy top (if isAdHoc t then t else t) j else j
            )
          else
            carryBy top (if isAdHoc t then t else t) j
        else
          let
            owed = filter owes t;
            owedC = filter checked owed;
            c0 = (head owedC).check.__verifyProjection or (head owedC).check;
            c1 = (elemAt owedC 1).check.__verifyProjection or (elemAt owedC 1).check;
            adHoc = filter isAdHoc owedC;
          in
          if owed == [ ] then
            j
          else
            (
              x:
              # WHERE IT OWES ANOTHER DECLARATION'S CHECK, THE CARRIED RECORD IS A CONSTRUCTION, minted by its
              # constructor: a gen join restricted by the checks it owes is the meet (`meetOf`'s), so it is identified
              # through the one mint over that join and those owed records, never by the mark of the join it was built
              # from (ADR-0034's regime by constructor). Carried over its own check alone it admits what it did, so it is
              # re-handed (ADR-0014); over a FOREIGN join it stays COMPARED, the join's regime (`carriedMint`)
              carriedMint t j owed (
                # an owed `verify` rides on the carried record, read on the merged value as a copy's own is
                if !(builtins.any (o: o ? verify) owed) then
                  x
                else
                  let
                    vf = v: builtins.foldl' (e: o: if e != null || !(o ? verify) then e else o.verify v) null owed;
                  in
                  # read on the merged value by the record's own merge at every depth, minted or re-handed: a minted
                  # record is its own completion, so no later step reads its `verify` as one owed beside its check
                  # (`replacesVerify`)
                  rebuildClosed.verify false vf x
              )
            )
              (
                if owedC == [ ] then
                  j
                else
                  carryBy top (
                    if adHoc != [ ] then
                      head adHoc
                    else if length owedC == 1 then
                      head owedC
                    else
                      # the owed checks' conjunction, as one record's
                      {
                        check =
                          if length owedC == 2 then
                            (x: c0 x && c1 x)
                          else
                            (x: builtins.all (o: (o.check.__verifyProjection or o.check) x) owedC);
                      }
                  ) j
              );
      carryElement = carryBy false;
      # `x`, the join `j` restricted by the owed `os`, minted over them where the join is gen's (it states the mint's
      # mark) and some record `ts` it was rebuilt from is not one value with the owed (`sameValue`; a record owing
      # nothing is never one value with one that owes, so the lengths are asked first). A lone declaration, or one
      # value declared twice, carried over its own check is re-handed (ADR-0014). A foreign join is rebuilt per
      # evaluation, so a mint over it is no identity over a total preimage (ADR-0034's MINTED): its twins would still
      # be refused, and nixpkgs' `valueMeta` would be refused with them (ADR-0039). It stays COMPARED, the join's
      # regime, as `meetOf`'s producers do. A single-record re-carry below a container is not yet
      # minted.
      carriedMint =
        ts: j: os: x:
        if
          !(types ? mkIdentity)
          || !(j ? __mint)
          || length os == length ts && (length ts == 1 || builtins.all (t: sameValue t (head os)) ts)
        then
          x
        else
          let
            s = x // {
              inherit (ids)
                __mint
                __payload
                __sealed
                __okAt
                ;
              __typeSelf = _: s;
              __witness = metWitness;
              __stampReads = stampReads;
            };
            ids = metIdentity j os { carried = true; } s;
          in
          s;
      # `t.substSubModules m`, with an owing module-set element rebuilt by the same function, carried, and the
      # container rebuilt over it by its own constructor: one rebuild per level, as nixpkgs' forwarding does.
      # An element stating no element of its own is carried directly.
      rebuild =
        fuel: t: m:
        let
          e = carriedAt "element" t;
          c =
            if carriedAt "element" e == null then
              carryElement e (optioned fuel [ e ] (e.substSubModules m))
            else
              # nothing under the element owes, or the rebuild below carried every level under it: this level alone
              go (
                if
                  fuel > 1
                  && (
                    !(owesIn (fuel - 1) (carriedAt "element" e))
                    || isList ((carriedAt "element" e).getSubModules or null)
                  )
                then
                  null
                else
                  false
              ) (fuel - 1) [ e ] (rebuild (fuel - 1) e m);
          # `over t c`, inlined: it is asked once per mounted root
          x =
            if t ? recarry && t ? carries.element then
              t.recarry (t.carries // { element = c; })
            else
              let
                y = rebuiltOverAt "element" c t;
              in
              # the functor rebuilds the constructor, not a `//` over it: the empty value is the one nixpkgs' own
              # rebuild states (`nonEmptyListOf`'s `{ }` over `listOf`'s), read only where an empty value is read
              if isAttrs y then y // { emptyValue = (t.substSubModules m).emptyValue or { }; } else y;
        in
        if fuel > 0 && owesIn fuel e && isList (e.getSubModules or null) && isAttrs x then
          x
        else if
          !(isAttrs t)
          || !(t ? functor.payload)
          || t.functor.payload == null
          || t.functor.payload ? _type
          || t.functor.payload ? elemType
          || t.functor.payload ? modules
        then
          t.substSubModules m
        else
          optioned fuel [ t ] (t.substSubModules m);
    in
    top: if top then go true importedTypeWalkFuel else rebuild importedTypeWalkFuel;

  # ── A FOREIGN RECORD CROSSING THE PUBLISHED `defineType`, CLOSED UNDER ITS OWN REBUILDS ──
  # The foreign protocol re-derives a type from its rebuilds: `substSubModules` at a declaration's fixup and `typeMerge`
  # at a redeclaration, each the constructor's own, and neither carries a check or a `verify` the record states beyond
  # the constructor. So the record is returned with every check it states kept, its rebuilds answering it again with
  # the same carriage gen's engine gives a declaration list (`carryBy` over the record, `carriedAtDepth` for a module
  # set's elements): the carried record states its own check, conjoined, never overwritten. A record stating no module
  # set is closed under `typeMerge`, its rebuild carrying only its own check and `verify`; a rebuild that IS the record
  # (`kept`) carries nothing, and a constant constructor's own record crosses as itself. A `verify` is read on the merged
  # value, as gen's own fold reads one (`checked`) and as the stock-host guard reads one (`guardedOption`): a definition
  # alone is not the value it refines, and it is stated where a fold asks membership (`verifiedMerge`).
  rebuildClosed = {
    __functor =
      self: t:
      if !(isAttrs t) then
        t
      # a record stating no relation crosses as itself, its check stated where nixpkgs' fold reads it
      else if !(t ? typeMerge) then
        if isV2 t then t // { merge = self.verifiedMerge.lifted t.check t.merge; } else t
      # a record whose functor's type IS it (a constant constructor's own record, which its rebuild returns) has nothing
      # to carry, so it crosses as itself, its check stated where nixpkgs' fold reads it
      else if
        !(isList (t.getSubModules or null))
        && !(t ? verify)
        && isAttrs (t.functor.type or null)
        && self.kept t == self.kept t.functor.type
      then
        if isV2 t then t // { merge = self.verifiedMerge.lifted t.check t.merge; } else t
      else
        let
          # a rebuild carries an ad-hoc override's check as a check: nixpkgs' own rebuild drops the override, so the
          # rebuilt value is nixpkgs' with the check enforced; the record declared alone is answered as nixpkgs answers it
          o =
            if adHocChecked t then
              t
              // {
                check = {
                  __functor = _: t.check;
                  isV2MergeCoherent = true;
                };
              }
            else
              t;
          moduleSet = isList (t.getSubModules or null);
          close =
            top: r:
            let
              c =
                if moduleSet || !top then
                  carryBy false o r
                # a top record stating no module set is the caller's, its check stated where nixpkgs' fold reads it
                else if isV2 r then
                  r // { merge = rebuildClosed.verifiedMerge.lifted t.check r.merge; }
                else
                  r;
            in
            c
            // (
              if !(t ? verify) then
                { }
              else if isV2 c then
                (
                  v:
                  v
                  // {
                    # `carryBy` carries the record's `verify` with its check wherever it runs
                    merge = rebuildClosed.verifiedMerge.stamped v (
                      if moduleSet || !top then c.merge else rebuildClosed.verifiedMerge t.verify c.merge
                    );
                  }
                )
                  (builtins.intersectAttrs { verify = null; } t)
              else
                # a non-v2 merge states no `headError`, and a union asks it by `check` per definition, which a merged-value
                # judgement is not: the record is lifted into the v2 protocol, its own check per definition, then `verify`
                (
                  v:
                  v
                  // {
                    check = {
                      __functor = _: c.check;
                      isV2MergeCoherent = true;
                    };
                    merge = rebuildClosed.verifiedMerge.stamped v (
                      rebuildClosed.verifiedMerge t.verify (
                        rebuildClosed.verifiedMerge.lifted c.check (c.merge.__verifiedMerge or c.merge)
                      )
                    );
                  }
                )
                  (builtins.intersectAttrs { verify = null; } t)
            )
            // (
              if isList (r.getSubModules or null) then
                { substSubModules = m: close false (carriedAtDepth false r m); }
              else
                { }
            )
            // {
              typeMerge =
                f:
                let
                  j = r.typeMerge f;
                in
                if j == null || !moduleSet && !(t ? verify) && self.kept t == self.kept j then
                  j
                else
                  close false (if moduleSet then carriedAtDepth true [ r ] j else j);
            };
        in
        close true t;
    # WHETHER A REBUILD DROPS NOTHING THE RECORD STATES: `kept t == kept j`, the rebuild `j` IS the
    # record `t` at every field a fold reads, `check`, `merge`, `nestedTypes` and `typeMerge` each one value with the
    # record's by the pointer of its slot (as `verifySlice` compares one, so every evaluator answers alike). No function
    # is compared; a rebuild that is not provably the record is carried
    kept = builtins.intersectAttrs {
      check = null;
      merge = null;
      nestedTypes = null;
      typeMerge = null;
    };
    # an owed `verify` carried on `r`, closed under `r`'s own rebuild as `carryBy` is: below the root it is read on the
    # merged value (`verifiedMerge`), a non-v2 merge lifted into the v2 protocol with its own check per definition; the
    # root states it for gen's fold
    verify =
      top: vf: r:
      let
        v.verify = vf;
      in
      r
      // v
      // (
        if top || !(r ? merge) then
          { }
        else
          (
            if isV2 r then
              { merge = rebuildClosed.verifiedMerge.stamped v (rebuildClosed.verifiedMerge vf r.merge); }
            else
              # lifted, as `rebuildClosed`'s own non-v2 record is
              {
                check = {
                  __functor = _: r.check;
                  isV2MergeCoherent = true;
                };
                merge = rebuildClosed.verifiedMerge.stamped v (
                  rebuildClosed.verifiedMerge vf (
                    rebuildClosed.verifiedMerge.lifted r.check (r.merge.__verifiedMerge or r.merge)
                  )
                );
              }
          )
      )
      // (
        if r ? substSubModules then
          {
            substSubModules =
              m:
              let
                x = r.substSubModules m;
              in
              if isAttrs x then rebuildClosed.verify top vf x else x;
          }
        else
          { }
      );
    # a gen container's element `r` rebuilt over its declared element `e`: the check and the `verify` `e` states beyond
    # its rebuild carried on it, since a `//` copy's rebuild is its base's (nixpkgs' fixup rebuilds a gen
    # container through this binding). The check is owed where `e` rewrote it (`rewritesCheck`, the witness pair) and,
    # as `carriedAtDepth` owes one, wherever `e` is foreign, stating no witness; it rides as `carryBy` lays one, per
    # definition, beside the rebuild's own. A `verify` is read on the merged value
    element =
      e: r:
      let
        c =
          if (rewritesCheck e || !(e ? _checkWitness) && !(e ? typeMergeRel)) && isAttrs r then
            carryBy false e r
          else
            r;
      in
      if e ? verify && isAttrs r then rebuildClosed.verify false e.verify c else c;
    # A DOOR'S RETURN FOR A RECORD NO MINT VOUCHES FOR, ITS `verify` ON THE MERGED VALUE: a door
    # re-completing a record stating `verify` with no completion stamp (a nixpkgs record's `// { verify }` copy, or a
    # copy of a door's import) returns an export whose `check` is that `verify` read per definition and whose fold
    # never reads it on the merged value; `rebuildClosed.door` answers minted records only. So the return states `t`'s
    # own check per definition and `t`'s `verify` on the merged value, a non-v2 fold lifted, as `rebuildClosed.verify`
    # states one below the root
    root =
      t: r:
      if
        !(t ? verify && t ? check && t ? merge && isAttrs r && r ? merge && r ? check)
        # a completion stamp is tested for presence only: its value is the record's mint, which for a self-referential
        # type is this door's own result
        || r ? __typeSelf
      then
        r
      else
        r
        // builtins.intersectAttrs { verify = null; } t
        // {
          # the coherence `t` declared: `adHocChecked`'s predicate without its module-set clause, so an unmarked
          # `// { check }` copy of a v2 type reads incoherent to nixpkgs' guard as it does raw (ADR-0039 ledger,
          # 2026-11-24); a non-v2 record states no v2 fold, so its check stays coherent
          check = {
            __functor = _: t.check;
            isV2MergeCoherent = !(isV2 t) || (t.check.isV2MergeCoherent or false);
          };
          merge = rebuildClosed.verifiedMerge.stamped t (
            rebuildClosed.verifiedMerge t.verify (
              rebuildClosed.verifiedMerge.lifted t.check (t.merge.__verifiedMerge or t.merge)
            )
          );
        }
        # and its rebuilds, which nixpkgs re-derives the declared type through (the fixup's `substSubModules`, a
        # redeclaration's `typeMerge`), each carrying the `verify` on its merged value as `rebuildClosed.door`'s do
        // rebuildClosed.carried t.verify r
        // (
          if r ? typeMerge then
            {
              typeMerge =
                f:
                let
                  j = r.typeMerge f;
                in
                if j == null then null else rebuildClosed.rebuilt t.verify j;
            }
          else
            { }
        );
    # ★ A DOOR'S RETURN FOR A CALLER'S FOREIGN RECORD, CLOSED UNDER ITS REBUILDS. A door that imports,
    # re-homes or derives from a foreign record `t` returns gen's record `r` carrying `t`'s check, and nixpkgs
    # re-derives a declared type through `r`'s rebuilds (`substSubModules` at the fixup, the later declaration's
    # `typeMerge` at a redeclaration, and gen's `substructure.rebuild` below a gen container), each its constructor's,
    # carrying none of it. So each of `r`'s OWN rebuilds is answered carrying `t`'s check again (`carryBy`), and so are
    # its rebuilds in turn: a rebuild that already carries something (an element's `verify`) keeps it, as the check is
    # laid on top. The check is `t`'s own, never `r`'s: `t`'s `verify` is not a check, it is read on the merged value
    # of each rebuild that answers it (`own`), never on a definition alone. At a join the check is owed RELATIVE TO
    # `t`'s OWN PARAMETERS (ADR-0039, enum extension stays a union): a value outside `t`'s base, its constructor at its own
    # parameters, is not `t`'s to judge (`joined`). The base is the constructor `t`'s functor names (`importedPartner`),
    # the one field no closure rewrites, joined with itself as that constructor joins: never `t`'s own join, which for a
    # door's return (`defineType`'s) is closed, the check already standing in it, so a check laid relative to it judged
    # nothing. A functor naming a gen record (a descriptor whose functor names the door's own return)
    # names no foreign constructor, and there the base is `t`'s own join, the author's relation. Membership in the base
    # is asked only of a value `t`'s check rejects (`joined`): its `check`, which reads a container at its own depth
    # only, and, where its functor states a payload, its own merge of the value as one definition, forced. A RETURN
    # RE-ENTERED THROUGH A SECOND DOOR stays closed by construction:
    # a door that completes `r` again derives its exported `typeMerge` from the gen data
    # `exportClasses` names (`typeMergeRel`, or `retainedRelation`) and its `substSubModules` from `substructure`, so
    # those data are closed as the exported fields are, and a completion derives the closed rebuild again. A gen record,
    # and a descriptor that is no option type, is returned as it is; a gen record a caller checked is closed by the
    # published door before its completion (`own`). The bindings reuse names the library already interns (`imported`,
    # `own`, `joined`, `rebuild`), so its load pays no symbol for them. A member of `rebuildClosed`.
    imported =
      t: r: if t ? typeMergeRel || !(isOptionType t) || !(isAttrs r) then r else rebuildClosed.own t r;
    # ★ A CALLER-CHECKED VERIFY COPY STATES ITS `verify` IN ITS CHECK BEFORE ITS CLOSURE: the doors'
    # `verify` arm re-completes a checked `// { verify }` copy `carriedCopy` cannot return as itself (a door's import of
    # a nixpkgs record, which has no mint; a gen record whose `merge` nixpkgs' `addCheck` replaced), and the completion
    # publishes the caller's check as its witnessed rewrite, where nixpkgs reads it per definition with the copy's
    # `verify` in neither it nor `merge`. So `t`'s check is replaced by the domain `carriedCopy` publishes for such a
    # copy: the one-definition projection where `t` carries a role, `copyDomain` otherwise. It stays a rewrite, never a
    # witness, so `own` closes over it as over any caller's check and the export reads the copy as a rewrite.
    stated =
      t:
      t
      // {
        check =
          if t ? carries then
            rebuildClosed.verifiedMerge.projection (t.check.__verifyProjection or t.check) t.verify (
              t.merge.__verifiedMerge or t.merge
            )
          else
            {
              __functor = _: copyDomain t;
              isV2MergeCoherent = true;
            };
      };
    # ★ A GEN RECORD A CALLER CHECKED, CLOSED BEFORE A DOOR COMPLETES IT: `imported`'s closure with no
    # guard, `r`'s rebuilds and gen data closed over `t`'s check, relative to `t`'s base. A caller's check laid on a gen
    # record (nixpkgs' `addCheck`, or `// { check }`) is a `//` copy, so the record's rebuilds and gen data ride into it
    # closed over its earlier checks only; a door completing it derives every exported field from those data, and
    # nixpkgs' join (`typeMerge`, declared twice) and fixup (`substSubModules`, a module set declared once) dropped the
    # caller's check. So each published door (`defineType`, `mkOptionType`, `deriveType`) hands its completion `own t t`
    # in place of a gen record `t` whose check departs from its witness and from its completion's
    # (`departsOnlyOutside { check = null; }`: a copy departing elsewhere, a `// { description }`, is not closed again).
    # The closure runs BEFORE the completion, so the stamp the completion ties is tied over the closed record, and none
    # is forged (ADR-0034). The doors' `verify` arm, which answers before that test, hands a checked `// { verify }`
    # copy it re-completes to `own` too, over its `stated` check, and `own` states the record's `verify` on every rebuild it answers;
    # a checked gen `nullOr` of a keyed nixpkgs submodule declared twice keeps its
    # check through `carryBy`'s root carriage. Still residue: `deriveType` over a checked verify copy of a gen `nullOr` of
    # a keyed nixpkgs submodule, in gen's engine, drops the laid check declared twice.
    # Each join is decided on the join itself, the record nixpkgs' coherence guard judges: a join that
    # is an ad-hoc override again (a v2 record whose functor rebuilds it) is refused by name, and a coherent join owes
    # `t`'s check on the values `t`'s own parameters admit, which for a v2 override are those its v2 merge was built at.
    own =
      t: r:
      let
        # `t`'s check, a coherent check: an ad-hoc override's is carried as nixpkgs' `addCheck` carries one, judging each
        # definition, on a join that is coherent; a join that is the override again is refused by name (`close`)
        o = {
          check = {
            __functor = _: t.check;
            isV2MergeCoherent = true;
          };
        };
        b =
          let
            p = importedPartner (t.functor or null);
          in
          if isAttrs p && !(p ? typeMergeRel) && p ? typeMerge && p ? functor then
            p.typeMerge p.functor
          else if t ? typeMerge && t ? functor then
            t.typeMerge t.functor
          else
            null;
        # a non-v2 container base whose check is not its completion's witness is `t` again, whose check is the debt:
        # `t`'s own parameters are its payload, judged by its constructor as its foreign protocol names one, as
        # `metWith`'s `__stockCheck` judges a stock (`joined`); a base of no recognised name keeps its own membership
        params =
          isAttrs b
          && !(b ? _checkWitness && b.check == b._checkWitness)
          && !(isV2 b)
          && (b.getSubModules or null) == null
          && ((t.functor or { }).payload or null) ? elemType;
        joined =
          if !(isAttrs b) || !(b ? check) then
            o
          else
            o
            // {
              check = {
                # `t`'s check is asked first, and membership only of a value it rejects, as the `params` arm and `meetOf`
                # ask: an accepted value is forced no further than the check reads. Membership is the
                # base's head and, where the base's functor states a payload, `b`'s own merge of the value as one
                # definition, forced. An override base's head is its v2 merge's `headError`, as `eitherChosen` asks a v2
                # member, never its check, which is the debt. A base whose functor states no payload is judged by its
                # head alone. For a foreign base its payload is its own parameters (ADR-0039 reading 5), so it states
                # none a join can widen; for a gen base that a null payload states none a join widens is measured, not
                # read from the payload (`checkedAttrsOf`, `checkedListOf`, `union` and `struct` are null-payload and
                # state parameters, and no join of them widens): `caller-check-membership`'s widening cell moves if
                # one does
                __functor =
                  _: v:
                  let
                    member =
                      (
                        if adHocChecked b then
                          (b.merge.v2 {
                            loc = [ "<base>" ];
                            defs = [
                              {
                                file = "<base>";
                                value = v;
                              }
                            ];
                          }).headError == null
                        else
                          b.check v
                      )
                      && (
                        ((b.functor or { }).payload or null) == null
                        || (
                          let
                            r = builtins.tryEval (
                              builtins.deepSeq (b.merge
                                [ "<base>" ]
                                [
                                  {
                                    file = "<base>";
                                    value = v;
                                  }
                                ]
                              ) true
                            );
                          in
                          r.success && r.value
                        )
                      );
                  in
                  if params then
                    t.check v
                    || !(
                      let
                        p = importedRehomeAt recognitionDoor null b;
                        defs = [
                          {
                            file = "<base>";
                            value = v;
                          }
                        ];
                        # the element-check precheck `metWith`'s `__stockCheck` states, asked first
                        roles = statedRoles b;
                        name = (b.functor or { }).name or null;
                        r = builtins.tryEval (
                          if roles ? alternatives then
                            prelude.any (a: a.check v) roles.alternatives
                          else if !(roles ? element) then
                            true
                          else if name == "nullOr" then
                            v == null || roles.element.check v
                          else if name == "listOf" then
                            isList v && all (x: isAttrs x && x ? _type || roles.element.check x) v
                          else if name == "attrsWith" then
                            isAttrs v && all (x: isAttrs x && x ? _type || roles.element.check x) (builtins.attrValues v)
                          else
                            true
                        );
                        verdict =
                          if r.success && !r.value then
                            member && p == null
                          else if p == null then
                            member
                          else
                            let
                              j =
                                if p.container == "either" then
                                  constructors.either (elemAt p.alternatives 0) (elemAt p.alternatives 1)
                                else
                                  constructors.${p.container} p.element;
                            in
                            if isV2 j then
                              (
                                let
                                  result = j.merge.v2 {
                                    loc = [ "<base>" ];
                                    inherit defs;
                                  };
                                  x = builtins.tryEval (builtins.deepSeq result.value true);
                                in
                                (j.check v) && x.success && x.value
                              )
                            else
                              j.check v
                              && (
                                let
                                  x = builtins.tryEval (builtins.deepSeq (j.merge [ "<base>" ] defs) true);
                                in
                                x.success && x.value
                              );
                      in
                      verdict
                    )
                  else
                    t.check v || !member;
                isV2MergeCoherent = true;
              };
            };
        # `t`'s `verify`, stated on each rebuild this closure answers as `rebuildClosed`'s own closure states it
        # below the root (`rebuildClosed.verify`: a v2 merge reads it on the merged value in `headError`, where a
        # union choosing its member reads a rejection; a non-v2 one is lifted, its own check per definition).
        # Neither a foreign constructor's rebuild nor a gen completion's, which this closure replaces, states a
        # `verify` the record states beyond it
        owed =
          if t ? verify then
            x:
            x
            // builtins.intersectAttrs {
              verify = null;
              check = null;
              merge = null;
            } (rebuildClosed.verify false t.verify x)
          else
            x: x;
        close =
          oc: x:
          if isAttrs x then
            (
              let
                # a join that is itself an ad-hoc override is refused by name, as nixpkgs' coherence guard refuses the
                # same join; any other join owes `oc`
                c = if adHocChecked x then carryBy false x x else carryBy false oc x;
              in
              owed (c // rebuild oc c)
            )
          else
            x;
        rebuild =
          oc: x:
          (
            if x ? typeMerge then
              {
                typeMerge =
                  f:
                  let
                    j = x.typeMerge f;
                  in
                  if j == null then null else close joined j;
              }
            else
              { }
          )
          # the gen data a completion derives `typeMerge` from again (`exportClasses`), closed as `typeMerge` is
          // (
            # the witness rides on the rebuilt relation; each arm states its relation in place, so a rebuild
            # binds nothing beside it
            if x ? typeMergeRel.exact then
              {
                typeMergeRel = {
                  exact = true;
                  __functor =
                    _: f:
                    let
                      j = x.typeMergeRel f;
                    in
                    if isAttrs (j.merged or null) then
                      j
                      // {
                        merged = close joined j.merged;
                      }
                    else
                      j;
                };
              }
            else if x ? typeMergeRel then
              {
                typeMergeRel =
                  f:
                  let
                    j = x.typeMergeRel f;
                  in
                  if isAttrs (j.merged or null) then
                    j
                    // {
                      merged = close joined j.merged;
                    }
                  else
                    j;
              }
            else
              { }
          )
          // (
            if x ? retainedRelation.typeMerge then
              {
                retainedRelation = x.retainedRelation // {
                  typeMerge =
                    f:
                    let
                      j = x.retainedRelation.typeMerge f;
                    in
                    if j == null then null else close joined j;
                };
              }
            else
              { }
          )
          // (
            if isList (x.getSubModules or null) && x ? substSubModules then
              let
                sub = m: close oc (x.substSubModules m);
              in
              {
                substSubModules = sub;
              }
              // (
                if x ? substructure then
                  {
                    substructure = x.substructure // {
                      rebuild = sub;
                    };
                  }
                else
                  { }
              )
            else
              { }
          );
      in
      r
      // rebuild o r
      # a return that publishes `t`'s own `merge` (a re-home returning `t` as itself) states `t`'s check where nixpkgs'
      # fold reads it; told by the slot as `kept` tells a rebuild that IS the record, an `==` over the
      # `merge` slot that is equal by its pointer, so a spurious equal only states the check again
      // {
        ${if r ? merge then "merge" else null} =
          if
            isV2 r && builtins.intersectAttrs { merge = null; } r == builtins.intersectAttrs { merge = null; } t
          then
            rebuildClosed.verifiedMerge.lifted o.check r.merge
          else
            r.merge;
      };
    # ★ A STAMPED NESTING RECORD A PUBLISHED DOOR RETURNS AS ITSELF, FACING NIXPKGS' EVALUATION. A
    # record the doors return with no `carriedCopy` admission, stating a `verify` over a module set below it, publishes
    # the foreign half `carriedCopy` publishes: the one-definition projection as its union-dispatch `check`, the `verify`
    # on its merged value (`verifiedMerge`, a non-v2 fold `lifted` with its own check per definition, so nixpkgs judges
    # a module-set record on its merged value and never on a projection), and, where its rebuild carries no `verify` of
    # its own (`owed`), that rebuild and the relation beside it closed (`rebuilt`). Every other record is
    # returned unchanged. Members of `rebuildClosed`, so the library's load pays nothing for them.
    door = rebuildClosed.via rebuildClosed.verifiedMerge.projection;
    # `door` over a STOCK-OWNED record `d` (one stating no gen relation): the projection states the coherence `d`
    # declared, read as nixpkgs reads it. Gen-owned records keep `door` and its mark as they were; that mark is held,
    # not certified, and the cells it serves stay open parity defects under ADR-0039's parity-defect rule. The explicit
    # `false` is NOT carried through a second gen door: this door's return states gen's relation, so `deriveType`,
    # `defineType` or a verify copy (`carriedCopy`) over it publishes the constant mark again, an open parity defect
    # under the same rule
    declared =
      d:
      rebuildClosed.via (
        own: vf: base:
        rebuildClosed.verifiedMerge.projection own vf base
        // {
          isV2MergeCoherent = !(isV2 d) || (d.check.isV2MergeCoherent or false);
        }
      );
    # a record holding, below it, a door's or `deriveType`'s return (stamp and `verify` present) whose check publishes
    # an explicitly incoherent mark, and no owed copy (`owedCopyAt`): `rebuildClosed.declared` is the only writer of
    # an explicit `false` on a stamped return (`root`'s and `top`'s declared marks sit on unstamped records only). Both
    # walks are folds over the declared tree, and a published import's return carries its own verdicts
    # (`rebuildClosed.keep`), so a chain with an import at every level folds each level once rather than once per import
    # above it. Past the walk's fuel the carried verdict is the unbounded fold's: it reads what lies below the carrier,
    # where a fresh walk would have stopped at its exhaustion answer, and it walks to the end of each carrier's segment
    # to read it
    below =
      t:
      prelude.any rebuildClosed.at (declaredWrapped t)
      && !(prelude.any rebuildClosed.owed (declaredWrapped t));
    # `copyAt`'s walk (same fuel, order and short-circuit), stopping at a carrier whose verdict was taken over the slot
    # it still declares (`rebuildClosed.wraps`) and reading that verdict's `key`
    walk =
      key: owed:
      let
        go =
          fuel: t:
          isAttrs t
          && (
            owed t
            ||
              fuel > 0
              && (
                if t ? __declaredBelow && rebuildClosed.wraps t == t.__declaredBelow.over then
                  t.__declaredBelow.${key}
                else
                  prelude.any (go (fuel - 1)) (if t._type or null == "option" then [ t.type ] else declaredWrapped t)
              )
          );
      in
      go importedTypeWalkFuel;
    at = rebuildClosed.walk "at" (
      x: replacesVerify x || x ? __typeSelf && x ? verify && !(x.check.isV2MergeCoherent or true)
    );
    owed = rebuildClosed.walk "owed" replacesVerify;
    # the one slot `declaredWrapped` reads on `t`, read as it reads it, so comparing it forces nothing the walk does not
    wraps =
      t:
      if t ? carries then
        t.carries
      else if !(evaluatesOwnRoles t) && { } != (t.nestedTypes or { }) then
        t.nestedTypes
      else
        t.elemType or null;
    # a no-`verify` stock import's return (`mkOptionType`'s three arms below the `verify` arm), with its own verdicts
    # as one lazy `__declaredBelow` field: a later walk reaching it reads them instead of descending. A `//` copy
    # that replaces the slot no longer matches `over`, and its walk descends as before
    keep =
      r:
      if !(isAttrs r) then
        r
      else
        r
        // {
          __declaredBelow = {
            over = rebuildClosed.wraps r;
            at = prelude.any rebuildClosed.at (declaredWrapped r);
            owed = prelude.any rebuildClosed.owed (declaredWrapped r);
          };
        };
    # `rebuildClosed` over a STOCK-OWNED record stating `verify`: the top check states the coherence the record declared,
    # read as nixpkgs reads it; the rebuilds (`substSubModules`, `typeMerge`) keep the carriage as they were. A record
    # stating no `verify` keeps `rebuildClosed`'s return, an open parity defect under ADR-0039's parity-defect rule
    top =
      t:
      (
        c:
        if t ? verify && t ? typeMerge && isList (t.getSubModules or null) then
          c
          // {
            check = {
              __functor = _: c.check;
              isV2MergeCoherent = !(isV2 t) || (t.check.isV2MergeCoherent or false);
            };
          }
        else
          c
      )
        (rebuildClosed t);
    via =
      g: r:
      if
        !(
          isAttrs r
          && r ? verify
          && r ? carries
          # a record carrying a module set below it: a container nixpkgs rebuilds (`getSubModules`), or one that nests
          # (`canNest`: a union of a submodule, stating none); a leaf container, and a refined module set's own record,
          # keep the check their export derived from their `verify`, read per definition, and their identity
          && (!(r.carries ? moduleSet) && isList (r.getSubModules or null) || canNest r)
          && r ? _checkWitness
          && builtins.isFunction (r.__typeSelf or null)
        )
      then
        r
      else
        let
          # a record re-doored keeps one carriage: its unverified fold and its own check, re-carried with its `verify`
          base = r.merge.__verifiedMerge or r.merge;
          # a record re-doored: its merge was carried with a `verify` (`verifiedMerge`), which a `//` copy may have
          # replaced since, so its own rebuild may re-derive the replaced one. Told by the carriage alone, never by
          # comparing the two functions: `==` on a function answers by evaluator (nix and Determinate `false` where
          # Lix answers `true`), and closing a rebuild that already carries the same `verify` changes no value
          recarried = (r.merge or { }) ? __verifiedMerge;
          owed = rebuildClosed.stale r || recarried;
          own = r.check.__verifyProjection or r.check;
          projection = g own r.verify base;
          result =
            r
            // {
              check = projection;
              ${if own == r._checkWitness || r.check == r._checkWitness then "_checkWitness" else null} =
                projection;
              merge = rebuildClosed.verifiedMerge.stamped r (
                rebuildClosed.verifiedMerge r.verify (
                  if base ? v2 then base else rebuildClosed.verifiedMerge.lifted own base
                )
              );
            }
            # a rebuild carrying no `verify` of this record's (`owed`): its completion's (`stale`), or the
            # record's own where its merge was carried before (`recarried`), so the record's own rebuild may re-derive a
            # replaced one
            // (if owed then rebuildClosed.carried r.verify r else { })
            # and the relation beside such a rebuild answers a join without it: the join carries this record's `verify` too
            // (
              if owed && r ? typeMerge then
                {
                  typeMerge =
                    f:
                    let
                      j = r.typeMerge f;
                    in
                    if j == null then null else rebuildClosed.rebuilt r.verify j;
                }
              else
                { }
            )
            # a functor whose `type` is the record itself names the record this door returns, so a relation nixpkgs asks
            # with the functor alone (a redeclaration) reads this record's `verify`, a `//` copy's replaced one included;
            # read when asked, as the functor's `type` may be the record this door returns
            // (
              if r ? functor then
                {
                  functor =
                    r.functor
                    // (
                      if r.functor ? type then
                        { type = if isAttrs r.functor.type then result else r.functor.type; }
                      else
                        { }
                    );
                }
              else
                { }
            );
        in
        result;
    # a module-set record's rebuild or join `r` carrying `verify`, as nixpkgs' `fixupOptionType` mounts a declared option
    # and a redeclared union asks its member: `rebuildClosed.verify` below the root (the rebuild keeps its own check, a
    # non-v2 one lifted, with the `verify` on its merged value, never a projection), over the fold `r`'s carriage was
    # built from, closed again under its module-set rebuild (`carried`)
    rebuilt =
      vf: r:
      if !(isAttrs r) then
        r
      else
        rebuildClosed.verify false vf (
          if (r.merge or { }) ? __verifiedMerge then r // { merge = r.merge.__verifiedMerge; } else r
        )
        // rebuildClosed.carried vf r;
    # a module-set record's rebuild answered through `rebuilt`, published under `substSubModules` alone: it carries a
    # `verify` its completion's rebuild does not, so it IS a rewrite, and the witness keeps naming the completion's.
    # One closure is never published under both fields: a reader comparing the pair (`importedOwnSubstructure`,
    # `stale`) by `==` over a function answers by evaluator (nix and Determinate "rewritten", Lix "the export's own"),
    # and a re-door then closes the rebuild on one evaluator and takes the base's on another
    carried =
      vf: r:
      if !(isList (r.getSubModules or null) && r ? substSubModules) then
        { }
      else
        {
          substSubModules = m: rebuildClosed.rebuilt vf (r.substSubModules m);
        };
    # a record's rebuild is the one its completion's export published (`_substSubModulesWitness`), closed over that
    # completion, so it cannot carry a `verify` the record states beyond it; a rewritten one is the record's own
    stale = r: { w = r._substSubModulesWitness or null; } == { w = r.substSubModules or null; };
    # ★ A `verify` STATED WHERE A FOLD ASKS MEMBERSHIP. `verifiedMerge vf m` is `m` with `vf` read once on
    # its merged value: a v2 merge states a rejection where nixpkgs' `addCheck` states its check, in `headError` after its
    # base's, so a union choosing its member by `headError` moves on to the next one, and its value refuses by name for a
    # reader that takes the value past the `headError` (gen's called forms do); a wrapper over one reads its `headError`
    # first, so never that value. The called form, which states no `headError`, refuses by name; `__verifiedMerge` is the
    # base, for a reader that judges a definition set itself (`importedHeadJudge`). `verifiedMerge.lifted` states a
    # non-v2 merge in the v2 protocol, which is the only one with a channel for a merged-value judgement.
    # `verifiedMerge.projection own vf base` is the check a reader asking membership per definition is given (nixpkgs'
    # union over a non-v2 member): `own`, then `vf` on `base`'s merge of the definition alone
    # (a refusal there is `false`); gen's folds read `own` (`__verifyProjection`) and the merged value's `verify`.
    # A member of `rebuildClosed`, so the library's load pays nothing for it.
    # ★ THE CHECKS A KEPT FOLD OWES. Two sites keep a type's own callable: the freeform plane, which folds by the raw one
    # (`modules.nix` `rawFold`), and a declared stock type stating a `verify`, which `homedAt` does not rebuild. Neither
    # callable reads a `verify` that a type below states. So the judgement is laid on the value the callable built: it is
    # selected before anything here is read, run once over the same pieces, and never rebuilt, so a `merge` an author
    # replaced stays the fold. `guard` holds what lays it.
    #
    # THE FREEFORM SITE'S ONE QUESTION, asked in place of `canNest`: may this type nest, or does it owe a judgement? `false`
    # is certain on both counts, so the type's raw fold is the whole answer; `true` sends the site to `canNest` and then
    # to `guard.completed`. It reads what `canNest` reads, never later than `canNest` exhausts: a step to an element
    # costs three of its fuel and one between a union's members costs one, so a self-referential type (`pkgs.formats`)
    # ends soon. Its levels are held once for the library, as `canNest`'s are, and a child is bound by formals, so a
    # visit allocates no thunk: every instance of a submodule asks this of its own freeform type. A stock map over a
    # leaf is answered by presence alone.
    owes =
      t:
      !(
        t ? nestedTypes.elemType
        && (t.getSubModules or null) == null
        && !(t ? carries || t ? canNest || t ? importedTypeWalkFuel)
        && !(
          t.nestedTypes.elemType ? verify
          || t.nestedTypes.elemType ? carries
          || t.nestedTypes.elemType ? nests
          || t.nestedTypes.elemType ? canNest
          || t.nestedTypes.elemType ? importedTypeWalkFuel
          || t.nestedTypes.elemType ? elemType
        )
        && { } == (t.nestedTypes.elemType.nestedTypes or { })
      )
      && rebuildClosed.pending.walk t;
    # Whether something is owed BELOW `t`, by what a record states it wraps: `copied`, a `verify` whose record's `merge`
    # does not carry it (`verifiedMerge.asked`); `modules`, a stock submodule, whose options only its evaluation shows.
    # No functor of a type that wraps nothing is read, and no module set evaluated. A type gen folds asks
    # its own elements. At the fuel's end the answer is `true`: the judgement follows the value, which ends. `walk` is the
    # walk of `owes`.
    pending =
      let
        # nothing is at or below: a leaf stating no `verify`
        leaf =
          t:
          !(isAttrs t)
          ||
            !(t ? verify)
            && (t.getSubModules or null) == null
            && { } == (t.nestedTypes or { })
            && (t._type or null) != "option";
        # a union's member stating a `verify` at its own position, carried or not, gen's own types included: where no
        # member admits the value, nixpkgs' union hands the definition on as it is
        member =
          fuel:
          {
            nestedTypes ? { },
            ...
          }@t:
          fuel > 0
          && (
            replacesVerify t
            ||
              (
                (t.functor.name or null) == "either"
                || (t.functor.name or null) == "nullOr"
                || (t.functor.name or null) == "unique"
                || (t.functor.name or null) == "coercedTo"
              )
              && prelude.any (m: isAttrs m && member (fuel - 1) m) (builtins.attrValues nestedTypes)
          );
        # a stock union asks its own members one level down, so the rest of a `oneOf` is walked once
        offered =
          fuel: t:
          if (t.functor.name or null) == "either" && !(t ? mergeDefs) then
            replacesVerify t
          else
            member fuel t;
        # its levels are held once for each question, as `canNest`'s are, so a visit allocates no thunk for its fuel
        below =
          unions: p:
          let
            go =
              fuel:
              let
                next = go (fuel - 1);
                # formals, so a child is bound and not a thunk
                children =
                  {
                    nestedTypes ? { },
                    ...
                  }:
                  each nestedTypes;
                each =
                  {
                    elemType ? null,
                    left ? null,
                    right ? null,
                    ...
                  }@n:
                  if elemType != null then
                    !(leaf elemType) && next.at elemType
                  else if left != null then
                    !(leaf left) && (next.at left || unions && offered fuel left)
                    || !(leaf right) && (next.at right || unions && offered fuel right)
                  else
                    prelude.any (t: !(leaf t) && next.at t) (builtins.attrValues n);
              in
              rec {
                at =
                  t:
                  if (t._type or null) == "option" then
                    !(leaf t.type) && at t.type
                  else
                    (t ? verify || (t.getSubModules or null) != null) && p t || inside t;
                inside =
                  t:
                  !(t ? mergeDefs && !(t.mergeDefs ? unchecked))
                  && !((t.getSubModules or null) != null && t ? functor.payload.modules)
                  && (fuel <= 0 && { } != (t.nestedTypes or { }) || children t);
              };
          in
          (go importedTypeWalkFuel).inside;
      in
      {
        walk =
          let
            go =
              fuel:
              let
                next = go (fuel - 1);
                deep = go (fuel - 3);
                children =
                  {
                    nestedTypes ? { },
                    ...
                  }:
                  each nestedTypes;
                each =
                  {
                    elemType ? null,
                    left ? null,
                    right ? null,
                    finalType ? null,
                    coercedType ? null,
                    ...
                  }@n:
                  if elemType != null then
                    deep elemType
                  else if left != null && right != null then
                    next left || next right
                  else if finalType != null && coercedType != null then
                    deep finalType || deep coercedType
                  else
                    prelude.any deep (builtins.attrValues n);
              in
              t:
              if !(isAttrs t) then
                isList t
              else
                t ? carries
                || t ? nests
                || t ? __threadedForeign
                || t ? __openForeign
                || t ? canNest
                || t ? importedTypeWalkFuel
                || t ? elemType
                || (t._type or null) == "option"
                || (t.getSubModules or null) != null
                || t ? verify && replacesVerify t
                || { } != (t.nestedTypes or { }) && (fuel <= 0 || children t);
          in
          go importedTypeWalkFuel;
        copied = below true rebuildClosed.guard.copy;
        # `below` is applied once, so its levels are shared by every type asked
        modules = (inner: t: (t.getSubModules or null) != null && rebuildClosed.guard.module t || inner t) (
          below false rebuildClosed.guard.module
        );
      };
    # What a kept fold owes, and the two readers that lay it. One member, so a process laying nothing pays for one.
    guard = {
      # `d` is the freeform type as declared, asked for its own `verify`; `t` is the record the fold was taken from,
      # asked for what is below it: a threaded record states neither what it wraps nor that it nests. The record's own
      # `verify` is asked on the whole value where the record wraps a type, nests or holds a module set and the fold states
      # no pair that carries it (`verifiedMerge`'s `unjudged` does, by construction). A leaf's own `verify` is its domain,
      # the check nixpkgs' freeform site never asks either (ADR-0039 leaves it open). A root obligation states the pair
      # `freeformConfigCold` reads, and called directly it is strict.
      completed =
        d: t: raw:
        let
          below = rebuildClosed.pending.copied t;
          fold =
            if rebuildClosed.pending.modules t then
              rebuildClosed.guard.through (r: guardedMeta (r.valueMeta or { }) r.value) raw
            else
              raw;
          root =
            d ? verify
            && (statesWrapped d || d ? nests || (d.getSubModules or null) != null)
            && !(raw ? __functor.unjudged && rebuildClosed.verifiedMerge.asked d raw);
          why =
            v:
            let
              r = d.verify v;
            in
            if r == null then null else r.message or r;
          at =
            if below then
              rebuildClosed.guard.over 1 t
            else
              _: _: v:
              v;
        in
        if !root && !below then
          fold
        else if !root && !(fold ? __functor.unjudged) then
          loc: defs: at loc defs (fold loc defs)
        else
          {
            __functor = {
              __functor =
                _: _: loc: defs:
                let
                  v = fold loc defs;
                  y = at loc defs v;
                in
                if root then guardedVerify loc (why v) y else y;
              unjudged =
                loc: defs:
                let
                  below = fold.__functor.unjudged loc defs;
                  v = if fold ? __functor.unjudged then below.value else fold loc defs;
                  reason = why v;
                in
                {
                  value = at loc defs v;
                  judged =
                    if !root then
                      below.judged
                    else if fold ? __functor.unjudged then
                      x: below.judged (guardedVerify loc reason x)
                    else
                      guardedVerify loc reason;
                };
            };
          };
      # The value of a stock submodule's evaluation that settled on a freeform type, each option guarded at its own read and
      # each undeclared key judged by the same reader as Gen's own freeform site, at the read of the key. nixpkgs
      # reads that type before it has a value to return, so the callers (`guardedSubmodule`, `guardedMeta`) read it no
      # earlier. It publishes no definition of an undeclared key, so none is stated (`[ ]`).
      configuration =
        { valueMeta, value, ... }:
        let
          # A plain map needs no judge. Keep this test lazy in the options beside the key.
          free =
            if
              valueMeta.configuration.options._module.freeformType.value ? nestedTypes.elemType
              && !(
                valueMeta.configuration.options._module.freeformType.value ? verify
                || valueMeta.configuration.options._module.freeformType.value.nestedTypes.elemType ? verify
                || (
                  (
                    (valueMeta.configuration.options._module.freeformType.value.nestedTypes.elemType.name or null)
                    == "submodule"
                    || valueMeta.configuration.options._module.freeformType.value.nestedTypes.elemType
                      ? nestedTypes.freeformType
                  )
                  && valueMeta.configuration.options._module.freeformType.value.nestedTypes.elemType
                    ? functor.payload.modules
                  &&
                    (valueMeta.configuration.options._module.freeformType.value.nestedTypes.elemType.getSubModules
                      or null
                    ) != null
                )
              )
              &&
                { } == (valueMeta.configuration.options._module.freeformType.value.nestedTypes.elemType.nestedTypes
                  or { }
                )
            then
              null
            else
              (
                t:
                if !(rebuildClosed.guard.asked t) then
                  null
                else
                  (
                    set:
                    if set == null then
                      null
                    else
                      rebuildClosed.guard.judged 3
                        (prelude.genList (elemAt valueMeta.configuration.options._module.freeformType.loc) (
                          length valueMeta.configuration.options._module.freeformType.loc - 2
                        ))
                        set
                        (
                          if rebuildClosed.guard.keyed set then
                            value
                          else
                            builtins.removeAttrs value (attrNames valueMeta.configuration.options)
                        )
                        null
                  )
                    (rebuildClosed.guard.freeformType t)
              )
                valueMeta.configuration.options._module.freeformType.value;
        in
        if !(isAttrs value) then
          value
        else
          builtins.mapAttrs (
            n:
            if !(valueMeta.configuration.options ? ${n}) then
              (v: if free == null then v else free.${n})
            else if valueMeta.configuration.options.${n}._type or null == "option" then
              guardedAt valueMeta.configuration.options.${n}
            else
              v:
              rebuildClosed.guard.configuration {
                value = v;
                valueMeta.configuration.options = valueMeta.configuration.options.${n} // {
                  _module.freeformType = {
                    value =
                      if rebuildClosed.guard.keyed valueMeta.configuration.options._module.freeformType.value then
                        valueMeta.configuration.options._module.freeformType.value.nestedTypes.elemType
                      else
                        null;
                    loc =
                      prelude.genList (elemAt valueMeta.configuration.options._module.freeformType.loc) (
                        length valueMeta.configuration.options._module.freeformType.loc - 2
                      )
                      ++ [
                        n
                        "_module"
                        "freeformType"
                      ];
                  };
                };
              }
          ) value;
      # a nixpkgs map
      keyed = t: (t.functor.name or null) == "attrsWith" && t ? nestedTypes.elemType;
      # Skip the set's own verify, following the stock wrappers that handed off its merge at the same position.
      freeformType =
        t:
        if t == null || (t.functor.name or null) == "either" then
          null
        else if (t.functor.name or null) == "coercedTo" then
          rebuildClosed.guard.freeformType (t.nestedTypes.finalType or null)
        else if (t.functor.name or null) == "nullOr" || (t.functor.name or null) == "unique" then
          rebuildClosed.guard.freeformType (t.functor.payload.elemType or null)
        else if t ? verify then
          builtins.removeAttrs t [ "verify" ]
        else
          t;
      # Can `judged` ask anything of the merged value? A union with a plain member cannot prove refusal without
      # definitions, so a `pkgs.formats` value type ends there. Children are bound by formals and the levels held once.
      asked =
        let
          # A member must state a verify or lead to one at the same position.
          open =
            m:
            isAttrs m
            && (
              m ? verify
              ||
                !(m ? mergeDefs)
                && (
                  (m.functor.name or null) == "either"
                  || (m.functor.name or null) == "nullOr"
                  || (m.functor.name or null) == "unique"
                  || (m.functor.name or null) == "coercedTo"
                )
            );
          go =
            fuel:
            let
              next = go (fuel - 1);
              below =
                {
                  left ? null,
                  right ? null,
                  finalType ? null,
                  elemType ? null,
                  ...
                }@n:
                t:
                if elemType != null then
                  fuel <= 0 || next elemType
                else if left != null then
                  open right && open left
                else if finalType != null then
                  fuel <= 0 || next finalType
                else
                  (t.functor.name or null) == "attrTag"
                  && (fuel <= 0 || prelude.any (o: next (o.type or null)) (builtins.attrValues n));
              at =
                {
                  nestedTypes ? { },
                  ...
                }@t:
                t ? verify && rebuildClosed.guard.copy t
                ||
                  !(t ? mergeDefs && !(t.mergeDefs ? unchecked))
                  && !(rebuildClosed.guard.submodule t)
                  && below nestedTypes t;
            in
            t: isAttrs t && at t;
        in
        go importedTypeWalkFuel;
      # a stock submodule, whatever a `//` renamed it to or states beside it
      module = t: (t.getSubModules or null) != null && t ? functor.payload.modules;
      # At the stock freeform reader, only module-set records may read getSubModules before their roles.
      submodule =
        t:
        ((t.name or null) == "submodule" || t ? nestedTypes.freeformType)
        && t ? functor.payload.modules
        && (t.getSubModules or null) != null;
      copy = e: replacesVerify e && !(e ? merge && rebuildClosed.verifiedMerge.asked e e.merge);
      # `v`, the value `t`'s fold built from `defs`, with every owed copy below `t` judged; `t`'s own `verify` is its site's
      over =
        site: t: loc: defs: v:
        rebuildClosed.guard.judged site loc (
          if t ? verify then builtins.removeAttrs t [ "verify" ] else t
        ) v (map (d: d.value) defs);
      # A callable handed `seen`, a reader of the v2 answer it takes its value from: a stock submodule's options are judged
      # by the configuration that answer names (`guardedMeta`). A stock `merge` reads `self.v2`, so the reader is laid
      # there; gen's own carriages (`carryBy`, `lifted`) read `self.seen`; a `verifiedMerge` is laid again over its base,
      # where its stamp says it is still the one gen laid. A callable that reads neither, a function or a replaced
      # `__functor`, is returned as it is: its value names no evaluation (README, known limits).
      through =
        seen: m:
        if !(isAttrs m) then
          m
        else if m ? over && rebuildClosed.verifiedMerge.asked m.over m then
          rebuildClosed.verifiedMerge m.over.verify (rebuildClosed.guard.through seen m.__verifiedMerge)
        else if m ? __functor.unjudged && !(m ? __verifiedMerge) then
          m.__functor.__functor m.__functor (m // { inherit seen; })
        else
          m
          // {
            inherit seen;
          }
          // (
            if m ? v2 then
              {
                v2 =
                  args:
                  let
                    r = m.v2 args;
                  in
                  r // { value = seen r; };
              }
            else
              { }
          );
      # ★ A DECLARED STOCK TYPE STATING ITS OWN `verify`, WHAT IS BELOW IT JUDGED. `homedAt` rebuilds no such record, so its
      # own fold served what an element rejects: a container's `verify` adds a judgement and takes none away. The record
      # keeps its fold, its `verify` and its callable. A rejection at its own position (a `nullOr`'s or a union's member) is
      # stated in `headError`, so a union above moves on to its next member; one below is at that position's read.
      # `__guardedSubmodule` marks it laid, as `guardedSubmodule` marks its own.
      stated = t: if t ? verify then rebuildClosed.guard.marked t else t;
      # The same for a stock type stating none, where no rebuild reaches what it owes (`completedOver`'s `coercedTo`).
      marked =
        t:
        let
          copied = rebuildClosed.pending.copied t;
          modules = rebuildClosed.pending.modules t;
          # an import whose exported `merge` states no v2 answer keeps the author's callable beside its checked fold
          base = if isV2 t then t.merge else t.mergeDefs.unchecked or t.merge;
          merge =
            if base ? v2 then
              base
              // {
                v2 =
                  args:
                  let
                    r = base.v2 args;
                    v = if modules then guardedMeta (r.valueMeta or { }) r.value else r.value;
                    k = rebuildClosed.guard.judged.answer 2 args.loc (builtins.removeAttrs t [ "verify" ]) v (
                      map (d: d.value) args.defs
                    );
                    bad = copied && r.headError == null && k.why != null && k.why != false;
                  in
                  r
                  // {
                    headError = if bad then { message = k.why; } else r.headError;
                    value =
                      if !copied then
                        v
                      else if bad then
                        guardedVerify args.loc k.why v
                      else
                        rebuildClosed.guard.judged.at 2 args.loc k v;
                  };
              }
            else
              {
                # the base, for a union's head judgement, which moves on from a reason and not from a throw
                __verifiedMerge = base;
                __functor =
                  _: loc: defs:
                  rebuildClosed.guard.over 2 t loc defs (base loc defs);
              };
        in
        if t ? __guardedSubmodule || !(t ? merge) || !(copied || modules) then
          t
        else if t ? mergeDefs.unchecked then
          # an import is folded by its checked fold: gen's reading of the same v2 answer, or the checked fold judged
          t
          // {
            __guardedSubmodule = true;
            # what a foreign container's fold calls
            merge =
              if isV2 t then
                merge
              else
                {
                  __verifiedMerge = t.merge;
                  __functor =
                    _: loc: defs:
                    rebuildClosed.guard.over 2 t loc defs (t.merge loc defs);
                };
            mergeDefs = t.mergeDefs // {
              __functor =
                _:
                if isV2 t then
                  v2Fold (t // { inherit merge; })
                else if base ? v2 then
                  checkedFold (
                    if t.check ? __verifyProjection then t // { check = t.check.__verifyProjection; } else t
                  ) (v2Fold (t // { inherit merge; }))
                else
                  loc: defs: rebuildClosed.guard.over 2 t loc defs (t.mergeDefs loc defs);
            };
          }
        else
          t
          // {
            __guardedSubmodule = true;
            inherit merge;
          };
      # A member's `verify` on its merged value `v`, after the ones owed at its own position below it: the reason, or `null`
      refuses =
        t: loc: defs: v:
        let
          k = rebuildClosed.guard.judged.answer 2 loc (builtins.removeAttrs t [ "verify" ]) v (
            map (d: d.value) defs
          );
        in
        if
          !(
            t ? __guardedSubmodule && isV2 t && !(t ? mergeDefs.unchecked)
            || t ? typeMergeRel && !(t ? mergeDefs.unchecked)
          )
          && rebuildClosed.pending.copied t
          && k.why != null
          && k.why != false
        then
          k.why
        else
          t.verify v;
      # `v`, each owed copy's `verify` laid on the value at its declared position and read only there, by the constructor
      # the functor names. `site` is where the fold is kept: 1 the freeform plane, 2 a declared type; 0 is a frontier rebuilt inside
      # a stock submodule. Sites 3 and 4 are the corresponding freeform and element reads of a stock merged value,
      # which has no definition evidence. A kept fold is the author's to choose, so below a `//` override of a constructor's `merge` the value
      # is judged at what it returns, where the rebuilt frontier (`frontierOf`) does not walk one. A `merge` may return a value
      # of another type. Gen asks a `verify` of every value along a freeform type's maps, lists and nullables (1) and in a
      # rebuilt frontier (0); everywhere else, only of a value its type's `check` takes. `ps` is the
      # definition values the fold merged at this position, before any coercion below the root, or `null` where they are
      # not known (a definition stating a property, a coercion already applied above).
      judged =
        let
          priority = import ./priority.nix { inherit prelude; };
          # the definitions at this position as nixpkgs' `mergeDefinitions` reads them: properties discharged,
          # overrides filtered, order markers sorted (the lazyAttrsOf split's `dischargeDefAt` pass)
          dischargeProperties =
            ps0:
            let
              w = priority.filterOverrides (
                builtins.concatMap priority.dischargeDefAt (
                  map (p: {
                    file = "<definition>";
                    value = p;
                    at = [ ];
                  }) ps0
                )
              );
            in
            map (d: d.value) (
              if builtins.any (d: priority.isOrderMarker d.value) w then priority.sortProperties w else w
            );
          plain = ps: ps == null || prelude.all (p: !(isAttrs p && p ? _type)) ps;
          resolved = ps: if plain ps then ps else dischargeProperties ps;
          known = ps: ps != null && plain ps;
          none = {
            why = null;
            to = null;
            ps = null;
            site = 2;
          };
          # why `e`'s own `verify` rejects `v`, asked of a value its own `check` takes: a `verify` refines its type, and an
          # author's `merge` may return a value of another
          refused =
            e: v:
            if
              e ? check
              && !(e ? __typeSelf && !(e ? _checkWitness))
              && !((e.check.__verifyProjection or e.check) v)
            then
              null
            else
              (r: if r == null then null else r.message or r) (e.verify v);
          # `e`'s own `verify`, as its site asks it: of every value where gen asked it before (see `site`), else of its type's
          asked =
            site: e: v:
            if site == 2 || site == 4 then
              refused e v
            else
              (r: if r == null then null else r.message or r) (e.verify v);
          apart = site: if site == 1 || site == 3 then site + 1 else site;
          # does a union's member take these definitions, as nixpkgs asks it: its v2 merge's `headError` over them all, else
          # its `check` of each
          admits =
            l: m: ps:
            if isV2 m then
              (m.merge.v2 {
                loc = l;
                defs = map (value: {
                  file = "<definition>";
                  inherit value;
                }) ps;
              }).headError == null
            else
              prelude.all m.check ps;
          union = e: isAttrs e && (e.functor.name or null) == "either" && e ? nestedTypes.left;
          # a constructor that adds no step, by the name its functor keeps
          alternatives = n: n == "either" || n == "nullOr" || n == "unique" || n == "coercedTo";
          member =
            site: l: m: v: by: ps:
            if union m && !(m ? mergeDefs) && !(rebuildClosed.guard.copy m) || admits l m by then
              answer (apart site) l m v ps
            else
              none // { why = prelude.foldl' (why: p: if why != false then why else rejects m p) false by; };
          # Why a member taking no definition `v` rejects it: the reason of a `verify` it states at its own position, or
          # `false`, a value that is not of its type.
          rejects =
            m: v:
            if !(isAttrs m) then
              false
            else if m ? verify && refused m v != null then
              refused m v
            else if alternatives (m.functor.name or null) then
              prelude.foldl' (why: x: if why != false then why else rejects x v) false (
                builtins.attrValues (m.nestedTypes or { })
              )
            else
              false;
          # Why no member of `m` can have made `v`: every one rejects it by a `verify` at its own position, else `false`.
          refusal =
            m: v:
            if !(isAttrs m) then
              false
            else if m ? verify && refused m v != null then
              refused m v
            else if union m then
              (if refusal m.nestedTypes.right v == false then false else refusal m.nestedTypes.left v)
            else if (m.functor.name or null) == "coercedTo" then
              refusal (m.nestedTypes.finalType or null) v
            else if alternatives (m.functor.name or null) && v != null then
              refusal (element m) v
            else
              false;
          element = e: e.nestedTypes.elemType or e.functor.payload.elemType;
          # What `v` answers at `e`'s own position, through the constructors that add no step: `why`, the reason a copy
          # there rejects it, `false` where a union has no member taking the definitions (nixpkgs' refusal), else `null`;
          # `to`, the container whose elements are below, or `null`.
          # ★ WHICH MEMBER OF A UNION MADE `v` is asked of the definitions, as nixpkgs' `either` asks it: the first that
          # takes them. Where its `verify` rejects what it made, the union passes on to its next member, asked of that
          # value. Where the definitions are not known (below a coercion that ran), nothing says which member it was, and
          # `v` is refused only where every member rejects it. A rebuilt frontier (`site` 0)
          # is asked of the value there, as its own fold was.
          answer =
            site: l: e: v: ps:
            if isAttrs e && rebuildClosed.guard.copy e then
              (
                r:
                if r.why != null && r.why != false then
                  r
                else
                  (why: if why == null then r else none // { inherit why; }) (asked site e v)
              )
                (inside site l e v ps)
            else
              inside site l e v ps;
          inside =
            site: l: e: v: ps:
            if
              !(isAttrs e)
              || e ? mergeDefs && !(e.mergeDefs ? unchecked)
              || (
                if e ? nestedTypes && site >= 3 then
                  rebuildClosed.guard.submodule e
                else
                  rebuildClosed.guard.module e
              )
              || { } == (e.nestedTypes or { })
            then
              none
            else if union e then
              (
                ps:
                if ps == null && site != 0 then
                  none
                  // {
                    why = (r: if r == false then null else r) (
                      if site < 3 then
                        refusal e v
                      else
                        let
                          # Without definitions, only a terminal refinement reached through distinct transparent wrappers
                          # supplies a refusal. A wrapper's check could ask a member that never ran.
                          at =
                            seen: t:
                            let
                              name = t.functor.name or null;
                            in
                            if !(isAttrs t) || name == "either" then
                              false
                            else if alternatives name then
                              if builtins.elem name seen || (v == null && name != "coercedTo") then
                                false
                              else
                                at (seen ++ [ name ]) (if name == "coercedTo" then t.nestedTypes.finalType or null else element t)
                            else if t ? verify && { } == (t.nestedTypes or { }) && !(t ? functor.payload.modules) then
                              (why: if why == null then false else why) (refused t v)
                            else
                              false;
                        in
                        if at [ ] e.nestedTypes.right == false then false else at [ ] e.nestedTypes.left
                    );
                  }
                else
                  (
                    a:
                    if a.why == null then
                      a
                    else
                      (b: if b.why == null || a.why == false then b else a) (
                        member site l e.nestedTypes.right v (if a.why != false || ps == null then [ v ] else ps) ps
                      )
                  )
                    (member site l e.nestedTypes.left v (if ps == null then [ v ] else ps) ps)
              )
                ((ps: if known ps && ps != [ ] then ps else null) (resolved ps))
            else if
              !(builtins.isString (e.functor.name or null) && sameValue.foreignForwarding ? ${e.functor.name})
              || site == 0 && frontierOf e == [ ]
            then
              none
            else if sameValue.foreignForwarding.${e.functor.name}.level != false then
              {
                why = null;
                to = e;
                ps = resolved ps;
                inherit site;
              }
            else if e.functor.name == "coercedTo" then
              coerced site l e v (resolved ps)
            else if site >= 3 && e.functor.name == "nullOr" && v == null then
              none
            else if e.functor.name == "nullOr" && (site == 1 || site == 3) && v != null then
              answer site l (element e) v (resolved ps)
            else if (element e).check v then
              answer (apart site) l (element e) v (resolved ps)
            else if v == null then
              none
            else
              none // { why = rejects (element e) v; };
          # `coercedTo`: a definition the fold coerced (its own test: the coercion side admits it alone) is judged by a copy
          # on that side, at the definition the fold consumed; the merged value then at `finalType`
          coerced =
            site: l: e: v: ps:
            let
              k = e.nestedTypes.coercedType;
              bad =
                if known ps && replacesVerify k then
                  prelude.foldl' (
                    a: p:
                    if a != null then
                      a
                    else if admits l k [ p ] then
                      refused k p
                    else
                      null
                  ) null ps
                else
                  null;
            in
            if bad != null then
              none // { why = bad; }
            else if e.nestedTypes.finalType.check v then
              answer (apart site) l e.nestedTypes.finalType v (
                if known ps && !(prelude.any (p: admits l k [ p ]) ps) then ps else null
              )
            else
              none;
          # each key's definitions, in order, where every definition is a set of them: grouped once for the whole value
          keyed =
            ps: if known ps && prelude.all isAttrs ps then builtins.zipAttrsWith (_: vs: vs) ps else { };
          # the definitions of a function's result, as nixpkgs' `functionTo` merges them
          called = ps: a: if known ps && prelude.all isFunction ps then map (p: p a) ps else null;
          items =
            site: l: x: ps: v:
            let
              # an element nixpkgs' listOf drops (a property discharging to nothing) is dropped here too
              flat =
                if known ps && prelude.all isList ps then
                  builtins.filter (p: !(isAttrs p && p ? _type) || priority.dischargeProperties p != [ ]) (
                    builtins.concatLists ps
                  )
                else
                  null;
              whole = flat != null && length flat == length v;
            in
            prelude.genList (
              i:
              judgeAt site (l ++ [ "[entry ${toString (i + 1)}]" ]) x (elemAt v i) (
                if whole then [ (elemAt flat i) ] else null
              )
            ) (length v);
          entries =
            site: l: x: ps: v:
            let
              flat = if known ps && prelude.all isList ps then builtins.concatLists ps else [ ];
              # entry by entry where the names agree and no entry states a property (an order marker moves it)
              whole =
                length flat == length v
                && prelude.all (
                  i:
                  isAttrs (elemAt flat i)
                  && isAttrs (elemAt v i)
                  && attrNames (elemAt flat i) == attrNames (elemAt v i)
                  && plain (builtins.attrValues (elemAt flat i))
                ) (prelude.genList (i: i) (length v));
            in
            prelude.genList (
              i:
              if isAttrs (elemAt v i) then
                builtins.mapAttrs (
                  n: u:
                  judgeAt (apart site) (
                    l
                    ++ [
                      "[entry ${toString (i + 1)}]"
                      n
                    ]
                  ) x u (if whole then [ (elemAt flat i).${n} ] else null)
                ) (elemAt v i)
              else
                elemAt v i
            ) (length v);
          # `v` below its position: each element judged at its own read
          below =
            site: l: e: ps: v:
            if e.functor.name == "attrTag" then
              (
                if isAttrs v then
                  (
                    ks:
                    builtins.mapAttrs (
                      n: u:
                      if e.nestedTypes ? ${n}.type then
                        judgeAt (apart site) (l ++ [ n ]) e.nestedTypes.${n}.type u (ks.${n} or null)
                      else
                        u
                    ) v
                  )
                    (keyed ps)
                else
                  v
              )
            else if isList v then
              (
                if e.functor.name == "attrListOf" then
                  entries site l (element e) ps v
                else
                  items site l (element e) ps v
              )
            else if isFunction v then
              (a: judgeAt (apart site) l (element e) (v a) (called ps a))
            else if isAttrs v && v ? __functor then
              v // { __functor = _: a: judgeAt (apart site) l (element e) (v a) (called ps a); }
            else if isAttrs v then
              (ks: builtins.mapAttrs (n: u: judgeAt site (l ++ [ n ]) (element e) u (ks.${n} or null)) v) (
                keyed ps
              )
            else
              v;
          at =
            site: l: k: v:
            if k.to == null then v else below k.site l k.to k.ps v;
          judgeAt =
            site: l: e: v: ps:
            # a leaf, the common element, answers at its own position alone
            if
              !(isAttrs e)
              || (
                if site >= 3 then
                  rebuildClosed.guard.submodule e
                  || { } == (e.nestedTypes or { }) && (e.getSubModules or null) == null
                else
                  (e.getSubModules or null) == null && { } == (e.nestedTypes or { })
              )
            then
              (if isAttrs e && rebuildClosed.guard.copy e then guardedVerify l (asked site e v) v else v)
            else
              let
                k = if rebuildClosed.guard.copy e then answer site l e v ps else inside site l e v ps;
              in
              guardedVerify l (if k.why == false then null else k.why) (
                if k.to == null then v else below k.site l k.to k.ps v
              );
        in
        {
          __functor = _: judgeAt;
          inherit answer at;
        };
    };
    verifiedMerge = {
      __functor =
        _: vf: m:
        {
          __verifiedMerge = m;
          __functor = {
            __functor =
              _: _: loc: defs:
              let
                v = m loc defs;
              in
              guardedVerify loc (vf v) v;
            # The same value unjudged, beside the guard that judges it, for the one reader that knows which keys are
            # undeclared: gen's freeform site (`modules.nix` `freeformConfigCold`). A base stating its own pair is asked first.
            unjudged =
              loc: defs:
              let
                below = m.__functor.unjudged loc defs;
                value = if m ? __functor.unjudged then below.value else m loc defs;
                own = guardedVerify loc (vf value);
              in
              {
                inherit value;
                judged = if m ? __functor.unjudged then (x: below.judged (own x)) else own;
              };
          };
        }
        // (
          if m ? v2 then
            {
              v2 =
                args:
                let
                  r = m.v2 args;
                  # The verify's answer where the base accepts. Where the base rejects, the value the record states:
                  # it refuses, as `exportTypeWith`'s guarded `v2` does, the base's own refusal kept where its value
                  # throws first. One binding for both, so a rejection allocates no second one, and a rejected value
                  # nobody reads is never forced.
                  e =
                    if r.headError == null then
                      vf r.value
                    else
                      builtins.seq r.value (
                        throw "gen-merge: the value of option `${showOption args.loc}' was read past its own refusal: ${
                          r.headError.message or "its definitions are rejected"
                        }"
                      );
                in
                if r.headError != null then
                  r // { value = e; }
                else if e == null then
                  r
                else
                  r
                  // {
                    # nixpkgs' protocol states `headError.message` a string; `verify`'s reason may be a lazy record
                    headError.message = e.message or e;
                    value = guardedVerify args.loc e r.value;
                  };
            }
          else
            { }
        );
      # THE EVIDENCE OF WHICH `verify` A PAIR ASKS. A door laying `verifiedMerge` on a record's `merge` stamps the merge
      # with the `verify` slot of the record it returns, and with the merge's own two folds. `asked` reads it: the record's
      # `verify` and both folds are still the slots stamped, so no `//` has rewritten one since. Slots are compared with
      # `==`, which holds two functions equal only where they are one slot (a set-valued `verify` is compared through),
      # so what was not stamped, or was replaced, reads unasked and is asked again.
      stamped =
        r: m:
        m
        // {
          over =
            builtins.intersectAttrs { verify = null; } r
            // builtins.intersectAttrs {
              __functor = null;
              v2 = null;
            } m;
        };
      asked =
        t: m:
        m ? over
        &&
          m.over == builtins.intersectAttrs { verify = null; } t
          // builtins.intersectAttrs {
            __functor = null;
            v2 = null;
          } m;
      # Members of `verifiedMerge`, so a process asking no `verify` and laying no merge pays for neither.
      projection = own: vf: base: {
        __functor =
          _: v:
          own v
          && (
            let
              r = builtins.tryEval (
                vf (
                  base
                    [ "<definition>" ]
                    [
                      {
                        file = "<definition>";
                        value = v;
                      }
                    ]
                ) == null
              );
            in
            r.success && r.value
          );
        isV2MergeCoherent = true;
        __verifyProjection = own;
      };
      # `m` with `c0` stated in the v2 protocol as nixpkgs' `addCheck` states its check: on every definition, in
      # `headError` after `m`'s own where `m` is v2 (`checkDefsForError`, naming the definitions it rejects), and its
      # value is `m`'s. A non-v2 `m` states no `headError` of its own, so `c0` is its whole one
      lifted = c0: m: {
        __functor =
          if m ? __functor.unjudged then
            {
              __functor = _: self: if self ? seen then rebuildClosed.guard.through self.seen m else m;
              inherit (m.__functor) unjudged;
            }
          else
            (self: if self ? seen then rebuildClosed.guard.through self.seen m else m);
        # The head stays lazy for metadata readers: only a value read needs the verdict. A non-v2 `m` has no record to
        # extend, so its own is written whole rather than built and then updated.
        v2 =
          args:
          let
            r = m.v2 args;
            headError =
              # the rejected definitions are listed only on a rejection; `modules.nix`'s `showDefs` line, spelled here:
              # taking it as an argument costs the library's load
              if m ? v2 && r.headError != null then
                r.headError
              # `args` is a variable, so binding `defs` by a call allocates no thunk where `args.defs` would; it pays for
              # the guarded `value` below, and nothing is forced before the head is asked
              else if ({ defs, ... }: builtins.all (d: c0 d.value) defs) args then
                null
              else
                {
                  message = "Definition values:${
                    concatStringsSep "" (
                      map (d: "\n- In `${toString (d.file or "<unknown-file>")}': ${prelude.renderValue d.value}") (
                        filter (d: !(c0 d.value)) args.defs
                      )
                    )
                  }";
                };
          in
          if m ? v2 then
            r
            // {
              inherit headError;
              value =
                if headError == null then
                  r.value
                else
                  builtins.seq r.value (
                    throw "gen-merge: the value of option `${showOption args.loc}' was read past its own refusal: ${
                      headError.message or "its definitions are rejected"
                    }"
                  );
            }
          else
            {
              inherit headError;
              value =
                if headError == null then
                  m args.loc args.defs
                else
                  builtins.seq (m args.loc args.defs) (
                    throw "gen-merge: the value of option `${showOption args.loc}' was read past its own refusal: ${headError.message}"
                  );
              valueMeta = { };
            };
      };
    };
  };

  # The rebuild of a foreign container over the thread marker, and whether it THREADS: judged on
  # the ORIGINAL record, position by position (`threadsAt`). `null` where the record has no rebuild
  # to call (nixpkgs never calls one where `getSubModules` is null, so an absent or null one
  # rebuilds nothing).
  rebuiltOver =
    refusal: t: f:
    let
      s = t.substSubModules or null;
    in
    if isFunction s || isAttrs s && s ? __functor then
      s (threadMarker refusal (e: f e // { __genThreadMark = true; }))
    else
      null;

  # A record's declared positions, by name, as the walks read them (`declaredWrapped`'s reading,
  # keyed): `nestedTypes` unless it is an output of the record's own evaluation (the own-evaluation rule), and a
  # top-level `elemType`. An `attrTag` tag is an option record, read at its type.
  positionsOf =
    t:
    let
      # `evaluatesOwnRoles` in its pre-guard order: `carries` first (a carried record is answered without its functor),
      # then the payload, before `getSubModules`, which a marker rebuild (`threadsAt`) can state and fail to compute
      nested =
        if
          isAttrs t
          && !(
            t ? carries.moduleSet
            || !(t ? carries) && ((t.functor or { }).payload or null) ? modules && evaluatesOwnRoles t
          )
        then
          t.nestedTypes or { }
        else
          { };
      asType = v: if isAttrs v && (v._type or null) == "option" then v.type else v;
    in
    if !(isAttrs t) then
      { }
    else
      prelude.mapAttrs (_: asType) (nested // (if t ? elemType then { inherit (t) elemType; } else { }));

  # DOES THE MARKER REBUILD THREAD? Judged on the ORIGINAL record against its rebuild, position by
  # position, never on what the rebuild says it consumed:
  #   - every position the original declares that MAY NEST comes back in the rebuild as the marked
  #     element (a gen record), or as a record that threads in turn by this same rule;
  #   - every position the original declares that may NOT nest is a SIBLING the rebuild also hands
  #     the marker to. It must not substitute: its own `substSubModules` over the marker answers
  #     `null` (it has no module set to lose: a leaf, `either`), and the rebuild keeps it as an
  #     option type. A sibling that answers anything else would receive the marker in place of the
  #     module set nixpkgs leaves it, whether it evaluates the list (`submoduleWith`), stores it
  #     (`deferredModuleWith`), relabels it, or drops `getSubModules` from its rebuild. A sibling
  #     whose `getSubModules` is not a list states no module set, and the walk does not ask it:
  #     `s marker` is the walk's own call, one nixpkgs never makes, and an override that reads its
  #     stock rebuild's `null` aborts on it uncatchably. The sibling still receives
  #     whatever the container's own rebuild hands it, which this does not decide: one that stores a
  #     module set while stating none is an open defect at `threadedForeign`.
  # A sibling's answer is a value, read to weak head normal form only; a rebuild that reads the
  # marker as modules meets its import, which throws the import refusal (`threadMarker`), so a
  # consumer the declarations do not show still refuses by name, never folding an empty module.
  # Bounded by the walks' fuel, refusing by name at exhaustion, as `declaresNestingAt` does.
  threadsAt =
    door: loc: t:
    let
      refusal = nestingImportRefusal door loc t;
      marker = threadMarker refusal (e: e);
      sibling =
        o: r:
        let
          s = if isAttrs o then o.substSubModules or null else null;
        in
        (
          (o.getSubModules or null) == null
          || !(isList (o.getSubModules or null))
          || !(isFunction s || isAttrs s && s ? __functor)
          || s marker == null
        )
        && isAttrs r
        && r ? merge;
      go =
        fuel: o: r:
        if o ? carries || isNesting o then
          isAttrs r && (r ? __genThreadMark || !(canNest o) && r ? merge)
        else if fuel <= 0 then
          throw refusal
        else
          let
            po = positionsOf o;
            pr = positionsOf r;
            pair =
              k:
              let
                a = po.${k};
                b = pr.${k} or null;
              in
              if isList a then
                isList b
                && length a == length b
                && prelude.all (i: one (elemAt a i) (elemAt b i)) (builtins.genList (i: i) (length a))
              else
                !(isList b) && one a b;
            # a position that declares positions of its own is walked in step; one that declares none
            # is a sibling (a leaf, a module set read as a whole)
            one =
              a: b:
              if isAttrs a && (a ? carries || isNesting a || positionsOf a != { }) then
                go (fuel - 1) a b
              else
                sibling a b;
          in
          isAttrs r && r ? merge && prelude.all pair (attrNames po);
      r = rebuiltOver refusal t (e: e);
    in
    # not under `tryEval`: a throw from the container's own closure keeps its own words, and the
    # walk's own refusals (exhaustion, the marker's import) are the import refusal already
    go importedTypeWalkFuel t r;

  # ── AN UNRECOGNISED CONTAINER THREADS THROUGH ITS OWN REBUILD (owner-ruled arm (T)) ─
  # A foreign container outside the six, declaring a gen nesting element, is rebuilt by its own
  # `substSubModules`, handed a module list that carries a marker (`threadMarker`). Every stock
  # container's rebuild calls its element's `substSubModules`, and a gen element answers the marker
  # with itself (`exportType`); the marker's function returns that
  # element with its `merge` replaced, so the container keeps its own merge and check (`coercedTo`
  # keeps its `coerceFunc`). Two rebuilds:
  #   capture  — the element's merge RECORDS each site (loc, defs), so the container's own merge is
  #              the split: the key walk reads which element positions exist and what defs each gets.
  #   threaded — the element's merge is the engine's threaded twin at position ++ (eloc - loc).
  # With no accessor (called) it refuses as the import refusal does. A rebuild that does not THREAD
  # (`threadsAt`: every declared position that may nest comes back marked, every other declared
  # position is a sibling with no module set to lose) is refused by name, as F2 α requires: a
  # container that drops its argument would otherwise reach the nested tree through the bridge, a
  # second ROOT evaluation outside this one graph, which loses one graph (ADR-0012), the declared
  # identity of the tree's options (ADR-0034's rider, ADR-0025 item 1) and costs an evaluation per
  # tree. ★ AN OPEN DEFECT, NOT A PRICE (the owner's parity-defect rule, 2026-10-09, rule 1; ruled
  # 2026-10-10): where nixpkgs serves the shape (a foreign `either` or
  # `oneOf` holding a gen submodule below `coercedTo` or `uniq`, or a hand-rolled container that
  # does not thread), the refusal stays until gen serves it. No threading door lands: nixpkgs' own
  # rebuild cannot change, and a carrier on the gen element fails the delivery check and leaks. A
  # foreign ROOT stating a module set is mounted as nixpkgs mounts it instead, where that rebuild
  # declares no gen element (`homedRootAt`).
  #
  # ★ THE BOUNDARY (ADR-0014, ADR-0023): a FOREIGN closure, the container's own `merge` and `check`,
  # runs inside gen's evaluation with a gen-threaded element fold under it. No foreign engine
  # evaluates the tree: the channel is entered only from `homedAt` in gen's own evaluation, the
  # marker is never handed out, and the bridge is not reached.
  #
  # ★ THE STATED PRICES: `unique`'s message is lost on rebuild (nixpkgs' own rebuild drops it too);
  # the tree's tombstone answers `substSubModules` inside this channel, and an element handed into a
  # rebuild answers `check` in gen's words and `getSubModules` with `null` where it may nest
  # (`genFace`); the container's merge runs three times per option (the split, the steps read, the
  # threaded fold) against nixpkgs' once. The domain is a container whose rebuild forwards its
  # argument and whose merge does not inspect element values; the first half is refused by name
  # above, and the second has no predicate here. Inside it sits a position the declarations do not
  # show whose merge STORES the handed list (`deferredModule`): its value carries the marker item,
  # silent on inspection, and refuses by name where the list is evaluated (the marker's import).
  # ★ AN OPEN DEFECT, NOT A PRICE (the owner's parity-defect rule, 2026-10-09, rule 1; ruled
  # 2026-10-10): a DECLARED sibling whose `getSubModules` does not show
  # the module set it stores (`deferredModuleWith` stating `null`) is not asked by `threadsAt`, and a
  # container that rebuilds it hands it the marker. It is SILENT on inspection (gen reads `<gen-merge
  # thread marker>` where nixpkgs reads `static`; rule 4 ranks it first) and refused by name where
  # the stored list is evaluated. Beside it, uncatchable: an override of a nixpkgs `either` or
  # `oneOf` (or any foreign record) below a threaded container, whose rebuild dereferences its
  # stock rebuild's `null`, aborts where nixpkgs serves (204 shapes at b4b4688); a container's own
  # rebuild of a sibling is the same class. PU is not built; no construction is in view.
  # ── OPEN CHILDREN OF A FOREIGN FOLD: SERVED AS VALUES, REFUSED AS NODES (V-β) ───────────
  # A foreign container outside the six, declaring a gen nesting element, is folded by its own merge:
  # rebuilt through its own `substSubModules` (`rebuiltOver`), so its `merge` and `check` are its own,
  # and its gen element folds each call's definitions as ONE root evaluation of that nested tree
  # (`openAccessor`), which is what the foreign merge would receive from any module system. The
  # nested trees it folds are not nodes of the graph: the key walk records one `open` position
  # there, and every graph read of it refuses by `openChildRefusal`. The reason is the root gap: a
  # foreign merge folds a nested tree once per CALL, and the graph identifies a child once per KEY.
  #
  # `rootRebuilds` is the routing site's answer to "does nixpkgs' fix-up rebuild the records below
  # the option's root?", or `null` where the site has none (`homedAt`). At `homedRootFixed` it is
  # fixed (`isOptionRoot site`): the record folds by its `merge`, and its own `emptyValue` is the
  # record nixpkgs keeps there. At `homedAt` it is the accessor's: the record states `mergeDefs`, so
  # the engine's threaded twin hands the fold its accessor and the fold asks `ev.child ev`; its own
  # `emptyValue` is the record written, and `__openEmpty` beside it states whether the fix-up reaches
  # it and the rebuild's empty value, which `threadedAs`' `whenEmpty` reads. A fold handed no
  # accessor (the value-only called fold) folds as nixpkgs' unfixed fold does, with `false`.
  # At `homedAt` the record's own `check` is the record written's, in the re-home's form, as a recognised
  # container's re-home carries it. At `homedRootFixed` the record keeps the rebuild's: the written check rides on
  # its fold (`checkedThreaded`), which names the container.
  #
  # A ROOT THE OPEN FOLD CANNOT CARRY STAYS ON THE THREADED FOLD. The open fold restores a foreign refinement only on a
  # witnessed record at its container's declared position (`carriedElement`, by witness). A record there that states no
  # witness and may nest (a nixpkgs container over the gen element, refined by `addCheck` or a `// { check }` or not:
  # a foreign record's rewritten check cannot be told from its stock one) is rebuilt through its own
  # `substSubModules`, and every check on it or below it is erased with nothing to restore it. Such a root is routed as
  # before the open path (`threadedForeign`), so each of its cells keeps the threaded fold's answer, a named refusal
  # where that fold refuses; the open fold never serves it unchecked. A witnessed record ends the question: a gen
  # element is `carriedElement`'s, and a gen container carries its own element's checks.
  foreignBelow =
    t:
    # The walk already found nesting. When every immediate position is foreign,
    # the nesting must be below a foreign type, regardless of its canNest flag.
    (
      !(t ? elemType || t ? carries || t ? functor.payload.modules)
      && !(builtins.any (d: d ? _checkWitness || d ? type || isList d) (
        builtins.attrValues (t.nestedTypes or { })
      ))
    )
    || (
      let
        ds = prelude.concatMap (v: if isList v then v else [ v ]) (prelude.attrValues (positionsOf t));
      in
      prelude.any (d: isAttrs d && !(d ? _checkWitness) && canNest d) ds
      || !(prelude.any (d: d ? _checkWitness) ds)
    );
  openChildRefusal =
    group: loc: t:
    "gen-merge: graph: option ${
      if group == null then "at the `mkOptionType' door" else "`${showOption group}'"
    }: the nested trees at and below `${
      if loc == null then "<the type>" else showOption loc
    }' are folded by the foreign merge of `${nameOf t}', so they are served as the option's value and are not nodes of this evaluation's graph. This is a stated exception to the one graph: a foreign merge folds a nested tree once per CALL, and the graph identifies a child once per KEY, and a foreign merge's calls need not be one to one with keys. Read the option value, or use a native container when its merge semantics fit${(import ./definition-text.nix).uniqueAdvice t}";
  # The open path's evaluation accessor: the export `bridge`, never `exportBridge` (whose
  # `rootRebuilds = false` a `//` would copy silently), stating the root answer `rr`, and handing
  # every definition of a site whose record states `nests.declAt` a `declAt` that refuses by the
  # exception's text. An entry that never reads `declAt` never forces it.
  openAccessor =
    rr: root: loc: t:
    bridge
    // {
      rootRebuilds = rr;
      child =
        site:
        bridge.child (
          site
          // {
            # stamped only where the site's own record states the address, per call: an inner site
            # states its own `nests`, and an unflagged type is handed `{ file; value; }`
            defs =
              if site.nests.declAt or false then
                map (d: d // { declAt = throw (openChildRefusal loc site.loc t); }) site.defs
              else
                site.defs;
            # THE OPEN ROOT'S ANCHOR, on every call, flagged or not: the child is a root of its own, so its addresses
            # are minted under the call's position (`seedDeclAts`' `addrsFor`); it replaces any anchor the site
            # inherited from an enclosing open root
            open = [ { open = site.loc; } ];
          }
          // (if root == null then { } else { __openRoot = root; })
        );
    };
  openForeign =
    rootRebuilds: root: door: loc: t:
    let
      refusal = nestingImportRefusal door loc t;
      # the element as the container's closure reads it: gen's own check, and no module set for an
      # element that may nest
      genFace =
        e:
        e
        // {
          check =
            if e ? verify && !(e ? carries) then
              (v: e.verify v == null)
            else if e ? admits then
              e.admits
            else
              e.check;
          getSubModules = if canNest e then null else e.getSubModules;
        };
      nt = t.nestedTypes or { };
      checkedThreaded = checkedFold {
        inherit (t) check;
        description = nameOf t;
      };
      declared = prelude.attrValues nt ++ (if t ? elemType then [ t.elemType ] else [ ]);
      carriedElement =
        e: fold:
        let
          rewritten = filter (
            d: isAttrs d && d ? _checkWitness && d._checkWitness == e._checkWitness && rewritesCheck d
          ) declared;
        in
        if e ? _checkWitness && rewritten != [ ] then checkedFold (head rewritten) fold else fold;
      # The empty value nixpkgs' fold reads off the element it is handed, under root answer `rr`: the
      # export's where the fix-up rebuilds, else the copy of `e` declared at the element's position
      # (matched by witness as `carriedElement` matches, below any foreign record the marker passes
      # through, bounded by the walks' fuel). The root is asked first, so a rebuilding root never searches.
      openEmpty =
        rr: e:
        let
          go =
            fuel: ds:
            prelude.concatMap (
              d:
              if !(isAttrs d) then
                [ ]
              else if d ? _checkWitness then
                (if d._checkWitness == e._checkWitness then [ d ] else [ ])
              else if fuel > 0 then
                go (fuel - 1) (
                  prelude.concatMap (v: if isList v then v else [ v ]) (prelude.attrValues (positionsOf d))
                )
              else
                [ ]
            ) ds;
          ws = go importedTypeWalkFuel declared;
        in
        if !(e ? _checkWitness) || rr || length ws != 1 then
          e.emptyValue
        else
          (head ws).emptyValue or e.emptyValue;
      rebuilt =
        rr: root:
        rebuiltOver refusal t (
          e:
          genFace e
          // {
            emptyValue = openEmpty rr e;
            merge = carriedElement e (
              eloc: edefs:
              # A copy can refine the settled result even when its constructor accepts every definition.
              if e ? verify then
                mergeDefsThreaded (openAccessor rr root loc t) eloc e edefs
              else
                # the tree the element states, as the engine's threaded fold hands it (`modules.nix` `threadedWith`)
                (
                  if
                    e ? nests
                    && (e.mergeDefs.completed or null) != null
                    && e.nests != (e.mergeDefs.completed.nests or null)
                  then
                    (
                      ev:
                      e.mergeDefs.threaded (
                        ev
                        // {
                          child =
                            site: ev.child (if isAttrs site && site ? nests then site // { inherit (e) nests; } else site);
                        }
                      )
                    )
                      (openAccessor rr root loc t)
                  else
                    e.mergeDefs.threaded (openAccessor rr root loc t)
                )
                  eloc
                  edefs
            );
          }
        );
      fold = rr: root: checkedThreaded (importedFold (rebuilt rr root));
      base = rebuilt (if rootRebuilds == null then true else rootRebuilds) root;
      written = t.emptyValue or { };
      check =
        if t.check.isV2MergeCoherent or false || isV2 t then
          t.check
        else
          witnessRecord t.check // { isV2MergeCoherent = true; };
    in
    if !(threadsAt door loc t) then
      # Preserve the refusal at the key that actually demands the failed rebuild.
      threadedForeignWith false door loc t
    else if rootRebuilds != null then
      base
      // {
        __openForeign = true;
        getSubModules = t.getSubModules or null;
        substSubModules = t.substSubModules;
        merge = fold rootRebuilds root;
        emptyValue = if rootRebuilds then base.emptyValue else written;
      }
    else
      base
      // {
        __openForeign = true;
        getSubModules = t.getSubModules or null;
        substSubModules = t.substSubModules;
        inherit check;
        merge = fold true null;
        emptyValue = written;
        __openEmpty = {
          reached = rebuildsRecord t;
          rebuilt = importedEmpty base;
        };
        mergeDefs = {
          __functor = _: fold false null;
          threaded =
            ev:
            fold (ev.child ev) (if ev.containerNodes or false then ev.child { rootEntry = true; } else null);
        };
      };
  threadedForeign =
    door: loc0: t:
    threadedForeignWith (threadsAt door loc0 t) door loc0 (selfAnsweringOver door loc0 t);
  # M3: a raw `// { verify }` copy inherits its base's `substSubModules`, whose closure answers the thread marker
  # with the BASE (`exportTypeWith`'s `rebuild`); closed here so the copy answers with itself, as a gen element does.
  # A met record stating the meet's `verify` (`meetOf`'s `verified`) inherits its JOIN's rebuild the same way.
  answersBase = x: replacesVerify x || x ? __meetJoin && x ? verify;
  selfAnswering =
    x:
    if
      isAttrs x
      && answersBase x
      && (isFunction (x.substSubModules or null) || (x.substSubModules or null) ? __functor)
      && !(x ? __genSelfAnswer)
    then
      let
        x1 = x // {
          __genSelfAnswer = true;
          substSubModules =
            m:
            let
              f = threadElementOf m;
            in
            if f != null then f x1 else x.substSubModules m;
        };
      in
      x1
    else
      x;
  # the declared element, closed (a copy) or homed at its position (a foreign container holding an owed copy below,
  # which re-homing or this same thread entry closes in turn); any other element is left as declared
  selfAnsweringOver =
    door: loc: t:
    let
      # `carriedAt "element"`, read as it reads a record carrying no role (a threaded container is foreign)
      e = if t ? carries then carriedAt "element" t else t.functor.payload.elemType or null;
    in
    # presence first: a declared element stating no `verify` that carries a role (a gen record) owes nothing here, and
    # pays one test; only a copy, or a foreign record that may hold one below, binds more
    if !(isAttrs e) || !(e ? verify) && e ? carries then
      t
    else
      let
        f = t.functor or null;
        e1 =
          if answersBase e then
            selfAnswering e
          # a foreign element holding below it a copy THIS entry closes (`answersBase`: a met record's verify too)
          else if
            !(e ? carries)
            && (
              # `copyAt answersBase`, its reach shared with `declaresNestingAt`'s: it stops below a gen nesting element
              # and a record answering `declaresNesting`, where that walk stops (bound here, not in the library's `let`,
              # which every evaluation pays)
              let
                go =
                  fuel: t:
                  isAttrs t
                  && (
                    answersBase t
                    ||
                      fuel > 0
                      && !(t ? declaresNesting)
                      && !(isNesting t)
                      && prelude.any (go (fuel - 1)) (
                        if t._type or null == "option" then [ t.type ] else declaredWrapped t
                      )
                  );
              in
              go importedTypeWalkFuel e
            )
          then
            # a single-element foreign wrapper is closed by this same entry, its own marker answer rebuilt in turn
            # (no second threaded fold); any other foreign element is homed at its position
            (
              if isAttrs (e.functor.payload.elemType or null) then
                selfAnsweringOver door loc e
              else
                (if door ? stock then homedAt "evalModuleTree" else homedAt door) loc e
            )
          else
            null;
        x =
          if e1 != null && isAttrs f && isFunction (f.type or null) && (f.payload or null) ? elemType then
            f.type (f.payload // { elemType = e1; })
          else
            null;
      in
      # C1: the wrapper as declared, only its answer to the thread marker rebuilt: its own check, merge and every
      # field its functor does not rebuild are kept (np.addCheck and a `//` overlay keep the base's functor)
      if isAttrs x then
        t
        // {
          substSubModules = m: if threadElementOf m != null then x.substSubModules m else t.substSubModules m;
        }
      else
        t;
  threadedForeignWith =
    let
      # The refinement carried on an element of container `t` by its witness alone: the first declared
      # record among `t`'s direct positions that `e`'s witness names and whose `check` is rewritten.
      carriedElement =
        t: e: fold:
        let
          nt = t.nestedTypes or { };
          declared = prelude.attrValues nt ++ (if t ? elemType then [ t.elemType ] else [ ]);
          rewritten = filter (
            d: isAttrs d && d ? _checkWitness && d._checkWitness == e._checkWitness && rewritesCheck d
          ) declared;
        in
        if e ? _checkWitness && rewritten != [ ] then checkedFold (head rewritten) fold else fold;
      # The refinement an element of foreign container `t` owes, carried on its fold: the check declared
      # at the element's own position where the chain attributes one (`attributedAt`), else
      # `carriedElement`'s. The walk is read once per application to `(t, e)`, outside the fold's
      # per-call arguments.
      # ★ AN OPEN DEFECT, NOT A PRICE (the owner's parity-defect rule, 2026-10-09, rule 1): where the
      # chain is not attributed (a container with two or more positions outside the table), one witness
      # names every position holding the record, so `carriedElement` applies the first refined one's
      # check to an element folded at any of them: a refusal at a position that owes none, and silence
      # at a refined position below the container's direct ones. Neither is accepted semantics.
      refinedFold =
        let
          # A foreign rebuild hands each element back as the record its `substSubModules` closes over, from
          # before any refinement, so the refinement the element owes is found by its witness on the declared
          # side. Every `sameValue.foreignForwarding` row forwards to ONE role (`forwardStep`'s foreign arm),
          # so along a chain of such rows the element's position is a function of the container alone: the
          # first witnessed record the chain reaches is the one declared at the element's own position, at
          # any depth. `null` where the chain leaves the table (an unrecognised record, `attrTag`, a gen
          # container), reaches another witness, or exhausts the fuel: no position is attributed, and nothing
          # is refused here.
          attributedAt =
            fuel: e: d:
            if !(isAttrs d) then
              null
            else if d ? _checkWitness then
              (if d._checkWitness == e._checkWitness then d else null)
            else if fuel <= 0 then
              null
            else
              let
                st = forwardStep d;
              in
              if st != null && st ? row then attributedAt (fuel - 1) e st.element else null;
          refinedFold =
            t: e: fold:
            let
              a = if e ? _checkWitness then attributedAt importedTypeWalkFuel e t else null;
            in
            if a == null then
              carriedElement t e fold
            else if rewritesCheck a then
              checkedFold a fold
            else
              fold;
        in
        refinedFold;
      # The refusal at a threaded element folded where the container's merge does not expose it
      # (`threadedForeign`), in the import refusal's form.
      unexposedRefusal =
        door: loc: t:
        "${doorAt door loc}the option type `${nameOf t}' folds its gen nesting element at a position its "
        + "own merge does not expose when the option is merged (inside a value it returns, such as a "
        + "function body), so that nested tree cannot be threaded into this evaluation. Declare the tree "
        + "at a position the merge returns as a value, or state `declaresNesting = false' on the type and "
        + "take the stated price: a nested tree it forwards to is then evaluated standalone";
      # The stated-step refusal's text: a chain keyed by the step its functors state,
      # whose merge folded no element of its own at the key read, `at`.
      statedStepRefusal =
        door: at: t:
        "${doorAt door at}the option type `${nameOf t}' states (its functors) that its gen element sits "
        + "one key below it, under a lazy `attrsWith', and its merge did not fold that key's own element "
        + "there: the merge was overridden, so the functor misstates it, and this tree cannot be keyed "
        + "where it is read. Declare the element under a container whose merge is its constructor's, or "
        + "state `declaresNesting = false' on the type and take the stated price: a nested tree it "
        + "forwards to is then evaluated standalone";
    in
    let
      # `canNest`'s walk at `t` with `fuel` left, held as a value so a reader descending the same chain
      # shares it: `v` is the walk's answer, in its order and with its short-circuit; `cut` is whether it
      # took its exhaustion branch; `at` holds each child's walk by its `nestedTypes` key. A walk that never
      # exhausts forces the same records and answers the same at any larger fuel, so an uncut `v` is
      # `canNest`'s answer wherever the child is asked afresh, and a cut one is not (a `false` is never
      # cut: exhaustion answers `true`). `at` is stated only where `declaredWrapped` reads `nestedTypes`
      # (no `carries`, not evaluating its own roles, a non-empty `nestedTypes`): there the walk's child
      # at a key is the record a forward step reads at that key. Elsewhere it is empty, and a reader asks
      # afresh, never by position. A record the walk decides by presence (not an attrset, nesting, or
      # stating `canNest`) is not descended by it, so it holds no `at` and no binding: forcing any record
      # runs only those presence tests, and an undecided one's answer is read when `v` or `cut` is.
      walk =
        fuel: t:
        if !(isAttrs t) then
          {
            v = false;
            cut = false;
            at = { };
          }
        else if isNesting t || t ? __threadedForeign then
          {
            v = true;
            cut = false;
            at = { };
          }
        else if t ? canNest then
          {
            v = t.canNest;
            cut = false;
            at = { };
          }
        else
          let
            keyed =
              !(t ? carries) && !(evaluatesOwnRoles t) && isAttrs (t.nestedTypes or null) && t.nestedTypes != { };
            at =
              if keyed then
                builtins.mapAttrs (
                  _: w: if isList w then map (walk (fuel - 1)) w else walk (fuel - 1) w
                ) t.nestedTypes
              else
                { };
            ws =
              if keyed then
                prelude.concatMap (w: if isList w then w else [ w ]) (builtins.attrValues at)
              else
                map (walk (fuel - 1)) (declaredWrapped t);
            first = prelude.findFirst (k: k.v) null ws;
          in
          {
            v = ws != [ ] && (fuel <= 0 || first != null);
            cut = ws != [ ] && (fuel <= 0 || first != null && first.cut);
            inherit at;
          };
    in
    threads: door: loc0: t:
    let
      refusal = nestingImportRefusal door loc0 t;
      via = f: if threads then rebuiltOver refusal t f else throw refusal;
      # the element as the container's closure reads it: gen's own check, and no module set for an
      # element that may nest (a nesting seam's exported face refuses both, at any depth)
      genFace =
        e:
        e
        // {
          check =
            if e ? verify && !(e ? carries) then
              (v: e.verify v == null)
            else if e ? admits then
              e.admits
            else
              e.check;
          getSubModules = if canNest e then null else e.getSubModules;
        };
      stepOf = loc: eloc: builtins.genList (i: elemAt eloc (length loc + i)) (length eloc - length loc);
      capture = via (
        e:
        genFace e
        // {
          merge = eloc: edefs: {
            __genTSite = {
              loc = eloc;
              defs = edefs;
              type = e;
            };
          };
        }
        # on a stated-step chain, a key whose every definition was discharged away holds the
        # element's empty value (nixpkgs' lazy `attrsWith`), marked so the split and the threaded
        # fold read it as a key with no element folded under it
        // (if lvT != null then { emptyValue.value.__genTEmpty = true; } else { })
      );
      # ── A CHAIN KEYED BY ITS STATED STEPS (ADR-0039's serve half,
      # ADR-0025 item 1) ─
      # A LEVEL is a chain of step-free wrappers (`unique`, `coercedTo`, `nullOr`: each folds its
      # element at its own loc, as gen's `nullOr` states with `forward = null`), then ONE
      # `attrsWith` step (any placeholder, lazy or strict). Below it sits either
      #   · on a LAZY step, step-free wrappers, then a gen element that may nest (`one`):
      #     the functors state every capture site sits one key below the fold's
      #     result, so the split keys the result's attribute names, which forces no element, and
      #     reads a site only when its element is read;
      #   · on either step, any other record that may nest (`node`):
      #     the functors state each key holds that record's fold, so each key is a CONTAINER NODE
      #     whose own walk is the record's level, read off the fold's result at that key only, and
      #     whose value is this chain's fold read at that key. A key's siblings are never forced to
      #     key it, as nixpkgs forces an element only where it is read: a strict step's key set
      #     forces each key's definitions, as nixpkgs' does, and never a key's own tree. The node
      #     keys its elements in the regime of the record whose step it splits by (`keysExactly`),
      #     as that record keys them in gen's own walk.
      # A strict step over a gen element is not a level: the eager walk reads each key's capture
      # site, which forces what nixpkgs' strict merge forces and no more, and the run stays the
      # authority there. Off a level (`null`) the eager `sitesOf` walk stays.
      #
      # A LIST LEVEL: a `listOf` step over a record that may nest, and is not a gen
      # element, is a node level whose positions are the segments nixpkgs' merge names
      # (`[definition n-entry m]`). Its functor does not state them and its result does not hold
      # them, so they are keyed from the DEFINITIONS the step folds, by gen's own `listOf` split (the
      # split a bare stock `listOf` is re-homed to), which reads each entry's definedness, as
      # nixpkgs' `filter` does, and no element's tree. Keying ranks from definitions is sound only
      # where stock code folds them, and no probe of a merge can show that (any probe that differs
      # from the definitions is observable by some merge: by a value it reads, by `tryEval` over its
      # elements), so the level stands only where every record on the chain, its wrappers above the
      # step and every record below it down to the gen element, is SEEN STOCK (`seen`): its fold
      # is bound where its own functor's fresh build binds it. No function is compared. A `//`
      # override, nixpkgs' `addCheck`, a transplanted merge and any `unique` (whose lambda merge a
      # hand-built `mkOptionType` copying its functor binds at the same position) are not seen
      # stock, and keep the eager walk; so do a definition a `coercedTo` above the step coerces and
      # a result that is not a list (`at`).
      #
      # ★ AN OPEN DEFECT (parity-defect rule 1; formerly enumerated under ADR-0025 item 1):
      # where a `listOf` step is not a
      # level by that rule, a record that may nest below it is walked eagerly, and aborts uncatchably
      # where nixpkgs serves with an element whose own tree reads the read tree: a list below or above
      # any `unique` (`uniq (listOf (lazyAttrsOf e))` with a key below the list `mkIf` on the read
      # tree), a list on a chain with any overridden or `addCheck` record, and a list below a
      # `coercedTo` that coerces one of its definitions or one at a keyed level above it.
      #
      # ★ THE STATED PRICE, an extension of the stock-container price (owner-accepted 2026-09-25: a stock
      # container whose `merge` was overridden cannot be told from the stock one, since Nix cannot
      # compare functions): the steps are TRUSTED from the functor names, at each level. The
      # run stays the authority over which tree sits at which key. A tree the merge folds under a key
      # not its own (keys renamed, swapped or fanned out) is the host's child at its declaring
      # position where the levels are keyed from the definitions, else at the read position, read
      # where the merge put it (`movedRead`); two entries of the
      # result at one loc are each keyed at their own entry (`entryAt`). So a chain whose
      # stock-named `attrsWith` step, lazy or strict, has a merge that holds no element's tree at a
      # key read (one key deeper) is refused by name at the key read (`statedStepRefusal`), where
      # nixpkgs serves it — that refusal is an OPEN DEFECT (parity-defect rule 1),
      # not part of the price; one whose result is not an attrset keeps the eager
      # walk (below the option's own strict step, keyed over definitions, it is refused by name). The
      # same trust reaches a node's REGIME: a node keys its elements exactly where its stated
      # record's NAME says it does (`keysExactly`), so a stock-named `attrsOf`, `listOf` or `nullOr`
      # whose merge was overridden to a lazy one is keyed exactly, as its name states.
      #
      # ★ AN OPEN DEFECT, NOT A PRICE (owner's parity-defect rule, 2026-10-09, rule 1):
      # a merge that reads its elements' values. The capture fold runs the merge over
      # site records, so a merge deciding placement on a value places as the records lead it. A moved
      # read re-runs the threaded fold over this evaluation's values at the read path (`qRead`) and
      # serves the element the capture placed there; an element that fold reached otherwise, placed
      # at the key read or read while deciding placement, where the capture holds another element at
      # the key read, has its nested-tree read refused by name at its own loc, where nixpkgs serves
      # the value. Its position is not found without forcing the capture beyond the read path, which
      # forces a sibling's definedness nixpkgs does not. Below a node walked eagerly (a `listOf` that is
      # no level), an element whose own node the capture gave another key's tree, at steps that node's
      # split did not key (`movedSteps`), is refused by name at its own loc when the merge reads it,
      # naming its own position. Those causes are stated on the moved-read and moved-node paths
      # only: a value-reading merge whose capture DROPS the element (`mapAttrs`, `filter` over a value
      # a site record lacks, read with a default) makes no moved read, and its refusal names an
      # unexposed position (`unexposedRefusal`); one that reads that field without a default aborts
      # uncatchably (`attribute 'k' missing`). The refusal holds the cell above an abort or a silent
      # value (rule 3) until a construction serves nixpkgs' value without forcing a sibling's
      # definedness nixpkgs does not force.
      # `c`'s FACTS (`walk`) ride along as `w`, `null` where no walk has been taken yet: each
      # level's `canNest` is read off the FACTS its parent holds at the forward step's key, reused only
      # uncut, else walked afresh, so a chain's suffix is walked once per chain rather than once per
      # level. The two readings (a child's FACTS by key; a level's FACTS, reused or walked afresh) are
      # written where they are read rather than bound per call, and a step that holds no FACTS passes
      # none down (`null`), so a chain no level keys builds none.
      levelOf =
        c: w:
        let
          go =
            fuel: e: w:
            let
              st = forwardStep e;
              n = (e.functor or { }).name or null;
            in
            if fuel == 0 || st == null || e ? substructure then
              null
            else if !sameValue.foreignForwarding.${n}.level then
              (
                if w == null then
                  go (fuel - 1) st.element null
                else
                  go (fuel - 1) st.element (if st ? row then w.at.${st.row.forward} or null else null)
              )
            else if n == "listOf" then
              (
                if isAttrs st.element && !(st.element ? substructure) then
                  (
                    let
                      fn =
                        if w != null && st ? row && w.at ? ${st.row.forward} && !w.at.${st.row.forward}.cut then
                          w.at.${st.row.forward}
                        else
                          walk importedTypeWalkFuel st.element;
                    in
                    if fn.v then
                      {
                        node = st.element;
                        walk = fn;
                        step = e;
                        # the `coercedType` of each `coercedTo` above the step at this level (`levels`)
                        list = [ ];
                        # the level `lv` over the definitions `ds` the step folds and the fold's result
                        # `r`: the level carrying the split's readers (`es`) and the result as a view
                        # keyed by their segments, or the eager walk (`lv = null`) where a definition is
                        # not a list, one is a `coercedType`'s, or the result is not a list
                        at =
                          oloc: lv: loc: ds: r:
                          let
                            es = (constructors.listOf lv.node).split loc ds;
                          in
                          if all (d: isList d.value && all (x: !(x.check d.value)) lv.list) ds && isList r then
                            {
                              lv = lv // {
                                inherit es;
                                # each entry once, in rank order: the level's positions
                                once = es;
                              };
                              r = builtins.listToAttrs (
                                prelude.imap0 (i: x: {
                                  name = prelude.last x.loc;
                                  value = if i < length r then elemAt r i else null;
                                }) es
                              );
                            }
                          else
                            {
                              lv = null;
                              inherit r;
                            };
                      }
                    else
                      null
                  )
                else
                  null
              )
            else if n == "attrsWith" then
              (
                let
                  el = below (fuel - 1) st.element;
                in
                if el != null then
                  (
                    if e.functor.payload.lazy or false then
                      {
                        one = el;
                        step = e;
                      }
                    else
                      null
                  )
                else if isAttrs st.element && !(st.element ? substructure) then
                  (
                    let
                      fn =
                        if w != null && st ? row && w.at ? ${st.row.forward} && !w.at.${st.row.forward}.cut then
                          w.at.${st.row.forward}
                        else
                          walk importedTypeWalkFuel st.element;
                    in
                    if fn.v then
                      {
                        node = st.element;
                        walk = fn;
                        step = e;
                      }
                    else
                      null
                  )
                else
                  null
              )
            else
              null;
          # below the step: step-free wrappers down to the gen element, whose capture site the
          # wrappers' merges return unchanged at the step's key (not `nullOr`, whose merge returns
          # `null` in place of the site where every definition is `null`). It reads `canNest` itself: its
          # one reading is the gen element at the chain's bottom, below the foreign suffix FACTS share
          below =
            fuel: e:
            let
              st = forwardStep e;
              n = (e.functor or { }).name or null;
            in
            if fuel == 0 || !(isAttrs e) then
              null
            else if e ? substructure then
              (if canNest e then e else null)
            else if st != null && (n == "unique" || n == "coercedTo") then
              below (fuel - 1) st.element
            else
              null;
        in
        go importedTypeWalkFuel c w;
      # a record's levels, decided once per record: a `node` level carries the level of the record
      # its step states (`next`), so no key re-walks it; a level carries its `step`, the record
      # whose split it is. A key whose value nixpkgs forces only where it is read, a strict
      # step's key as much as a lazy one's, is a node: keying below it needs its value, and only
      # its own group may force that.
      levels =
        clean: c: w:
        let
          lv = levelOf c w;
        in
        if lv != null && lv ? node then
          (
            let
              # this level's records, its wrappers and its step
              via = map (x: x.e) (
                builtins.genericClosure {
                  startSet = [
                    {
                      key = 0;
                      e = c;
                    }
                  ];
                  operator =
                    x:
                    if
                      x.key < importedTypeWalkFuel
                      &&
                        (sameValue.foreignForwarding.${
                          if builtins.isString (x.e.functor.name or null) then x.e.functor.name else ""
                        } or null
                        ).level or null == false
                    then
                      [
                        {
                          key = x.key + 1;
                          # unguarded: `forwardStep` answers `null` for a record stating `forward` but no
                          # `carries.element`, and this read then aborts as it did before that answer existed;
                          # no cell reaches it
                          e = (forwardStep x.e).element;
                        }
                      ]
                    else
                      [ ];
                }
              );
              # SEEN STOCK: `x` is what its own functor builds, as far as its fold is concerned: its
              # `merge` and `substSubModules`, and each attribute of a record `merge`, are bound where a fresh
              # build binds them (a `//` override binds them where it is written); no function is compared
              seen =
                x:
                let
                  f = x.functor or { };
                  n = f.name or null;
                  ts = builtins.attrValues (x.nestedTypes or { });
                  r =
                    if n == "coercedTo" then
                      (
                        if builtins.isFunction (f.type or null) && length ts == 2 && all isAttrs ts then
                          f.type (head ts) (v: v) (elemAt ts 1)
                        else
                          null
                      )
                    else if builtins.isFunction (f.type or null) && (f.payload or null) ? elemType then
                      f.type f.payload
                    else
                      null;
                  at = builtins.${"unsafeGetAttrPos"};
                in
                isAttrs x
                && isAttrs r
                && at "merge" x == at "merge" r
                && at "substSubModules" x == at "substSubModules" r
                && (
                  if isAttrs r.merge then
                    isAttrs x.merge
                    && attrNames x.merge == attrNames r.merge
                    && all (k: at k x.merge == at k r.merge) (attrNames r.merge)
                  else
                    # a merge that is a function is witnessed only where it cannot reorder a list: a
                    # `functionTo`'s (its value is a function); a `unique`'s cannot be told from a
                    # hand-built type copying its functor (`mkOptionType`), so it is not witnessed
                    n == "functionTo" && !(isAttrs x.merge)
                );
              ok = clean && all seen via;
              next = levels ok lv.node lv.walk;
              # every record below the list's step, down to the gen element
              rest = map (x: x.e) (
                builtins.genericClosure {
                  startSet = [
                    {
                      key = 0;
                      e = lv.node;
                    }
                  ];
                  operator =
                    x:
                    let
                      st = forwardStep x.e;
                    in
                    if x.key < importedTypeWalkFuel && !(x.e ? substructure) && st != null then
                      [
                        {
                          key = x.key + 1;
                          e = st.element;
                        }
                      ]
                    else
                      [ ];
                }
              );
            in
            if lv ? list && !(ok && all (x: x ? substructure || seen x) rest) then
              null
            else
              # scout D2: every level may be an `over` level, not only the option's own; a node level
              # with an `over` or a list level anywhere below it keys each key's definitions
              # (`keyed`), so the split below is handed the definitions at its own key
              overAt (
                lv
                // {
                  inherit next;
                  keyed = next != null && (next ? over || next ? list || next.keyed or false);
                }
                // (
                  let
                    # (`coercedTo` states `coercedType` and `finalType`: the first by name order, read without naming it)
                    types = map (x: head (builtins.attrValues x.nestedTypes)) (
                      filter (x: ((x.functor or { }).name or null) == "coercedTo") via
                    );
                  in
                  if lv ? list then
                    {
                      list = types;
                      inherit types;
                    }
                  else
                    { inherit types; }
                )
              )
          )
        else
          lv;
      # no FACTS at the entry: the first level's reading walks its element afresh and the levels below
      # share that walk; a chain's walk is shared within this call, never across calls
      lvT = levels true t null;
      # ── THE OPTION'S OWN STRICT STEP OVER A STOCK LAZY STEP (arm OV) ─
      # A strict step at the option's own level whose element is a stock container gen re-homes,
      # directly over the gen element (`lazyAttrsOf e`), is keyed as gen keys `attrsOf (lazyAttrsOf
      # e)`: its keys by gen's own `attrsOf` split over the option's definitions (definedness, as
      # nixpkgs' strict merge forces), and each key's lower keys over that key's definitions where it
      # is walked (`keyedOverAt`), never over its merged value, which nixpkgs forces only where
      # the key is read. Below a node the definitions at a key are not in hand, so the step stays a
      # node there.
      overAt =
        lv:
        let
          # scout D1: `unique` wrappers over the lazy step are looked through: each adds no step and
          # folds its element over the same definitions, and keying from definitions runs neither
          # merge, so its refusal stays where the key is read
          strip =
            fuel: x:
            if
              fuel > 0 && isAttrs x && !(x ? substructure) && ((x.functor or { }).name or null) == "unique"
            then
              strip (fuel - 1) ((forwardStep x).element or null)
            else
              x;
          inner = strip importedTypeWalkFuel lv.node;
          e = (forwardStep inner).element or null;
          rehomed = importedRehomeAt door loc0 inner;
        in
        if
          lv != null
          && lv ? node
          && !(lv ? list)
          && !(lv.step.functor.payload.lazy or false)
          && lv.next != null
          && lv.next ? one
          && isAttrs e
          && e ? substructure
          && rehomed != null
        then
          {
            over =
              (constructors.attrsOf (
                (if door ? stock then homedAt "evalModuleTree" else homedAt door) loc0 inner
              )).split;
            inherit (lv) step next;
          }
        else
          lv;
      chainElement = lvT.one or null;
      # `l` below `base`: the steps past it, `null` where `l` does not extend it
      under =
        base: l:
        if
          isList l && length l >= length base && builtins.genList (i: elemAt l i) (length base) == base
        then
          builtins.genList (i: elemAt l (length base + i)) (length l - length base)
        else
          null;
      # the loc of the capture site a fold result holds at key `k`, `null` where it holds none;
      # whether it holds the empty value of a key with no element folded (`capture`)
      emptyAt = r: k: (r.${k} or null) ? __genTEmpty;
      siteLocAt =
        r: k:
        let
          v = r.${k} or null;
        in
        if isAttrs v && v ? __genTSite then v.__genTSite.loc else null;
      lazySplit =
        el: loc: r:
        map (k: {
          step = [ k ];
          # the site found at `k`, whichever key's it is: its loc and its definitions
          loc =
            let
              v = r.${k};
            in
            if isAttrs v && v ? __genTSite then v.__genTSite.loc else loc ++ [ k ];
          defs =
            let
              v = r.${k};
            in
            if v ? __genTEmpty then
              [ ]
            else if isAttrs v && v ? __genTSite then
              v.__genTSite.defs
            else
              throw (statedStepRefusal door (loc ++ [ k ]) t);
          # the level's own gen element, stated by the declaration: reading the site's would force
          # the element's merge, which discharges its definitions
          type = el;
        }) (attrNames r);
      # The split of the level `lv` at `base`, over `r`, the capture fold's result read there. `ds`:
      # the definitions the walk handed the split, which a node keys over (its fold is this chain's
      # over them, read at its key). `stated`: below the option's own level, the record the level
      # above states at `base` (a node's), where the merge chose the key a site sits under, so a
      # site's loc is checked to extend `base`; `null` at the option's own level.
      splitAt =
        lv: stated: oloc: root: base: ds: r:
        if lv != null && lv ? one && isAttrs r then
          lazySplit lv.one base r
        # scout N1: an `over` level keys over its definitions alone, so its split never forces the
        # capture fold; the threaded fold's own capture stays the authority where a key is read
        else if lv != null && lv ? over then
          lv.over base ds
        else if lv != null && lv ? list then
          let
            v = lv.at oloc lv base ds r;
            node = nodeAt lv.node lv.next base v.r;
          in
          if v.lv == null then
            splitAt null stated oloc root base ds r
          else
            map (x: {
              step = [ (prelude.last x.loc) ];
              inherit (x) loc defs;
              type = node;
            }) v.lv.once
        else if lv != null && lv ? node && isAttrs r then
          let
            node = nodeAt lv.node lv.next oloc root;
          in
          # scout D2: a level with an `over` level below it (`keyed`, decided once per record) hands
          # each key's node the definitions at that key, split by the step's own name (an
          # `attrsWith` step keys its definitions by attribute, as gen's `lazyAttrsOf` does), read
          # only where the key's node is walked; any other node level is handed `ds`, as before
          if lv.keyed or false then
            let
              byKey =
                if all (d: isAttrs d.value && all (x: !(x.check d.value)) lv.types) ds then
                  builtins.listToAttrs (
                    map (e: {
                      name = head e.step;
                      value = e.defs;
                    }) ((constructors.lazyAttrsOf lv.node).split base ds)
                  )
                else
                  builtins.mapAttrs (_: _: [
                    {
                      file = "<gen-merge>";
                      value = null;
                    }
                  ]) r;
            in
            map (k: {
              step = [ k ];
              loc = base ++ [ k ];
              defs = byKey.${k} or [ ];
              type = node;
            }) (attrNames r)
          else
            map (k: {
              step = [ k ];
              loc = base ++ [ k ];
              defs = ds;
              type = node;
            }) (attrNames r)
        else
          let
            ss = sitesOf r;
            shared = if stated == null then sharedAt ss else { };
          in
          # an entry at a loc another shares is keyed at its own position (`entryAt`); below a node, a site
          # under another key (a merge moved it) at its path in the node's result
          if shared == { } && (stated == null || all (s: under base s.loc != null) ss) then
            map (s: {
              step = if stated == null then stepOf base s.loc else under base s.loc;
              inherit (s) loc defs type;
            }) ss
          else
            map (
              x:
              let
                s = x.site;
                st = under base s.loc;
              in
              {
                step =
                  if stated == null then
                    (if shared ? ${builtins.toJSON s.loc} then entryAt base s x.path else stepOf base s.loc)
                  else if st != null then
                    st
                  else
                    x.path;
                inherit (s) loc defs type;
              }
            ) (sitesAt [ ] r);
      # The node at `base` (a key of a `node` level), holding `c`, the record the level's step
      # states there; `rB` is the capture fold's result read at `base`. Its walk is `c`'s level
      # over `rB`; its value is this chain's threaded fold over the option's definitions, read at
      # `base`, with every element below `base` threaded under the node's own accessor.
      nodeAt =
        c: lv: oloc: root:
        t
        // {
          __threadedForeign = true;
          # the node keys its elements as the record whose split it runs does (`keysExactly`): the
          # step of `c`'s own level, below its step-free wrappers, else `c`; an exact stock
          # container's elements are keyed in the exact regime, as gen's own are
          keysExactly = keysExactly (if lv != null then lv.step else c);
          split =
            base: ds: splitAt lv c oloc root base ds (builtins.foldl' (v: k: v.${k}) root (under oloc base));
          mergeDefs = {
            __functor =
              _: loc: _defs:
              throw (nestingImportRefusal door loc t);
            threaded =
              _ev: loc: _defs:
              throw (nestingImportRefusal door loc t);
          };
        };
      # The host's child at `position` of accessor `ev`, folding site `s` as the threaded fold folds an
      # element (`threadedAt`'s `merge`).
      childFold =
        ev: position: s:
        refinedFold t s.type (
          eloc: edefs:
          mergeDefsThreaded (
            ev
            // {
              inherit position;
              exactAt = null;
            }
          ) eloc s.type edefs
        ) s.loc s.defs;
      # The threaded fold at `at`, `placeAt`'s placement, applied to an element's type and
      # definitions. Off it (`at.ok` false, or `un`: in the moved read's re-run, an element the
      # capture did not place at the read path), its accessor states what the walk minted and a
      # nested-tree read refuses by name, so a member that never reads the tree still answers
      # (ADR-0025 item 1). `at.other` marks an element whose own steps the capture gave another
      # element's site (`placeAt`).
      foldAt =
        at: un: eloc:
        mergeDefsThreaded (
          at.ev
          // {
            position = at.ev.position ++ (if at.st == null then [ ] else at.st);
            # The threaded fold never sets the exact-element mark (`unionNodeAt` reads it): an element it
            # folds is keyed over-approximately. A node's own walk keys its elements in its stated
            # record's regime (`keysExactly`), which this mark does not govern.
            exactAt = null;
          }
          // (
            if at.ok && !un then
              { }
            else
              {
                # What the walk minted here (`minted`, the key walk's own records) is still the
                # accessor's to state; only a read refuses.
                child =
                  site:
                  if site ? __genMergeMinted then
                    at.ev.child site
                  else
                    throw (
                      if un then
                        # the merge, over this evaluation's values, reached an element the same merge over
                        # the definitions' sites does not hold at the key read: placed there, or read
                        # while deciding placement
                        "${doorAt door eloc}the option type `${nameOf t}' reads its elements' values in its merge, "
                        + "and over this evaluation's values it reached this element, placed at the key read or read "
                        + "while deciding placement, where the same merge over the definitions' sites holds another "
                        + "element at the key read, so no nested tree of this evaluation is this element's. Declare a "
                        + "merge whose placement does not read its elements' values, or state "
                        + "`declaresNesting = false' on the type and take the stated price: a nested tree it forwards "
                        + "to is then evaluated standalone"
                      else if at.other or false then
                        # the merge read an element whose own position the same
                        # merge over the definitions' sites gave to another element
                        "${doorAt door eloc}the option type `${nameOf t}' reads its elements' values in its merge, "
                        + "and the same merge over the definitions' sites put another element at this element's own "
                        + "position, so no nested tree of this evaluation is this element's there. Declare a merge "
                        + "whose placement does not read its elements' values, or state `declaresNesting = false' on "
                        + "the type and take the stated price: a nested tree it forwards to is then evaluated "
                        + "standalone"
                      else if at.sharedLoc or false then
                        # a loc two entries of the result share
                        "${doorAt door eloc}the option type `${nameOf t}' folds two entries of its result at this "
                        + "loc, so no one nested tree is this loc's, and its merge read an element here. Declare the "
                        + "entries at distinct locs, or state `declaresNesting = false' on the type and take the "
                        + "stated price: a nested tree it forwards to is then evaluated standalone"
                      else
                        (if at.lvOn then statedStepRefusal else unexposedRefusal) door eloc t
                    );
              }
          )
        ) eloc;
      # `rd` at the node at key `k` of a `node` or list level below `base` (`placeAt`'s descent)
      nodeRd =
        rd: base: k:
        rd
        // {
          ev = (rd.ev.child { position = rd.ev.position ++ [ k ]; }).accessor;
          eb = base ++ [ k ];
        };
      # A site `s` found under a key not its own. Where its own placement is a level keyed from the
      # definitions (`placeAt`'s `over` arm), the host's child at its declaring position, which they key;
      # otherwise the host's child at the read position `rp` (steps below `rd`'s), which the result keys.
      movedRead =
        rd: rp: s:
        let
          at = declaredAt rd.root.lv rd.root.ev rd.root.base s.loc;
        in
        if at != null then
          childFold at.ev (at.ev.position ++ at.st) s
        else
          childFold rd.ev (rd.ev.position ++ rp) s;
      # The declaring position of an element folded at `l`, where a level keyed from the definitions holds
      # it: `placeAt`'s descent read off the levels alone, never the fold's result (`node`/list levels
      # descend to the node at the element's own key, an `over` level holds it); `null` elsewhere.
      declaredAt =
        lv: ev: base: l:
        let
          st = under base l;
        in
        if lv == null || st == null || st == [ ] then
          null
        else if lv ? over then
          { inherit ev st; }
        else if lv ? node && lv.next != null then
          declaredAt lv.next (ev.child { position = ev.position ++ [ (head st) ]; }).accessor (
            base ++ [ (head st) ]
          ) l
        else
          null;
      # Off a level: the value read beside the capture fold's result, an entry at a shared loc served the
      # host's child at its own position (`entryAt`), every other read as folded. The loc table is read
      # only where a site is reached.
      entriesRead =
        rd: base: rB: v:
        let
          inherit (rd) shared;
          go =
            p: r: x:
            if isAttrs r then
              (
                if r ? __genTSite then
                  (
                    if shared != { } && shared ? ${builtins.toJSON r.__genTSite.loc} then
                      childFold rd.ev (rd.ev.position ++ entryAt rd.eb r.__genTSite p) r.__genTSite
                    else
                      x
                  )
                else if isAttrs x then
                  prelude.mapAttrs (j: go (p ++ [ j ]) (r.${j} or null)) x
                else
                  x
              )
            else if isList r && isList x && length r == length x then
              builtins.genList (i: go (p ++ [ (toString i) ]) (elemAt r i) (elemAt x i)) (length x)
            else
              x;
        in
        go [ ] rB v;
      # The fold's result at a level, read where it is read: a `node` level's keys are read off
      # their nodes; a `one` level's keys are checked against their own capture sites
      # (`keyedWhereRead`); otherwise as folded.
      finishAt =
        oloc: lv: base: rB: rd: ds: v:
        if lv != null && lv ? list && !(lv ? es) then
          (
            let
              w = lv.at oloc lv base ds rB;
            in
            if w.lv != null && isList v then finishAt oloc w.lv base w.r rd ds v else v
          )
        # A list level's read check: index `i` of the threaded fold holds the entry the split ranked
        # `i` (`es`), read off it as the node at that entry (`finishAt`, `heldAt`). A stock chain's
        # fold keeps the split's ranks wherever the level stands (`seen`), so no input seen reaches
        # an outcome of its own here: it states the rank premise where an element is read, and
        # refuses at the position READ should a chain ever break it
        else if lv != null && lv ? es then
          builtins.genList (
            i:
            let
              x = elemAt v i;
              e = elemAt lv.es i;
              k = prelude.last e.loc;
            in
            if i >= length lv.es then
              throw (statedStepRefusal door (base ++ [ (toString i) ]) t)
            else if lv.next != null then
              finishAt oloc lv.next e.loc (rB.${k} or null) (nodeRd rd base k) e.defs x
            else
              heldAt rd base k [ ] (rB.${k} or null) x
          ) (length v)
        else if lv != null && (lv.keyed or false) && isAttrs rB && isAttrs v then
          let
            byKey =
              if all (d: isAttrs d.value && all (x: !(x.check d.value)) lv.types) ds then
                let
                  priority = import ./priority.nix { inherit prelude; };
                in
                builtins.listToAttrs (
                  map (x: {
                    name = head x.step;
                    value =
                      (
                        defs:
                        if all (d: !(isAttrs d.value && d.value ? _type)) defs then
                          defs
                        else
                          let
                            winners = priority.filterOverrides (builtins.concatMap priority.dischargeDefAt defs);
                          in
                          if builtins.any (w: priority.isOrderMarker w.value) winners then
                            priority.sortProperties (
                              map (w: if priority.isOrderMarker w.value then w // { at = w.at ++ [ "content" ]; } else w) winners
                            )
                          else
                            winners
                      )
                        (map (d: d // { at = [ ]; }) x.defs);
                  }) ((constructors.lazyAttrsOf lv.node).split base ds)
                )
              else
                builtins.mapAttrs (_: _: [
                  {
                    file = "<gen-merge>";
                    value = null;
                  }
                ]) rB;
          in
          prelude.mapAttrs (
            k: x:
            if lv.next != null then
              finishAt oloc lv.next (base ++ [ k ]) (rB.${k} or null) (nodeRd rd base k) (byKey.${k} or [ ]) x
            else
              heldAt rd base k [ ] (rB.${k} or null) x
          ) v
        else if lv != null && (lv ? node || lv ? over) && isAttrs rB && isAttrs v then
          prelude.mapAttrs (
            k: x:
            if lv.next != null then
              finishAt oloc lv.next (base ++ [ k ]) (rB.${k} or null) (
                if lv ? node then nodeRd rd base k else rd
              ) ds x
            else
              heldAt rd base k [ ] (rB.${k} or null) x
          ) v
        else if lv != null && lv ? one && isAttrs rB then
          keyedWhereRead rd base rB v
        else if lv == null then
          entriesRead rd base rB v
        else
          v;
      # The value read at key `k` of a `node` level whose record is not itself a level, checked where
      # each element is read (`keyedWhereRead`'s rule, one record further down): walked beside `r`,
      # the capture fold's result at `k`, an element's tree is served where its site was folded
      # under `k`. A read that reaches no element reads no site, so it forces what nixpkgs forces
      # for it. A site under another key (the merge moved it) is the moved read: below a node keyed
      # from the result, the node's child at its path `p` in the node's result, which the node's split
      # keys there (`movedRead`), or, on a chain with no list level, the threaded fold's own answer
      # at the read path (`qRead`).
      heldAt =
        rd: base: k: p: r: x:
        if isAttrs r then
          if r ? __genTSite then
            let
              l = r.__genTSite.loc;
              n = length base;
              m = if length l > n && builtins.genList (elemAt l) n == base then elemAt l n else null;
            in
            if m == k then
              x
            else
              (
                let
                  nrd = nodeRd rd base k;
                in
                if pOn then qRead rd (base ++ [ k ] ++ p) else movedRead nrd p r.__genTSite
              )
          else if isAttrs x && !(r ? __genTEmpty) then
            prelude.mapAttrs (j: heldAt rd base k (p ++ [ j ]) (r.${j} or null)) x
          else
            x
        else if isList r && isList x && length r == length x then
          builtins.genList (i: heldAt rd base k (p ++ [ (toString i) ]) (elemAt r i) (elemAt x i)) (length x)
        else
          x;
      # The threaded fold's result, read at key `k`, holds the tree folded at the site found there,
      # served where that site is its own key's (`loc ++ [ k ]`) or the key holds none; a site of
      # another key's (the merge moved it) is the moved read, as at a node (`heldAt`); a key holding
      # no site refuses here, where it is read.
      keyedWhereRead =
        rd: loc: captured: v:
        if isAttrs v then
          prelude.mapAttrs (
            k: x:
            let
              l = siteLocAt captured k;
            in
            if emptyAt captured k || l == loc ++ [ k ] then
              x
            else if l != null then
              (
                if pOn then
                  qRead rd (loc ++ [ k ])
                else
                  movedRead rd (stepOf rd.eb loc ++ [ k ]) captured.${k}.__genTSite
              )
            else
              throw (statedStepRefusal door (loc ++ [ k ]) t)
          ) v
        else
          v;
      # The capture sites of `v`, each with its path in `v`, in `sitesOf`'s order; `sharedAt`, the locs
      # two of them share (`{ }` where none is, read off one name table); `entryAt`, the steps of an
      # entry at a shared loc: the loc's own, then a marker no attribute step or index spells.
      sitesAt =
        p: v:
        if isAttrs v then
          (
            if v ? __genTSite then
              [
                {
                  site = v.__genTSite;
                  path = p;
                }
              ]
            else
              prelude.concatMap (k: sitesAt (p ++ [ k ]) v.${k}) (attrNames v)
          )
        else if isList v then
          prelude.concatMap (i: sitesAt (p ++ [ (toString i) ]) (elemAt v i)) (
            builtins.genList (i: i) (length v)
          )
        else
          [ ];
      sharedAt =
        ss:
        let
          locs = map (s: builtins.toJSON s.loc) ss;
        in
        if
          length (
            attrNames (
              builtins.listToAttrs (
                map (l: {
                  name = l;
                  value = null;
                }) locs
              )
            )
          ) == length ss
        then
          { }
        else
          prelude.filterAttrs (_: ls: length ls > 1) (builtins.groupBy (l: l) locs);
      entryAt =
        base: s: p:
        stepOf base s.loc ++ [ { entry = p; } ];
      # arm Q: chains whose moved read re-runs the fold over the elements' own values (no list level)
      hasList = lv: lv != null && (lv ? list || hasList (lv.next or null));
      pOn = lvT != null && !(hasList lvT);
      # the value at path `q` of a capture result, `null` off it
      siteAtPath =
        r: q:
        if q == [ ] then
          r
        else if isAttrs r && !(r ? __genTSite) && r ? ${head q} then
          siteAtPath r.${head q} (builtins.tail q)
        else if
          isList r && builtins.match "[0-9]+" (head q) != null && builtins.fromJSON (head q) < length r
        then
          siteAtPath (elemAt r (builtins.fromJSON (head q))) (builtins.tail q)
        else
          null;
      # the accessor and position of element `l`'s site at capture path `q` below a level `lv` at `b`
      # (`nodeRd`'s descent); below a node, the eager walk keys it at its own steps where its loc extends the
      # node's, else at its path (`splitAt`); a lazy step keys the site found at a key there (`lazySplit`)
      descendTo =
        lv: ev: b: n: l: q:
        if lv != null && lv ? node && q != [ ] then
          descendTo (lv.next or null) (ev.child { position = ev.position ++ [ (head q) ]; }).accessor (
            b ++ [ (head q) ]
          ) true l (builtins.tail q)
        else
          {
            inherit ev;
            position =
              ev.position
              ++ (
                let
                  u = under b l;
                in
                if n && lv == null && u != null then u else q
              );
          };
      # the fold's value at absolute read loc `al`, the fold re-run with every element at its own definitions
      qRead =
        rd: al:
        let
          q = under rd.root.base al;
          v =
            threadedAt q rd.shared rd.root.lv false rd.root.base rd.root.captured rd.root.ev rd.root.base
              rd.root.defs;
        in
        builtins.foldl' (x: k: if isList x then elemAt x (builtins.fromJSON k) else x.${k}) v q;
      sitesOf =
        v:
        if isAttrs v then
          (if v ? __genTSite then [ v.__genTSite ] else prelude.concatMap sitesOf (prelude.attrValues v))
        else if isList v then
          prelude.concatMap sitesOf v
        else
          [ ];
      # ★ THE RECORD'S OWN `check` RIDES ON THE THREADED FOLD, as on the six's re-home:
      # `addCheck` is `t // { check; merge; }` and keeps the base container's `substSubModules`, so
      # the rebuild returns the STOCK container and a refinement is not part of it. It is carried as
      # a checked fold around the whole threaded fold, not as a copied field, because a v2 container
      # (`coercedTo`, `attrsWith`) folds by `merge.v2` and never reads the record's `check`. A check
      # that reaches the nested tree (`unique`'s is its element's, `coercedTo`'s calls
      # `finalType.check`) reads the tree's `check`, its module-value domain, which reads only the
      # value. The verdict names the container, never its `description`,
      # which reads the element's and so the tree's refusing one.
      nt = t.nestedTypes or { };
      checkedThreaded = checkedFold {
        inherit (t) check;
        description = nameOf t;
      };
      # A refinement on the ELEMENT is carried as the engine's threaded site carries it
      # (`modules.nix` `threadedAs`). The element the rebuild hands back is the record its
      # `substSubModules` closes over, from before the refinement, so the declared element is found
      # by its witness, the one record a rewrite keeps.
      declared = prelude.attrValues nt ++ (if t ? elemType then [ t.elemType ] else [ ]);
      # The chain's threaded fold over the option's `loc` and `defs`, each element threaded under
      # `ev` at its steps below `base`, where `lv` (the level at `base`, `rB` the capture fold's
      # result there) placed it; any other element's nested-tree read refuses by name.
      threadedAt =
        qh: sh: lv: checked: base: rB: ev: loc: defs:
        let
          # One record per level, built once per fold and lazily per key (a `node` level's `sub`), so
          # an element's placement reads its level's `steps` rather than re-deriving them.
          infoAt =
            lv: checked: ds: base: rB:
            if lv != null && lv ? list && !(lv ? es) then
              (
                let
                  w = lv.at loc lv base ds rB;
                in
                infoAt w.lv checked ds base w.r
              )
            else
              rec {
                inherit
                  lv
                  checked
                  base
                  rB
                  ;
                onLevel = lv != null && isAttrs rB;
                steps = map (s: stepOf base s.loc) (sitesOf rB);
                # Where this node's capture holds a tree of another key's (a site not under `base`), the
                # steps its eager split keyed each site at (`splitAt`): its own below `base`, else its path
                # in the node's result; `null` where every site is its own key's. Read by `placeAt` only.
                movedSteps =
                  if all (s: under base s.loc != null) (sitesOf rB) then
                    null
                  else
                    map (x: if under base x.site.loc != null then stepOf base x.site.loc else x.path) (sitesAt [ ] rB);
                # off a node, a loc two entries of the result share places no element: the
                # eager split keys each entry at its own position there, and below a node it keys none
                shared = if checked then { } else sh;
                sub =
                  if !(onLevel && lv ? node) then
                    { }
                  else if lv ? es then
                    builtins.listToAttrs (
                      map (e: {
                        name = prelude.last e.loc;
                        value = infoAt lv.next true e.defs e.loc rB.${prelude.last e.loc};
                      }) lv.es
                    )
                  else if lv.keyed or false then
                    (
                      let
                        byKey =
                          if all (d: isAttrs d.value && all (x: !(x.check d.value)) lv.types) ds then
                            let
                              priority = import ./priority.nix { inherit prelude; };
                            in
                            builtins.listToAttrs (
                              map (x: {
                                name = head x.step;
                                value =
                                  (
                                    defs:
                                    if all (d: !(isAttrs d.value && d.value ? _type)) defs then
                                      defs
                                    else
                                      let
                                        winners = priority.filterOverrides (builtins.concatMap priority.dischargeDefAt defs);
                                      in
                                      if builtins.any (w: priority.isOrderMarker w.value) winners then
                                        priority.sortProperties (
                                          map (w: if priority.isOrderMarker w.value then w // { at = w.at ++ [ "content" ]; } else w) winners
                                        )
                                      else
                                        winners
                                  )
                                    (map (d: d // { at = [ ]; }) x.defs);
                              }) ((constructors.lazyAttrsOf lv.node).split base ds)
                            )
                          else
                            builtins.mapAttrs (_: _: [
                              {
                                file = "<gen-merge>";
                                value = null;
                              }
                            ]) rB;
                      in
                      prelude.mapAttrs (k: infoAt lv.next true (byKey.${k} or [ ]) (base ++ [ k ])) rB
                    )
                  else
                    prelude.mapAttrs (k: infoAt lv.next true ds (base ++ [ k ])) rB;
              };
          info0 = infoAt lv checked defs base rB;
          # Where element `eloc` is threaded: `{ ev; st; ok; }`, the accessor of the level that holds
          # it (a `node` level hands it to its key's node, `accessor`), its steps below that level,
          # and whether that level's split placed it there.
          placeAt =
            i: ev: st: eloc:
            if st == null then
              {
                inherit ev st;
                ok = false;
                lvOn = i.onLevel;
              }
            else if i.onLevel && i.lv ? over && st != [ ] then
              # an element below the option's strict step, placed off the site under its key alone
              let
                rK = i.rB.${head st} or null;
              in
              {
                inherit ev st;
                lvOn = if i.rB ? ${head st} then isAttrs rK else i.onLevel;
                ok = length st == 2 && isAttrs rK && siteLocAt rK (elemAt st 1) == eloc;
              }
            else if i.onLevel && i.lv ? node && st != [ ] && i.sub ? ${head st} then
              # an element whose own node the capture gave another key's tree, at steps that node's eager
              # split did not key: a merge reading its elements' values placed it otherwise there
              (
                if
                  i.sub.${head st}.lv == null
                  && i.sub.${head st}.movedSteps != null
                  && !(builtins.elem (builtins.tail st) i.sub.${head st}.movedSteps)
                then
                  placeAt i.sub.${head st} (ev.child { position = ev.position ++ [ (head st) ]; }).accessor
                    (builtins.tail st)
                    eloc
                  // {
                    ok = false;
                    other = true;
                  }
                else
                  placeAt i.sub.${head st} (ev.child { position = ev.position ++ [ (head st) ]; }).accessor
                    (builtins.tail st)
                    eloc
              )
            else
              {
                inherit ev;
                inherit st;
                lvOn = i.onLevel;
                ok =
                  if i.onLevel && i.lv ? one then
                    length st == 1 && siteLocAt i.rB (head st) == eloc
                  else if i.onLevel && i.lv ? node then
                    false
                  else
                    builtins.elem st i.steps && (i.shared == { } || !(i.shared ? ${builtins.toJSON eloc}));
                sharedLoc = i.shared != { } && i.shared ? ${builtins.toJSON eloc};
              };
          onLevel = info0.onLevel;
          qPos =
            eloc:
            let
              d = declaredAt lv ev base eloc;
              atQ = siteAtPath rB qh;
            in
            if under base eloc == null then
              null
            else if d != null then
              {
                inherit (d) ev;
                position = d.ev.position ++ d.st;
              }
            else if isAttrs atQ && atQ ? __genTSite && atQ.__genTSite.loc == eloc then
              descendTo lv ev base false eloc qh
            else
              # the merge's answer holds an element the capture did not place at the read path: its host
              # position is not read without forcing the capture elsewhere, so a nested-tree read refuses by name
              { unkeyed = true; };
        in
        checkedThreaded (importedFold (
          via (
            e:
            genFace e
            // {
              # The empty value nixpkgs' fold reads off the element it is handed (`mergeDefinitions`, a body nothing
              # defined). A gen element answers the rebuild with its export, built before any `//` its author wrote.
              # Where the root keeps the record written (`ev.child ev` false, as `threadedAs`' `whenEmpty` asks), it
              # is the empty value of the record declared at the element's position (the copy of `e`, matched as
              # `carriedElement` matches one), found below any foreign record the rebuild passes the marker through
              # (`coercedTo`, `uniq`, a nested `functionTo`) and never inside a gen record, which answers the marker
              # itself; where the fix-up rebuilds it, the export's own. The root is asked first, so a rebuilding root
              # never searches. Bounded by the walks' fuel.
              emptyValue =
                let
                  go =
                    fuel: ds:
                    prelude.concatMap (
                      d:
                      if !(isAttrs d) then
                        [ ]
                      else if d ? _checkWitness then
                        (if d._checkWitness == e._checkWitness then [ d ] else [ ])
                      else if fuel > 0 then
                        go (fuel - 1) (
                          prelude.concatMap (v: if isList v then v else [ v ]) (prelude.attrValues (positionsOf d))
                        )
                      else
                        [ ]
                    ) ds;
                  ws = go importedTypeWalkFuel declared;
                in
                if !(e ? _checkWitness) || ev.child ev || length ws != 1 then
                  e.emptyValue
                else
                  (head ws).emptyValue or e.emptyValue;
              # A threaded element folded at a step the split did not capture (a value the merge
              # returns, such as `functionTo`'s function body) keeps its fold, and its accessor's
              # `child` refuses by name: only a nested-tree read refuses, so a member that never
              # reads the tree still answers (ADR-0025 item 1).
              merge = refinedFold t e (
                if qh == null then
                  eloc: edefs:
                  let
                    at = placeAt info0 ev (if checked then under base eloc else stepOf base eloc) eloc;
                  in
                  foldAt at false eloc e edefs
                else
                  eloc: edefs:
                  let
                    at = placeAt info0 ev (if checked then under base eloc else stepOf base eloc) eloc;
                    mv = qPos eloc;
                  in
                  if mv != null && !(mv ? unkeyed) then
                    mergeDefsThreaded (
                      mv.ev
                      // {
                        inherit (mv) position;
                        exactAt = null;
                      }
                    ) eloc e edefs
                  else
                    foldAt at (mv ? unkeyed) eloc e edefs
              );
            }
          )
        )) loc defs;
    in
    t
    // {
      __threadedForeign = true;
      # the walk keys the split's elements in the regime of the step that holds them
      keysExactly = if lvT != null then keysExactly lvT.step else keysExactly t;
      split =
        loc: defs:
        # on a level, and only where the merge returned the attrset its functors state; any other
        # result keeps the eager walk, whose sites are found wherever the merge put them
        let
          # the foreign merge is handed nixpkgs' own definition records, `{ file; value; }`
          # (`plainDefs`): the walk's carriers stay on the gen side, in `defs`; a carrier is told apart
          # by its `at`, as in `keyWalk`, since a foreign merge may write an attrset `file` of its own
          captured = (importedFold capture) loc (
            map (
              d:
              if isAttrs d.file && d.file ? at then
                {
                  inherit (d.file) file;
                  inherit (d) value;
                }
              else
                d
            ) defs
          );
        in
        splitAt lvT null loc captured loc defs captured;
      mergeDefs = {
        __functor =
          _: loc: _defs:
          throw (nestingImportRefusal door loc t);
        threaded =
          ev: loc: defs:
          let
            captured = (importedFold capture) loc defs;
          in
          let
            # the locs two entries of this fold's result share, read by the placement and the read alike
            shared = sharedAt (sitesOf captured);
          in
          finishAt loc lvT loc captured {
            inherit ev shared;
            eb = loc;
            root = {
              lv = lvT;
              inherit ev captured defs;
              base = loc;
            };
          } defs (threadedAt null shared lvT false loc captured ev loc defs);
      };
    };

  # Whether a record states an element or members AT ALL, in any carrying spelling (`carries`, a
  # non-empty `nestedTypes`, a top-level `elemType`), or OFFERS one to merge on in its functor
  # payload's `elemType` (read only so the walk can judge the offer, `payloadOffered`). Presence only, read before
  # any walk: a record doing neither can be neither re-homed nor refused, and most records crossing a
  # door do neither, so this is what keeps the nested-tree crossing's price off every leaf and every
  # `mkOptionType` descriptor.
  statesWrapped =
    t:
    t ? carries
    || (((t.getSubModules or null) == null || !(evaluatesOwnRoles t)) && { } != (t.nestedTypes or { }))
    || t ? elemType
    # the offer, behind nixpkgs' guard as `declaresNestingAt` judges it (forcing inclusion)
    ||
      (!(t ? getSubModules) || t.getSubModules != null)
      && ((t.functor or { }).payload or null) ? elemType;

  # The import refusal's text: the door, the option where there is one, the container, what in it
  # declared the element, and the rule with the ways out that exist: one of the six, a container
  # whose rebuild threads (`threadedForeign`; in gen's own evaluation only, since the `mkOptionType`
  # door keeps this refusal), or the declared opt-out and its price.
  nestingImportRefusal =
    door: loc: t:
    let
      nested = t.nestedTypes or { };
      keys = filter (k: declaresNestingAt door loc nested.${k}) (attrNames nested);
    in
    "gen-merge: `${door}'${
      if loc == null then "" else " at option `${showOption loc}'"
    }: the option type `${nameOf t}' declares a gen nesting type as an element (${
      if keys != [ ] then "its `nestedTypes.${head keys}'" else "its `elemType'"
    }), and it cannot thread the evaluation to that nested tree here. Use attrsOf, lazyAttrsOf, "
    + "listOf, nullOr, either or oneOf; or, bound in gen's own evaluation rather than through "
    + "`mkOptionType', a container whose `substSubModules' rebuild states its element and whose "
    + "`check' does not read the nested tree; or state `declaresNesting = false' on the type and "
    + "take the stated price: a nested tree it forwards to is then evaluated standalone";

  # THE BRIDGE (item 7, OQ11 (d)): the evaluation's accessor where there is no gen evaluation — a
  # foreign engine folding a gen type through its exported `merge`. Its child is ONE root evaluation
  # of the nested tree, in the type's own CALLED mode, as the exported fold made it before the
  # sibling existed; a foreign engine carries no gen report.
  bridge = {
    position = [ ];
    containerNodes = false;
    # Asked with an accessor (`threadedAs`' `whenEmpty`), does the fix-up rebuild the record here? The accessor's own
    # `rootRebuilds`, which this record does NOT state: an accessor built from it (`bridge // { rootRebuilds = …; }`)
    # states its answer, and one that states none is refused, never handed a default
    child =
      site:
      if site ? containerNodes then
        site.rootRebuilds
          or (throw "gen-merge: an accessor built from `interface.bridge' states no `rootRebuilds': it must say whether the fix-up rebuilds the record it folds (`interface.exportBridge' is the export's, whose foreign caller hands it the record its fix-up kept)")
      else
        nestedTreeAt site.nests.calledMode site;
    # Its child for an EMPTY VALUE: the tree over none, never a merge at a position, which is the one
    # place nixpkgs evaluates a nested tree named by the placeholder.
    emptyChild = site: emptyTreeAt site.nests.calledMode site;
  };
  # The accessor an empty value folds through: the bridge's, wherever its `emptyChild` rides, and
  # the evaluation's own otherwise, whose child with an empty seed is already the tree over none.
  emptyAccessor = ev: if ev ? emptyChild then ev // { child = ev.emptyChild; } else ev;
  # A fold as the foreign protocol publishes it: through the bridge where it carries the sibling,
  # and itself where it does not (a foreign fold, or a fold nothing nests under) — the export's
  # presence arm (gate C3).
  bridged = f: if f ? threaded then f.threaded exportBridge else f;
  # The export's accessor: a foreign caller (nixpkgs' fix-up, gen's of a foreign root, a hand call) hands the exported
  # merge the record its own fix-up kept, so the record here is the one written. Do not derive a consumer accessor from
  # this record: `exportBridge // { … }` inherits `rootRebuilds = false` silently (`//` copies every field, so no record
  # can tell it was copied); derive from `bridge`, which refuses an accessor stating none
  exportBridge = bridge // {
    rootRebuilds = false;
  };

  # THE FOREIGN-PROTOCOL TYPE MERGE, which is where the engine reaches this half. A foreign partner
  # has no gen relation and never will, so the question "do these two merge?" is asked in the
  # protocol's own terms: the first type's `typeMerge` applied to the second's functor.
  #
  # BOTH operands are scanned, though only `a.typeMerge` drives the recursion and scanning `a` alone
  # is sufficient on every pair measured. It is one more bounded walk on a path that is already
  # deciding a merge, and it closes the second-operand question BY CONSTRUCTION rather than by a
  # census that would need re-running on every nixpkgs bump.
  #
  # A join the witness declines because it RENAMES an operand is still answered: it is the step's
  # carrier, and the one caller (`modules.nix` `relationMergeWithin`) meets it with every operand
  # (`rolesMet`, and `mergeTypesBy` → `metWith`), so the dropped check is owed again rather than refused.
  importedMerge =
    a: b:
    if a ? typeMerge && b ? functor && importedDecidable a && importedDecidable b then
      (
        let
          j = a.typeMerge b.functor;
          # a join the step can apply states the check and the fold an operand states; any other answer is
          # no join (the test is inline, so the pair pays no binding for it)
          k =
            if
              isAttrs j && (j ? check || !(a ? check || b ? check)) && (j ? merge || !(a ? merge || b ? merge))
            then
              joinKeepingOperands a b j
            else
              null;
        in
        if k != null then
          { merged = k; }
        else if
          isAttrs j && (j ? check || !(a ? check || b ? check)) && (j ? merge || !(a ? merge || b ? merge))
        then
          # taken PAST the witness (it renames an operand): the answer says so, and the step holds each fold
          {
            merged = j;
            holds = true;
          }
        else
          null
      )
    else
      null;

  # ── THE WITNESS: A FOREIGN JOIN MAY NOT DROP WHAT AN OPERAND STATES ─────────────────────────────
  # A foreign `typeMerge` can answer a type that no longer states an operand's own check: nixpkgs'
  # `addCheck` is `elemType // { check = …; }`, so `ints.between`, `port` and `u8` keep `int`'s
  # functor and every join of them rebuilds bare `int` (nixpkgs' own docstring calls this "broken
  # behavior see #396021"). Passing that answer on is a silent drop, which ADR-0025 item 1 forbids.
  # So a foreign join is taken only where it keeps each operand's stated NAME at every depth the
  # operand wraps a type; otherwise the pair refuses.
  #
  # ★ A REDECLARATION IS THE MEET (owner-ruled 2026-10-06). Read as a join, `port ∥
  # int → int` is an upper bound; read as the meet, which is the ruled reading, it drops `port`'s
  # check. A join this witness takes is met at the step (`lib/modules.nix` `mergeTypesBy`, through
  # `metWith`), and a relation's `meets` answer at `declaredPair` is met by the same function. A join
  # that renames past an operand is not taken here: the caller answers it as the step's carrier
  # (`importedMerge`, `foreignRel`'s `meets`) and the step meets it at every role and at the top, so
  # the witness decides only where a join is taken as is. The witness compares the relation's ANSWER with
  # each operand's own name, never one operand with the other, so it keys no identity (ADR-0034 is
  # scoped to IDENTITY).
  #
  # ★ THE WALK IS BY ROLE, KEYED ON THE OPERAND. A role the operand states and the join lacks is a
  # drop; a role the join GAINS is not, because an upper bound may wrap more than either operand.
  # nixpkgs has exactly two constructors whose wrapped-role set depends on data — `submoduleWith`
  # (`freeformType`, present only when stated) and `attrTag` (one role per tag) — and a union of
  # either grows. Positions are compared only within one role. Both records are first read in ONE
  # spelling, the foreign `nestedTypes` keys, through `roleSpelling.<role>.nested`: a gen `listOf`
  # states `element` where a foreign one states `elemType`, and without the normalisation that
  # legitimate mixed pair reads as a drop. A module set holds modules, not types, and spells as
  # nothing. The walk is fuel-bounded like `importedDecidable`, and exhaustion counts as a drop.
  #
  # ★ THE OPERAND IS READ IN THE JOIN'S VOCABULARY. A join this boundary built is a gen record, and a
  # gen record's roles are its `carries`, which is all its exported `nestedTypes` is derived from. A
  # foreign descriptor can state roles no payload carries across: `gen-schema`'s `refined`
  # keeps its base's `nestedTypes` under a `null` payload, `gen-aspects`' `aspectsRoot` states
  # `elemType` beside a payload that is the element itself. Read raw against such a join, a type
  # redeclared as ITSELF lacks a role only because the join could not spell it, and refuses. So
  # where the join is a gen record and the operand is not, the operand is read as the import
  # environment reads it; a record the import refuses stays raw. The residue, stated: a gen join
  # over a role no gen record can carry is judged at the relation that built it (`refined` asks
  # `mergeTypes` for its base), never here.
  joinRenames =
    let
      # ★ A WITNESSED REWRITE IS READ AS ITS CARRIER. The meet owes every operand whose `check` is not its
      # witness (`metWith`), so a rewrite's own check is enforced at the step whatever join is taken here;
      # what this asks is only whether the join keeps the name the CARRIER states. A met record's carrier
      # is its join (`meetOf`'s `__meetJoin`) while it is still the record `meetOf` built, whose witness
      # is its join's: a re-completion (`mkOptionType`, `defineType`) re-ties the witness to the met
      # check and carries `__meetJoin` across, and the meet then owes it nothing, so read as its join it
      # would lose that check. Whether the witness is the join's is decided by `==`, so over a foreign
      # join whose `check` is a bare function (nixpkgs `enum`, `int`, `str`) Nix and Determinate decide
      # false and the record reads as itself, while Lix compares a function with itself by pointer and
      # reads it as its join; over a functor-record `check` (nixpkgs `listOf`, `attrsOf`, `nullOr`) all
      # three read it as its join. Either reading is sound: a record read as its join has that join's
      # witness, so its own check is the join's or is owed by the meet. A `//` copy whose only
      # departure from its completion is `check` and name-carried fields (nixpkgs `addCheck`) has its
      # completion; any other record is its own.
      # Restated inline at the entry of `default.nix`'s parametric relation, for the load gates' cost;
      # the two spellings are held alike by `check-family-merge`'s carrier cell.
      bare =
        x:
        if
          x ? __meetJoin
          && x ? _checkWitness
          && x._checkWitness == (x.__meetJoin._checkWitness or x.__meetJoin.check)
        then
          bare x.__meetJoin
        else if
          builtins.isFunction (x.__typeSelf or null) && (rewritesCheck x || departsWithinCarrier x)
        then
          let
            c = x.__typeSelf null;
            names = carrierTolerated;
          in
          if
            stampOk (
              builtins.removeAttrs x names
              // builtins.intersectAttrs (builtins.listToAttrs (
                map (n: {
                  name = n;
                  value = null;
                }) names
              )) c
            )
          then
            c
          else
            x
        else
          x;
      # one name, or two the embedding table states are one record's (`joinsAs`). The row is the one
      # the RECORD reaches (`embedsOf`), never one its name collides with: a caller's `enum "string"`
      # read as `str` would let a join that dropped its check pass as keeping it.
      asOf =
        src:
        let
          x = if isAttrs src then bare src else src;
          e = embedsOf x;
        in
        if e != null && e ? joinsAs then
          e.joinsAs
        # a record the export completed under a row stating `joinsAs` (an instance row, `embeddings.enum`,
        # has no mint to reach it by) publishes that name as its functor's: read only off a completed
        # gen record, whose functor is its export's, never a `//` copy's
        else if
          x ? typeMergeRel
          && builtins.isString ((x.functor or { }).name or null)
          && builtins.any (r: (r.joinsAs or null) == x.functor.name) (builtins.attrValues embeddings)
          && builtins.isFunction (x.__typeSelf or null)
          && stampOk x
        then
          x.functor.name
        else
          x.name or null;
      sameUpToEmbedding = a: b: (a.name or null) == (b.name or null) || asOf a == asOf b;
      roles =
        x:
        if x ? carries then
          (
            if isAttrs x.carries then
              prelude.foldl' (
                acc: r:
                acc // (roleSpelling.${r} or (throw (import ./carries-text.nix (nameOf x) r))).nested x.carries.${r}
              ) { } (attrNames x.carries)
            else
              throw (import ./carries-text.nix (nameOf x) "carries")
          )
        else if evaluatesOwnRoles x then
          { }
        else
          # `attrTag`'s `nestedTypes` is `tags` itself — OPTION RECORDS, one per tag, not types. An
          # option record carries no `.name` (`_type = "option"` only), so comparing it directly at
          # the next `go` call sees `null == null` and stops without reaching the type each tag
          # actually wraps. Read at its `.type` first; every other foreign `nestedTypes` site in
          # nixpkgs' `lib/types.nix` already carries types (`elemType`, `left`/`right`,
          # `freeformType`), so this is a no-op there.
          prelude.mapAttrs (_: v: if isAttrs v && (v._type or null) == "option" then v.type else v) (
            x.nestedTypes or { }
          );
      asList = v: if isList v then v else [ v ];
      inJoinSpelling =
        j: o:
        if isAttrs j && j ? typeMergeRel && isAttrs o && !(o ? typeMergeRel) then
          (importType o).imported or o
        else
          o;
      go =
        fuel: j: o':
        let
          o = inJoinSpelling j o';
        in
        if !(isAttrs j) || !(isAttrs o) then
          false
        else if fuel <= 0 then
          true
        else if !(sameUpToEmbedding j o) then
          true
        else
          let
            rj = roles j;
            ro = roles o;
          in
          prelude.any (
            r:
            !(rj ? ${r})
            || (
              let
                wj = asList rj.${r};
                wo = asList ro.${r};
              in
              length wj != length wo
              || prelude.any (i: go (fuel - 1) (elemAt wj i) (elemAt wo i)) (prelude.genList (i: i) (length wo))
            )
          ) (attrNames ro);
    in
    go importedTypeWalkFuel;

  # The witness's refusal as a REASON, for `mergeTypesReason`: it names the join, so an author sees
  # which type their relation answered and why that answer was not taken.
  #
  # ★ "NEITHER" IS SAID ONLY WHEN NEITHER OPERAND'S CHECK SURVIVED. `joinRenames j a` and
  # `joinRenames j b` are asked SEPARATELY, because a join that keeps one operand's name (`int ∥ port
  # → int`) drops only the other — "states neither declaration's own check" is false there, the join
  # states `int`'s. Only a fold step whose join renames past BOTH operands (`between ∥ between →
  # int`, `listOf int ∥ listOf port` at the wrapped role) truly states neither.
  importedMergeReason =
    a: b:
    let
      j = if a ? typeMerge && b ? functor then a.typeMerge b.functor else null;
      dropsA = j != null && joinRenames j a;
      dropsB = j != null && joinRenames j b;
      dropped =
        if dropsA && dropsB then
          "neither declaration's own check"
        else if dropsA then
          "the check `${nameOf b}' declares but not the check `${nameOf a}' declares"
        else
          "the check `${nameOf a}' declares but not the check `${nameOf b}' declares";
    in
    if
      j != null
      && !(
        isAttrs j && (j ? check || !(a ? check || b ? check)) && (j ? merge || !(a ? merge || b ? merge))
      )
    then
      "`${nameOf a}' and `${nameOf b}', which their own relation joins to a value that is not a type the step can apply: it lacks the `check' or the `merge' an operand states"
    else if dropsA || dropsB then
      "`${nameOf a}' and `${nameOf b}', which their own relation joins to `${nameOf j}', a type that states ${dropped}"
    else
      null;

  # ★ A PAIR THAT IS ONE REIFIED VALUE KEEPS THE OPERAND — ADR-0034's sealed limb, which compares "the
  # reified value itself" under Nix `==`: `port ∥ port` from one shared `types.port` answers `port`,
  # check intact. The clause is live on the `importedMerge` path only. On `foreignRel` the caller's raw
  # record meets the engine's imported partner and pointer identity does not survive the import, so a
  # shared imported twin takes the renaming join as the carrier, met with both operands.
  joinKeepingOperands =
    a: b: j:
    if j == null then
      null
    else if !(joinRenames j a) && !(joinRenames j b) then
      j
    else if a == b then
      a
    else
      null;

  # A partner type RECOVERED from its own functor. This is the whole reason gen's relation can stay
  # row-free: nixpkgs hands the second operand as a functor — a payload row both sides must agree on
  # — and `f.type` is the partner's own constructor, so reconstructing the partner from its own
  # functor is well-typed whatever shape that payload has, foreign or ours. The protocol's spelling
  # makes `f.type` a function of the payload; nixpkgs' `either`/`oneOf` instead leave it the
  # constructor curried over the member pair, so an ALTERNATIVES payload is applied positionally
  # (`rebuiltFromPayload`). The row is consumed here and a TYPE is what leaves.
  importedPartner =
    let
      # `f.type` APPLIED TO AN ALTERNATIVES PAYLOAD (the caller tests the role, so no other payload pays
      # for this), with the one foreign spelling where that is not the protocol: nixpkgs' `either` states
      # its relation in an overridden `typeMerge` and leaves `functor.type` as the constructor itself,
      # curried over the member pair, so `f.type payload` is a FUNCTION awaiting a second member. An
      # application that answers a function is therefore applied positionally, the way
      # `roleSpelling.alternatives` already reads that payload. Keyed on the role and the application's
      # result, never on a constructor name.
      rebuiltFromPayload =
        f: payload:
        let
          applied = f.type payload;
        in
        if isFunction applied && length payload.elemType == 2 then
          f.type (head payload.elemType) (elemAt payload.elemType 1)
        else
          applied;
      importedPartner =
        f:
        if !(isAttrs f) || !(f ? type) || f.type == null then
          null
        else
          let
            payload = f.payload or null;
          in
          if payload == null then
            (if isFunction f.type then null else f.type)
          else if isFunction f.type then
            (if payloadRole payload == "alternatives" then rebuiltFromPayload f payload else f.type payload)
          else
            null;
    in
    importedPartner;

  # importType — the inbound arm as one translation, for a foreign record entering this library
  # whole: a consumer's `mkOptionType` descriptor, or a leaf vocabulary injected in place of gen's.
  # PARTIAL, and its refusal is NAMED rather than `null`, the same shape the type-merge relation
  # uses: a caller that must report says what it could not import.
  #
  # ★ A `typeMergeRel' IS SYNTHESISED FOR A RECORD THAT STATED ONE, AND ONLY FOR THOSE. `foreignRel'
  # expresses the AUTHOR's own relation in gen's named-refusal shape; nothing is invented, which is
  # the whole difference from the nullary default. A record stating none still gets none — it carries
  # the foreign answer to "do these merge?" and the engine keeps a foreign arm for exactly that
  # partner, and a relation invented for it here would answer the question twice, with two answers
  # that could disagree.
  # ★★ THE SUB-PROTOCOL IS A REQUIRED FORMAL OF A WRAPPING TYPE, AND THE REFUSAL BELONGS HERE BECAUSE
  # THE RECORD IS WRITTEN IN THE FOREIGN PROTOCOL'S WORDS. A leaf's three answers — declares nothing,
  # no module-set concept, nothing to rebuild — are wrong for every type that wraps another, and a
  # wrapping type left on them reports "declares nothing" indistinguishably from a type that genuinely
  # declares nothing, so a consumer reflecting a declared surface off it fails CLOSED and silently.
  # The gen side states the same rule in its own words, at its own constructor; this arm exists
  # because a `mkOptionType` author wrote `substSubModules`, not `rebuild`, and a refusal that named
  # the field they did not write in a vocabulary they did not use would send them looking for the
  # wrong thing.
  #
  # THE DOMAIN IS WHAT THE RECORD SAYS IT CARRIES, read off the descriptor: an element type (either
  # spelling) or a module set that exists. It is deliberately NOT the functor payload — a payload is
  # what a type is willing to MERGE on, and a descriptor may carry an element without offering one.
  subProtocol = [
    "getSubOptions"
    "getSubModules"
    "substSubModules"
  ];
  # ★ ONE DEFINITION, read three times — by the refusal below to decide its domain, by the import to
  # populate `carries`, and by the identity walk to learn what a raw foreign record carries
  # (`importedCarried`). The roles are read in each role's own introspection spelling
  # (`roleSpelling.<role>.nested`'s keys) or, for a module set, the sub-protocol slot that states it.
  # The order is load-bearing: a container's module set IS its element's, so the module-set arm is
  # reached only by a record stating no element, and reading it first would force the element type
  # at construction. A role key holding an OPTION record states no role: `attrTag`'s `nestedTypes`
  # is its tag set (see `joinRenames`), so a tag an author NAMED `elemType`, `left` or `right` is a
  # tag, and read as a role it would stop the identity walk on a slot whose type carries identity.
  #
  # `keys` are the `nestedTypes` keys the reading consumed as a role. Every other key the record
  # states (`freeformType`, `coercedType`/`finalType`, an `attrTag`'s tags, an author's own) names no
  # gen role and crosses VERBATIM (`unroledNested`, re-published by `exportType`).
  # An option record is tested in place at each role key: a local closure for the test would be allocated on every
  # read. `spelled` is bound once, so the answer's `keys` is no list built per read.
  readRoles =
    let
      spelled = [ "elemType" ];
    in
    t:
    let
      nested = if evaluatesOwnRoles t then { } else t.nestedTypes or { };
    in
    if
      nested ? elemType && !(isAttrs nested.elemType && (nested.elemType._type or null) == "option")
    then
      {
        roles.element = nested.elemType;
        keys = spelled;
      }
    else if t ? elemType then
      {
        roles.element = t.elemType;
        keys = [ ];
      }
    else if
      nested ? left
      && nested ? right
      && !(isAttrs nested.left && (nested.left._type or null) == "option")
      && !(isAttrs nested.right && (nested.right._type or null) == "option")
    then
      {
        roles.alternatives = [
          nested.left
          nested.right
        ];
        keys = [
          "left"
          "right"
        ];
      }
    else if (t.getSubModules or null) != null then
      {
        roles.moduleSet = t.getSubModules;
        keys = [ ];
      }
    else
      noRoles;
  # Shared, so the common answer allocates nothing per read.
  noRoles = {
    roles = { };
    keys = [ ];
  };
  statedRoles = t: (readRoles t).roles;
  unroledNested = t: read: builtins.removeAttrs (t.nestedTypes or { }) read.keys;

  carrierRefusal =
    t: roles:
    let
      name = nameOf t;
      missing = filter (f: !(t ? ${f})) subProtocol;
    in
    # A union's members introduce no path level, so a leaf's three answers are ITS answers; the
    # roles that owe the sub-protocol are the two a leaf's answer is false for.
    if !(roles ? element || roles ? moduleSet) || missing == [ ] then
      null
    else
      "gen-merge: the structural type `${name}' carries "
      + (if roles ? element then "an element type" else "a module set")
      + " but does not supply "
      + concatStringsSep ", " (map (f: "`${f}'") missing)
      + "; a structural type may not inherit a leaf's protocol answer";

  # relationOwedRefusal — a record that CARRIES something and states nothing to answer for it.
  #
  # A carrier is rebuilt over another parameter wherever the export half derives its relation, so
  # gen's constructor owes it `recarry` unless a stated relation answers instead. A descriptor written
  # in the foreign protocol states its relation as `functor.binOp`; one stating neither would reach
  # gen's constructor and be refused there in a word its author never wrote. The refusal belongs here,
  # in the author's vocabulary, for the reason `carrierRefusal` does.
  relationOwedRefusal =
    t: roles:
    if roles == { } || statesRelation t || t ? recarry then
      null
    else
      "gen-merge: the structural type `${nameOf t}' carries "
      + (
        if roles ? element then
          "an element type"
        else if roles ? alternatives then
          "alternatives"
        else
          "a module set"
      )
      + " but states no merge relation for it; state one in `functor.binOp' (with `functor.name' and "
      + "`functor.type'), since a type that carries something answers for how two of it merge";

  # unroledCollisionRefusal — a key `nestedTypes` states that names no role, where the role's own
  # spelling would publish the SAME key. An unroled key crosses verbatim and the role's spelling is
  # derived beside it at export, so both cannot be kept: one of the two would be replaced without a
  # word. The one reachable shape is a record stating its element at the top-level `elemType` while
  # its `nestedTypes.elemType` holds something that is not a type (an `attrTag` tag an author named
  # `elemType`). Refused here, by name, rather than resolved by an order nobody chose.
  unroledCollisionRefusal =
    t: roles: unroled:
    let
      role = head (attrNames roles);
      spelled = attrNames (roleSpelling.${role}.nested roles.${role});
      clash = filter (k: builtins.elem k spelled) (attrNames unroled);
    in
    if roles == { } || { } == unroled || clash == [ ] then
      null
    else
      "gen-merge: the option type `${nameOf t}' states its ${role} in its top-level spelling, and its "
      + "`nestedTypes' holds ${concatStringsSep ", " (map (k: "`${k}'") clash)} as something that "
      + "is not that ${role}; a crossing publishes the ${role} under that key, so one of the two would "
      + "be lost. Rename the `nestedTypes' key, or state the ${role} there";

  # The role a foreign payload is stating, or null when it states none. `elemType` is the protocol's
  # key for BOTH a single wrapped type and a union's positional member list, and the two are told
  # apart by the only thing that distinguishes them: a member list is a LIST, a wrapped type is a
  # record.
  #
  # ★ ONE DEFINITION, read twice, and both reads are of what a payload OFFERS: by `importedOffered`
  # (what a type merges on) and by `payloadOffered` (the nesting walk judging an offer no carrying
  # spelling states). Neither reads it for what a type carries (`statedRoles` answers that). A second
  # copy of this decision would let the two disagree about what one payload offers.
  payloadRole =
    payload:
    if payload == null then
      null
    else if payload ? modules then
      "moduleSet"
    else if payload ? elemType then
      (if isList payload.elemType then "alternatives" else "element")
    else
      null;

  # functorRefusal — a merge relation the author STATED and this boundary cannot read.
  #
  # A `functor` is the foreign protocol's way of saying what two types must agree on before they
  # merge: a parameter, and a `binOp` that decides whether two of them reconcile. `functor` is an
  # export field, so it comes off with the rest of the protocol's names — and only the PAYLOAD is
  # translated, only in the spellings above. A parameter this side cannot read is therefore dropped
  # together with the `binOp` that judged it, and the type falls back to the vocabulary's nullary
  # relation: merge any two of this NAME, blind to the parameter. That is STRICTLY MORE PERMISSIVE
  # than what the author wrote, it is reached without a throw, a red cell or a warning, and it is
  # exactly the unenumerated silent exception ADR-0025 §1 forbids — every operation returns a value
  # or a NAMED refusal. So it is named.
  #
  # ★★ THE PREDICATE IS THE INFORMATION-LOSING CASE, NOT THE BARE PAYLOAD, and both conjuncts are
  # load-bearing. The foreign relation and the nullary one COINCIDE when there is nothing to
  # discriminate on: `defaultTypeMerge` over a functor stating neither `payload` nor `wrapped` is
  # name equality, and so is `nullaryRel`. A caller supplying a functor for protocol completeness
  # alone — the shape a metadata decoration wants, and the shape every nullary foreign leaf already
  # arrives in — therefore loses NOTHING and is not refused. Drop the parameter conjunct and every
  # nixpkgs-shaped descriptor in the ecosystem is refused for nothing; drop the `binOp` conjunct and
  # the refusal fires where no relation was ever stated to be lost.
  functorRefusal =
    t:
    let
      name = nameOf t;
      f = t.functor or null;
      payload = if f == null then null else f.payload or null;
      # BOTH slots the foreign protocol states a parameter in. `wrapped` is the older spelling and
      # this side reads neither it nor an unrecognised payload, so a functor using it loses its
      # parameter the same way — the refusal is over what was STATED, not over which slot said it.
      statesParameter = payload != null || (f != null && (f.wrapped or null) != null);
    in
    # ★★ A STATED `binOp' IS NO LONGER LOST, SO THE REFUSAL NO LONGER FIRES FOR IT. The paragraph
    # above is the reason this check existed: the relation came off with the protocol's names and the
    # type fell back to the nullary one. `importType' now RETAINS the pair and installs the author's
    # own relation, so there is nothing to lose and nothing to name. What survives is the case the
    # refusal is still true of — a functor that states the relation SLOT and leaves it empty, where
    # there is a parameter to discriminate on and nothing stated to discriminate with.
    if f == null || !(f ? binOp) || !statesParameter || (f.binOp or null) != null then
      null
    else
      "gen-merge: the option type `${name}' states a parameter in its `functor' but leaves "
      + "`functor.binOp' empty, so nothing it states can discriminate on that parameter and "
      + "`${name}' would merge on its NAME ALONE — accepting two operands the parameter tells apart. "
      + "State the relation in `functor.binOp', or drop the `functor' if merging on the name alone is "
      + "what this type means";

  # protoTypeMerge — the foreign protocol's OWN generic type-merge combinator, transcribed.
  #
  # A caller states its merge relation as a `functor': a parameter, and a `binOp' that decides
  # whether two of them reconcile. The `typeMerge' ACCESSOR is not a second statement of that
  # relation — it is DERIVED from it, and the foreign `mkOptionType' is what derives it. A descriptor
  # written against this boundary directly therefore arrives with the relation and without the
  # accessor, and supplying the derivation here is what makes the two spellings mean the same thing
  # instead of one of them silently meaning less.
  #
  # ★★ IT IS NOT A PER-NAME TABLE, and that is what makes transcribing it closed rather than a
  # standing debt. Read at the primary — nixpkgs `lib/types.nix', `defaultTypeMerge' — it dispatches
  # on functor NAME EQUALITY, then calls the caller's own `binOp' and `type'. It carries no knowledge
  # of any particular type, so this boundary can supply the protocol's default without learning the
  # vocabulary it is defaulting for.
  #
  # ★ ONE DELIBERATE DIVERGENCE, stated rather than transcribed silently: where the two functors
  # disagree on whether there is a payload at all, nixpkgs `assert's the symmetry and this returns
  # `null'. An abort a consumer survives only by having wrapped the force in `tryEval (deepSeq …)' is
  # exactly the shape this boundary exists to convert into a value the algebra can act on.
  protoTypeMerge =
    f: f':
    if f.name != (f'.name or null) then
      null
    else if (f.payload or null) == null then
      (if (f'.payload or null) == null then f.type else null)
    else if (f'.payload or null) == null then
      null
    else
      let
        mergedPayload = f.binOp f.payload f'.payload;
      in
      if mergedPayload == null then null else f.type mergedPayload;

  # THE JOIN IN THE PARTNER'S OWN RELATION, for a gen nesting type facing a same-named foreign partner
  # whose module set is stated BESIDE parameters gen's relation does not carry (nixpkgs
  # `submoduleWith`'s `specialArgs`, `shorthandOnlyDefinesConfig`, `description`, `class`). gen's
  # parameters embed into that richer payload (`moduleSetPayload`, the payload `exportType` already
  # publishes), so the pair has a join there and only there, in the partner's parameter space.
  #
  # The join is the protocol's DEFAULT relation over the partner's PUBLISHED functor (`protoTypeMerge`,
  # nixpkgs' `defaultTypeMerge`), NOT the partner's own `typeMerge`: the default relation over its
  # functor is what nixpkgs' twin of this type applies when the twin decides. So for a partner whose
  # `functor.binOp`/`functor.type` are `submoduleWith`'s, the answer equals nixpkgs' in both orders.
  # A partner stating a `typeMerge` of its own is order-dependent here exactly as it is beside
  # nixpkgs' twin (the twin ignores it too), and a partner whose `functor.binOp` disagrees with its
  # own `typeMerge` gets that functor's relation in the order where this side decides.
  # `self` is `{ name; payload; }`, this type's functor name and payload; `null` where the partner
  # states no applicable relation.
  #
  # A `self` carrying `keys` (a `refusingSubmodule`'s stated base module args) is answered
  # `{ refused = <keys>; }` where the partner's payload `specialArgs` supply any of them, before any
  # join. Otherwise the join is the partner's record, re-wrapped so that every later join it decides,
  # and every rebuild of it, refuses the same keys (below); where a later operand decides, the record is
  # never asked. Presence only; the values are the caller's. Read inline and spelled in names this file
  # already interns, so a caller stating no keys pays no thunk and no evaluation a new symbol (the bar
  # registers' bounds are exact, ADR-0032).
  joinInStatedRelation =
    self: other:
    let
      pf = other.functor or null;
    in
    if
      (self.keys or [ ]) != [ ]
      && filter (k: (pf.payload or null).specialArgs or { } ? ${k}) self.keys != [ ]
    then
      { refused = filter (k: (pf.payload or null).specialArgs or { } ? ${k}) self.keys; }
    else if !(statesRelation other) || !(isFunction (pf.type or null)) then
      null
    else if (self.keys or [ ]) == [ ] then
      protoTypeMerge (pf // { inherit (self) name payload; }) pf
    # The joined record keeps the stated keys through every later join it decides and every rebuild of
    # it: a later declaration whose payload `specialArgs` supply one is answered `null` before the
    # partner's relation runs, as the export's `typeMerge` answers a refused join, so gen's engine names
    # the pair and nixpkgs' the declarations.
    else
      let
        kept =
          keys: j:
          if !(isAttrs j) then
            j
          else
            j
            // {
              typeMerge =
                f:
                if filter (k: (f.payload or null).specialArgs or { } ? ${k}) keys != [ ] then
                  null
                else
                  kept keys (j.typeMerge f);
              substSubModules = m: kept keys (j.substSubModules m);
            };
      in
      kept self.keys (protoTypeMerge (pf // { inherit (self) name payload; }) pf);

  # THE SAME JOIN FOR A CONTAINER, whose parameter is ONE carried role (`element`), against a partner
  # stating its own relation (one that carries no gen role, or a door return stating `retainedRelation`
  # beside it). Taken only where the partner's join keeps each operand's
  # stated name (`joinRenames`), as `importedMerge` takes a foreign join; `null` otherwise, and the
  # caller's own relation then answers as it did before. A partner whose payload names more than the
  # role's own key (`importedOffered` null) is not read whole, so it is not joined here either —
  # UNLESS it is stated under the richer constructor the caller's row `embedding` names (`embeddings`): there gen's
  # parameters are a point of the partner's payload (`embeddedPayload`), so the pair is joined in the
  # partner's relation over that embedding, under the same witness. A role-less type (`role` null,
  # `deferredModule`) is joined only that way, and a gen partner of it too: gen publishes the same
  # embedding, so there is no gen-versus-foreign test.
  joinCarriedInStatedRelation =
    {
      name,
      embedding,
      role,
      carried,
      self,
    }:
    other:
    let
      e = embedding;
      joined =
        if other ? carries && !(other ? retainedRelation) then
          null
        else if role != null && importedOffered role other != null then
          joinInStatedRelation {
            inherit name;
            payload = {
              ${roleSpelling.${role}.payloadKey} = carried;
            };
          } other
        else if e != null && ((other.functor or { }).name or null) == e.name then
          joinInStatedRelation {
            inherit (e) name;
            payload = embeddedPayload e role carried;
          } other
        else
          null;
    in
    # A row's LIST parameter (an `enum`'s members) is this type's own content, so a join that does not
    # keep every element of it drops this type's check, whatever names it keeps.
    if
      joined == null
      || joinRenames joined self
      || joinRenames joined other
      || !(builtins.all (
        k:
        let
          v = e.params.${k};
          jv = ((joined.functor or { }).payload or { }).${k} or null;
        in
        !(isList v) || (isList jv && builtins.all (m: builtins.elem m jv) v)
      ) (attrNames (if e == null then { } else e.params or { })))
    then
      null
    else
      joined;

  # THE JOIN FOR A UNION, against a RAW foreign partner whose relation is NOT in its functor: nixpkgs'
  # `either` overrides `typeMerge` and publishes a `binOp` its own payload (a member LIST) cannot be
  # applied to, so the protocol's default over that functor (`joinInStatedRelation`) is not the
  # relation its constructor states. The partner is REBUILT from its published functor
  # (`importedPartner`), and the rebuilt record's relation is applied to this type's published
  # functor: the application nixpkgs makes in the order where the partner's constructor decides, so
  # both orders compute one function of one pair — ORDER-INDEPENDENT BY CONSTRUCTION ONLY WHERE THAT
  # RELATION ANSWERS a join the witness keeps; elsewhere the pair falls back to the caller's own
  # relation and keeps that relation's order behaviour (an `ints.u8` member). As with
  # `joinInStatedRelation`, the partner's OWN `typeMerge` is never called: a partner whose `typeMerge`
  # disagrees with its functor gets its functor's constructor. Held to the same witness as every
  # foreign join. A FOREIGN ANSWER THAT ABORTS IS NO ANSWER: the rebuilt relation runs foreign code
  # over gen's members (nixpkgs' `defaultTypeMerge` asserts two payloads agree on null-ness), so it is taken through
  # `tryEval`, the idiom `lib/default.nix` uses, and this relation stays a value or a named refusal
  # (ADR-0025 item 1). A door return retaining its author's relation is a raw partner here, as its
  # raw form is.
  joinInRebuiltPartner =
    { role, self }:
    other:
    let
      partner =
        if other ? carries && !(other ? retainedRelation) || importedOffered role other == null then
          null
        else
          importedPartner (other.functor or null);
      asked =
        if !(isAttrs partner) || !(partner ? typeMerge) then null else partner.typeMerge self.functor;
      tried = builtins.tryEval asked;
      joined = if tried.success then tried.value else null;
    in
    if joined == null || joinRenames joined self || joinRenames joined other then null else joined;

  # THE SAME JOIN FOR A LEAF, against a RAW foreign partner that is a leaf too (nullary: no payload). The
  # protocol's default relation over the partner's PUBLISHED functor answers `f.type`, the deciding
  # side's own record; here the partner is the decider's twin, so the answer is the record the partner's
  # functor names, which is what nixpkgs' twin answers in the order where it decides. Taken only where
  # the join keeps each operand's stated name (`joinRenames`), as `joinCarriedInStatedRelation` does;
  # `null` otherwise, and the caller's own relation then answers. A type whose embedding states no
  # parameters (`string`) is joined at the embedding's name. A partner stating a payload (nixpkgs
  # `pathWith`) is not a nullary leaf and is not joined here (a leaf whose embedding states parameters
  # is joined in `joinCarriedInStatedRelation`), and neither is one whose functor names no `type` (the
  # protocol's default would abort reading it): gen's own relation answers.
  joinLeafInStatedRelation =
    {
      name,
      embedding,
      self,
    }:
    other:
    let
      e = embedding;
      stated = if e != null && !(e ? params) then e.name else name;
      pf = other.functor or null;
      joined =
        if !(statesRelation other) || !(pf ? type) || statesPayload other then
          null
        else
          protoTypeMerge (pf // { name = stated; }) pf;
    in
    if !(isAttrs joined) || joinRenames joined self || joinRenames joined other then null else joined;

  # The module-set payload a gen nesting type offers a foreign engine, as ONE binding read by
  # `exportType` and by `joinInStatedRelation`'s callers.
  moduleSetPayload =
    {
      modules,
      specialArgs,
      shorthandOnlyDefinesConfig,
    }:
    {
      inherit modules specialArgs shorthandOnlyDefinesConfig;
      description = null;
      class = null;
    };

  # The caller's stated relation, however they stated it: their derived accessor where they had one,
  # the protocol's own default over their `functor' where they did not.
  callerTypeMerge = t: t.typeMerge or (protoTypeMerge t.functor);

  # ★★ THE PREDICATE IS THE RELATION THE CALLER STATED, NEVER THE ACCESSOR DERIVED FROM IT. Keying on
  # `typeMerge' asks "did some other library's `mkOptionType' build this record", which is a fact
  # about the descriptor's provenance and not about what its author said. Keying on `functor.binOp'
  # asks the question this boundary is actually deciding.
  statesRelation = t: ((t.functor or { }).binOp or null) != null;
  # Whether a container's split keys EXACTLY, so the key walk keys its elements in the exact regime
  # (`modules.nix` `keyWalk`'s `under = null`): an `attrsOf`, `listOf` or `nullOr`, whose key sets
  # already read each element's definitions to WHNF, by name; a record that states it answers itself
  # (a foreign chain's node, `threadedForeignWith` `nodeAt`, answers for the record its step states).
  # The name is trusted, as `threadedForeignWith`'s stated price says: a stock-named container whose
  # merge was overridden to a lazy one is keyed exactly. `modules.nix` `keyWalk` reads this predicate
  # inline, and `ci/tests/nesting-keys.nix` (`nesting-keys-keys-exactly-census`) holds the two equal.
  keysExactly =
    t:
    t.keysExactly or (
      let
        name = t.name or null;
      in
      name == "attrsOf" || name == "listOf" || name == "nullOr"
    );
  # Whether a record's published functor states a PAYLOAD: a nullary leaf states none, and nixpkgs'
  # default relation asserts that two operands agree on it, so a stated payload beside a leaf has no join
  # in that relation (a partner's OWN relation may still join one). Read by `joinLeafInStatedRelation`,
  # which declines it, and by the leaf relation, which refuses it where it decides (lib/types.nix
  # `nullaryRel`).
  statesPayload = t: ((t.functor or { }).payload or null) != null;

  # ── THE MEET'S IDENTITY (owner-ruled 2026-10-14: mint the meet) ────────────
  # A met record is a gen-merge CONSTRUCTION, `gen-merge.meet`, over its join and the operands it owes,
  # so its identity is structural through the one mint (ADR-0034), as a composite's is (`lib/types.nix`
  # `identified`): one tag per member, a member sealed where its own identity is, `__sealed` beside the
  # mark. The inert remainder of what the record does enters the arguments: which operands are owed
  # relativised (`__stockCheck`, read by `meetOf`), and `extra` (`holds`, a foreign `verify`). Each of
  # the three producers (`meetOf`'s record, its foreign-`verify` record, `metWith`'s held record) lays
  # the fields into the record it already builds, each a selection, rather than copying that record once
  # more (ADR-0032: one `//` per met record is its measured marginal). The record is completed there,
  # and it declares its completion and no check witness: its `_checkWitness` is the
  # join's, which is how every later step reads it as owed (`metWith`), so the pair states the meet's
  # debt and not what its mark was minted over. The producers mint only over a join gen-merge constructed,
  # one stating the mint's mark (`? __mint`, as `carriedMint` asks): over a foreign join the met record
  # is COMPARED. Each field is guarded inline by `types ? mkIdentity` and that mark, as
  # `identified` is: a binding for the guard would cost every load a thunk. The witness IS bound once, a
  # trade: +1 load thunk for -1 thunk on every met record.
  metWitness = {
    completion = "__typeSelf";
  };
  metIdentity =
    j: os: extra: self:
    types.mkIdentity "gen-merge.meet" ([ j ] ++ os) (
      tags:
      {
        join = head tags;
        owed = builtins.tail tags;
        relativised = map (o: o ? __stockCheck) os;
      }
      // extra
    ) [ ] (self.name or "meet");

  # ── THE MEET (owner-ruled 2026-10-06) ──────────────────────────────────────────
  # A redeclared option accepts a definition only where EVERY declared check accepts it. `meetOf j os`
  # is the join `j` (the carrier: its fold, name, functor) restricted by each check in `os`, published as
  # a witnessed rewrite (`check` is not `_checkWitness`), so every later step sees it as owed.
  # C2: `meetOf`'s exported `typeMerge` over join `j`: a later step meets the record THIS meet returned (`self`,
  # its `verified` record where it binds one), so a `verify` it owes on the merged value is owed again at every pairwise
  # step a foreign engine folds. Bound here, not in `meetOf`'s `let`, which every meet pays (ADR-0032)
  metTypeMerge =
    j: self: f:
    let
      # a foreign relation's assert is no answer (`joinInRebuiltPartner`'s `tryEval`). A join that is itself
      # a met or held record is asked of its root join, past every met or held record a fold built over it: the
      # answer is met with this record, whose check conjoins each of theirs and whose functor is theirs
      asked = builtins.tryEval (
        if j ? __meetJoin then
          (
            let
              root = t: if t ? __meetJoin then root t.__meetJoin else callerTypeMerge t f;
            in
            root j.__meetJoin
          )
        else
          callerTypeMerge j f
      );
      r = if asked.success then asked.value else null;
    in
    # the step's own operands owed beside this record: the partner nixpkgs hands it is a declaration of the option
    if r == null then
      null
    else
      metWith.core false r (
        [ self ]
        ++ (
          # the partner's DECLARATION, as the export's derived arm reads it: the slot a door copy states
          # (`__declared`), else the partner its functor recovers (`importedPartner`); none for a bare functor
          if isAttrs f && f ? __declared then
            [ f.__declared ]
          else
            let
              p = importedPartner f;
            in
            if isAttrs p then [ p ] else [ ]
        )
      );
  meetOf =
    j: os:
    let
      fold = j.mergeDefs or (importedRawFold j);
      # each check in its cheapest callable form: a witness record's function, not its functor
      direct = c: if isAttrs c && c ? _fn then c._fn else c;
      # an operand's declared domain, as the engine reads one declared alone: its `check` and, for a gen
      # record, its `verify`. Where its `check` is the witness its verify published, `verify` is read
      # alone, as `ov` reads it: that saves one check call per value, and no measured verdict moves
      # (a `verify` no completion states, `replacesVerify`, a foreign operand's or a gen copy's, is owed on
      # the merged value, `vf`, instead: that operand's domain is its check alone)
      dom =
        o:
        let
          c = direct (o.check.__verifyProjection or (o.check or o.admits));
        in
        if !(o ? verify) || !(o ? typeMergeRel) || o ? carries || replacesVerify o then
          c
        else if o ? _checkWitness && o.check == o._checkWitness then
          (v: o.verify v == null)
        else
          (v: c v && o.verify v == null);
      jc = direct j.check;
      # a widened operand's stock check (`metWith`): it is owed only where its own parameters admit. A reader decides the
      # form by its presence and forces it only once the operand's own check rejects, so an admitted value builds no stock
      stockOf = o: if o ? __stockCheck then direct o.__stockCheck else null;
      ocs = map (
        o:
        let
          c = dom o;
        in
        if !(o ? __stockCheck) then c else (v: c v || !(direct o.__stockCheck v))
      ) os;
      oc = head ocs;
      c0 = dom o1;
      s0 = stockOf o1;
      c1 = dom (elemAt os 1);
      s1 = stockOf (elemAt os 1);
      # a gen operand whose published check is its own domain: its `verify`, read inline
      o1 = head os;
      ov =
        if
          o1 ? verify
          && !(o1 ? __stockCheck)
          && o1 ? _checkWitness
          && o1.check == o1._checkWitness
          && !(replacesVerify o1)
        then
          o1.verify
        else
          null;
      # every arm conjoins `jc`, the join's own check: a later join is asked of the root past every met or held record
      # (this record's `typeMerge`) and met with this record, so each skipped record's check is still owed through this one
      conj =
        if length os == 1 && ov != null then
          (v: jc v && ov v == null)
        else if length os == 1 then
          (v: jc v && oc v)
        else if length os == 2 && !(o1 ? __stockCheck) && !(elemAt os 1 ? __stockCheck) then
          (v: jc v && c0 v && c1 v)
        else if length os == 2 then
          (v: jc v && (c0 v || s0 != null && !(s0 v)) && (c1 v || s1 != null && !(s1 v)))
        else
          (v: jc v && builtins.all (c: c v) ocs);
      # Project inside each check so an unread definition can refer to this option.
      owedHold =
        if length os == 1 && ov != null then
          builtins.all (d: ov d.value == null)
        else if length os == 1 then
          builtins.all (d: oc d.value)
        else
          builtins.all (
            d:
            let
              v = d.value;
            in
            builtins.all (c: c v) ocs
          );
      # A join folding under nixpkgs' v2 protocol keeps it: its own merge (which checks the join where the
      # join states its check coherent with that merge (`isV2MergeCoherent`); an ad-hoc check is judged here) is
      # asked once and the owed checks are judged over the same definitions, by primops around the checks.
      # A v1 join keeps its own `merge`, which a foreign engine applies after the conjoined `check`.
      v2 = isV2 j && (j.getSubModules or null) == null;
      met =
        j
        // {
          check =
            if v2 then
              {
                __functor = _: conj;
                isV2MergeCoherent = true;
              }
            else
              conj;
          _checkWitness = j._checkWitness or j.check;
          __meetJoin = j;
          __shapeTree = metWith.anything.shapeOf importedTypeWalkFuel j;
          merge =
            if v2 then
              {
                __functor =
                  self: loc: defs:
                  (self.v2 { inherit loc defs; }).value;
                v2 =
                  { loc, defs }:
                  let
                    r = j.merge.v2 { inherit loc defs; };
                  in
                  if
                    r.headError != null
                    ||
                      (
                        if length defs == 1 then
                          if length os == 1 && ov != null then
                            ov (head defs).value == null
                          else if length os == 1 then
                            oc (head defs).value
                          else
                            builtins.all (c: c (head defs).value) ocs
                        else
                          owedHold defs
                      )
                      && (j.check.isV2MergeCoherent or false || builtins.all (d: jc d.value) defs)
                  then
                    r
                  else
                    r
                    // {
                      headError.message = "a definition is rejected by the check of another declaration of this option";
                    };
              }
            else
              j.merge;
          # asked by a foreign engine, which hands over a FUNCTOR only: the join is met with this record again,
          # through `metWith` like every other step, so a join widening this record's own parameters (enum)
          # owes it relativised. Where every step's relation answers at the top constructor, the fold is then
          # the same in every order; `lib/types.nix`'s `importLeaf` still meets through `meetOf` directly, which
          # can only over-refuse.
          typeMerge = metTypeMerge j met;
          ${if types ? mkIdentity && j ? __mint then "__mint" else null} = ids.__mint;
          ${if types ? mkIdentity && j ? __mint then "__payload" else null} = ids.__payload;
          ${if types ? mkIdentity && j ? __mint then "__sealed" else null} = ids.__sealed;
          ${if types ? mkIdentity && j ? __mint then "__okAt" else null} = ids.__okAt;
          ${if types ? mkIdentity && j ? __mint then "__typeSelf" else null} = _: met;
          ${if types ? mkIdentity && j ? __mint then "__witness" else null} = metWitness;
          ${if types ? mkIdentity && j ? __mint then "__stampReads" else null} = stampReads;
        }
        // (if fold == null then { } else { mergeDefs = fold; });
      ids = metIdentity j (metWith.anything.freeformLeaf os) { } met;
    in
    # a `verify` no completion's check states: a foreign operand's, or a gen `//` copy's that replaced its completion's
    # (`replacesVerify`). A definition alone is not the value it refines. The test is spelled inline
    # here and in `vf`, which only the verified record binds: a binding in this `let` is paid by every meet (ADR-0032).
    # An operand stating no `verify` owes none, so where none states one (`catAttrs`, a primop) the operands are not
    # walked: a fold's debt of forms stating none (a door over a nixpkgs type) costs no lambda per form at every step
    if
      builtins.catAttrs "verify" os == [ ]
      || !(builtins.any (o: o ? verify && (!(o ? typeMergeRel) || o ? carries || replacesVerify o)) os)
    then
      met
    else
      let
        # each owed `verify`, read once on the met record's merged value: the first rejection, relative to the operand's
        # own parameters where a join widened them (`stockOf`), as its check is owed
        vf =
          v:
          builtins.foldl' (
            e: o:
            if e != null || !(o ? verify && (!(o ? typeMergeRel) || o ? carries || replacesVerify o)) then
              e
            else
              (
                let
                  s = stockOf o;
                in
                if s != null && !(s v) then null else o.verify v
              )
          ) null os;
        verified = met // {
          verify = vf;
          typeMerge = metTypeMerge j verified;
          # stated where a fold asks membership: a v2 merge's rejection in `headError`, so a union choosing its member by
          # it moves on to the next one; a non-v2 join is lifted, its own check per definition, as `rebuildClosed.verify`
          # lifts one
          check =
            if met.merge ? v2 then
              met.check
            else
              {
                __functor = _: met.check;
                isV2MergeCoherent = true;
              };
          merge =
            if met.merge ? v2 then
              rebuildClosed.verifiedMerge vf met.merge
            else
              rebuildClosed.verifiedMerge vf (rebuildClosed.verifiedMerge.lifted met.check met.merge);
          ${if types ? mkIdentity && j ? __mint then "__mint" else null} = vids.__mint;
          ${if types ? mkIdentity && j ? __mint then "__payload" else null} = vids.__payload;
          ${if types ? mkIdentity && j ? __mint then "__sealed" else null} = vids.__sealed;
          ${if types ? mkIdentity && j ? __mint then "__okAt" else null} = vids.__okAt;
          ${if types ? mkIdentity && j ? __mint then "__typeSelf" else null} = _: verified;
          ${if types ? mkIdentity && j ? __mint then "__witness" else null} = metWitness;
          ${if types ? mkIdentity && j ? __mint then "__stampReads" else null} = stampReads;
        };
        vids = metIdentity j (metWith.anything.freeformLeaf os) { verify = true; } verified;
      in
      verified;
  # the meet: called as `metWith.core meets m os`; its members are the meet with a fold step's `rewrites` and the helpers it and
  # the declaration fold read, thunked only by an evaluation that meets
  metWith =
    let
      # The answer of every type merge: `m` met with each operand whose check it does not carry.
      #  - A gen operand's construction certificate (`typeMergeRel.exact`) says its relation is gen's, not that
      #    `m` carries its check. It is read against `m`: the operand is carried where `m` is its own construction
      #    (one check witness, compared by `==` as the check-witness protocol compares it), where `m` is a container
      #    join (`carries`: its rebuild re-carries each role's check one role down; asked first, as `mergeTypesBy`
      #    asks it, so two calls of one container construction are carried whatever their witnesses), or where `m`
      #    is a fresh join (`statesPayload m` and no operand's check witness is `m`'s): it states a payload, a join
      #    a parametric relation built over its operands' parameters, and is no operand's own construction. A leaf
      #    answer carries one construction's check, its own, and a payload it states is that construction's
      #    parameters (gen's `number` and `pathLike` state one on their own answer), so an author record reusing
      #    gen's relation over its own check, a gen record holding another construction's relation, and a second
      #    construction of the same name each owe theirs. Otherwise only a foreign operand, a witnessed rewrite (a
      #    wrapper's check, or a met record), or a foreign answer can owe one (`mayOwe`, asked before any
      #    comparison: a certified step compares nothing). An operand that IS `m` owes nothing.
      #    The certificate is still read as presence: it does not ask WHICH construction a relation was written
      #    for, so a container relation transplanted onto another container answers a fresh join over the
      #    relation's parameters, not its holder's, and two records borrowing one leaf's relation without it meet
      #    as a fresh join. That residue is an open defect.
      #  - A module set's join is the union of its declarations, itself the meet of what they declare, and its
      #    own check is the module shape: its records are never compared (a comparison would evaluate their
      #    modules). Every check it does not carry rides on it instead, as the declaration list's fixup carries
      #    a root (`carriedAtDepth`): a witnessed rewrite's, a foreign wrapper's, a mounted record's. The step
      #    carries it HERE, at every step, because the fixup reaches only a root and its containers' elements:
      #    a union's member (`either` states no module set) is a step no fixup runs on, and the freeform plane's
      #    steps are carried before its merge's fixup runs (`lib/modules.nix` `mergeTypeDefs`). Carried here, the meet holds at every step by itself, which is the induction the
      #    redeclaration law states (`lib/modules.nix` `mergeTypesBy`). Over a FOREIGN join, which states no
      #    relation, the owed conjunction REPLACES the join's own check rather than conjoining it, as at a
      #    root (`carryBy`): a foreign join stricter than its operands' conjunction is not kept stricter
      #    there, and nixpkgs' own union serves the same value.
      #  - A FRESH join (neither operand) of the SAME constructors that changes an operand's own PARAMETERS
      #    is those constructors' law over them, as nixpkgs' `enum` unions its values: that operand is owed
      #    RELATIVISED to its own parameters, `v: o.check v || !(stock o).check v`, where `stock o` is its
      #    constructor rebuilt from its functor (`__stockCheck`, read inline by `meetOf`). A wrapper's check
      #    is not in `stock o`, so it stays owed, while the union holds. The parameters are a TREE:
      #    each node's functor payload less the roles it carries, and its elements' trees, so
      #    `nullOr (enum [a])`, `unique`, `either` and `oneOf` over an enum widen as the bare enum does. The
      #    trees must name the same constructors at every node, and a node where they differ must state the
      #    operand's parameters: a nullary node states none, and a join that changes one changes the
      #    operand's check, which is then owed whole. A wrapper BELOW the top is not in `stock o`'s top
      #    node but is met at its own depth, where the join's roles are met (`rolesMet`, lib/modules.nix).
      #    This is sound only because the join's elements are themselves met, so a tree's elements are
      #    exactly the roles `rolesMet` meets, as `carriedAt` reads them (an element type, or a PAIR of
      #    alternatives): a member the meet does not meet is never released by the tree.
      #  - One value declared twice owes its check once.
      # Every binding is local, so the library's load pays for this one lambda alone.
      # `meets`: the relation that answered `m` said `meets` (its answer is the step's carrier, not the meet), so
      # every operand is owed and the exactness test is not asked: a relation's own word outranks a field's presence
      # the hold's trigger (`metWith`, below): an operand stating a relation gen did not construct (a
      # `typeMergeRel` with no `exact` witness), not relativised to its own parameters (`__stockCheck`), carrying no
      # element or alternatives role. Bound once here: a lambda written where it is passed is a thunk per meet.
      uncertifiedLeaf =
        o:
        o ? typeMergeRel
        && !(o ? typeMergeRel.exact)
        && !(o ? __stockCheck)
        && !(o ? carries.element || o ? carries.alternatives || (o.functor.payload or null) ? elemType);
    in
    {
      # the meet with no fold-step thread, applied once: `metWith.core` is main's three applications
      core = metWith.metWith null;
      # the roles the meet meets, read as `carriedAt` reads a payload: an element type, or a pair of
      # alternatives; any other `elemType` states no element of the tree
      # the parameter TREE: each constructor's name and payload less its roles, and its elements' trees
      # (an element's parameters are its container's: `nullOr (enum [a])` is parameterised by `[a]`).
      # Past the walk's fuel a tree states nothing more, so a change that deep is owed whole.
      # a record declaring the record it `wraps` is parameterised by that record (`wrappedBase`)
      # the same constructor at every node, and every node where the trees differ is one where the
      # operand states parameters: a nullary node has none for a law to widen, so a join that changes
      # it changes the operand's check (owed whole)
      # an operand owed relativised to its own parameters beside the join `m` (`metWith`, `metWith.anything.seen`)
      # the form a declaration `o` is owed in by a met accumulator's debt (lib/modules.nix `mergeDeclaredTypes`), fixed at
      # the step where it meets the join `m`: relativised to its own parameters wherever `m` is its constructor's tree at the
      # same or wider parameters, so a later step's wider join finds it owed relative to them (ADR-0039 THE MEET); on `m`'s
      # own domain the two forms agree. A tree whose shape states no parameter at any node is owed whole, as main's own step
      # (`widens`) owes it. That is not "no join widens it": `shapeOf` erases a payload that is not an attrset (an enum whose
      # payload is its value list), so such a functor's own parameters are unread here as at main's step, main's open defect
      # `rewrites` (lib/modules.nix `mergeDeclaredTypes`): a step owing a met accumulator's debt owes `rewrites.xs` = `rewrites.ds` (the
      # debt, each record already relativised at its own step, owed as it is) ++ `rewrites.own` (the step's own earlier operand)
      metWith =
        rewrites: meets: m: os:
        if
          meets == false
          && m ? typeMergeRel
          && builtins.all (
            o:
            (
              !(o ? check || o ? admits)
              ||
                o ? typeMergeRel.exact
                && (
                  m ? carries
                  || ((o._checkWitness or null) == (m._checkWitness or null))
                  || statesPayload m && builtins.all (p: (p._checkWitness or null) != (m._checkWitness or null)) os
                )
            )
            && !(rewritesCheck o)
            && !(replacesVerify o)
            && !(o ? holds)
          ) (if rewrites != null && rewrites ? bNames then rewrites.bNames.mkBefore ++ rewrites.own else os)
          && (
            rewrites == null
            || !(rewrites ? bNames)
            || rewrites.bNames.plain.n == 0 && rewrites.bNames.exact.n == 0 && rewrites.bNames.minPrio.n == 0
          )
          && (rewrites == null || !(rewrites ? answers))
        then
          m
        else
          let
            # a step over a held accumulator (lib/modules.nix `mergeDeclaredTypes`) holds what main's step held over the
            # same pair: its earlier operand and the accumulator, by `own`'s read of each (the accumulator's `mergeDefs`, which
            # demands its own kept folds); the debt is owed by its checks alone
            answers = if rewrites == null then null else rewrites.answers or null;
            mayOwe =
              o:
              # a held operand owes nothing at a thread-free meet over a held carrier that states it holds it (`holds`: its
              # check in the carrier's, its fold demanded at the carrier's node), as an operand that IS the carrier owes nothing.
              # The statement names the record it was made for (`holds.record`) and is read only where the carrier's `check`
              # and `mergeDefs` are that record's, compared slot by slot as the check-witness protocol compares: a `//` that
              # replaced either is not the record the statement was made for, and states nothing. `merge` is compared too:
              # `importedFold` folds a met record whose `merge` states `v2` by that `merge`, not by `mergeDefs`
              !(
                o ? holds
                && rewrites == null
                && m ? __meetJoin
                && m ? holds.record
                &&
                  builtins.intersectAttrs {
                    check = null;
                    mergeDefs = null;
                    merge = null;
                  } m == builtins.intersectAttrs {
                    check = null;
                    mergeDefs = null;
                    merge = null;
                  } m.holds.record
                && builtins.any (c: closuresFirst [ c ] c == closuresFirst [ o ] o) m.holds.record.holds.members
              )
              && (
                !(
                  !(o ? check || o ? admits)
                  ||
                    o ? typeMergeRel.exact
                    && (
                      m ? carries
                      || ((o._checkWitness or null) == (m._checkWitness or null))
                      || statesPayload m && builtins.all (p: (p._checkWitness or null) != (m._checkWitness or null)) os
                    )
                )
                || !(m ? typeMergeRel)
                || (o ? _checkWitness && o ? check && o.check != o._checkWitness)
                || replacesVerify o
                || o ? holds
              );
            # the join's tree is walked only by a meet that asks whether an operand widens
            widens =
              let
                sm = metWith.anything.shapeOf importedTypeWalkFuel m;
              in
              o:
              let
                so = metWith.anything.shapeOf importedTypeWalkFuel o;
              in
              so != sm && metWith.anything.widensAt so sm;
            # a step owing a debt: what it owes is decided once (`owed`); the empty test reads that, as main's reads `maybe`
            maybe =
              if rewrites != null && rewrites ? bNames then
                owed
              else if meets == false then
                filter mayOwe os
              else
                os;
            # one value is the WHOLE record here, phrase included (`sameValue` leaves it out for the merge steps),
            # compared inline so the meet binds nothing for it
            completeExport = closuresFirst [ m ] m;
            # a thread stating its operands' keys (`exports`, the fold's memo, `lib/modules.nix` `defineEmbedded`): parallel to `os`
            # for a role's debt, to `rewrites.ds` for a step's
            notM =
              if rewrites != null && rewrites ? exports && !(rewrites ? own) then
                builtins.concatLists (
                  builtins.genList (
                    i:
                    let
                      o = elemAt os i;
                    in
                    if (meets != false || mayOwe o) && completeExport != elemAt rewrites.exports i then [ o ] else [ ]
                  ) (length os)
                )
              else
                filter (o: completeExport != closuresFirst [ o ] o) maybe;
            fresh =
              # (a step owing a debt reads it off the thread here and below, binding nothing on a meet that owes none)
              if rewrites != null && rewrites ? bNames then
                !(builtins.elem completeExport rewrites.bNames.completedLeaves)
                && !(builtins.elem completeExport rewrites.keys)
                # each listed form's one-value key, stored at its one append (`metWith.anything.elemsOf`)
                && !(builtins.elem completeExport (rewrites.bNames.keys or [ ]))

              else if rewrites != null && rewrites ? exports then
                builtins.all (k: completeExport != k) rewrites.exports
                && builtins.all (o: completeExport != closuresFirst [ o ] o) (rewrites.own or [ ])
              else
                builtins.all (o: completeExport != closuresFirst [ o ] o) os;
            rel = map (o: if fresh && widens o then metWith.anything.witnessedCheck m o else o);
            # a step owing a met accumulator's debt (`rewrites.ds`, each declaration in its own-step form) relativises only its own
            # earlier operand (`rewrites.own`); the debt is owed as it is
            owed =
              # one role down a step owing no debt (lib/modules.nix `rolesMet`, `os` its two operands): each operand's tree comparison
              # with the join's is the node handed down (`rewrites.tag`; `null` walks), so neither tree is walked again
              if rewrites ? tag then
                let
                  x = elemAt os 0;
                  y = elemAt os 1;
                in
                (
                  if (meets != false || mayOwe x) && completeExport != closuresFirst [ x ] x then
                    [
                      (
                        if
                          fresh && (if rewrites.tag.a == null then widens x else !rewrites.tag.a.same && rewrites.tag.a.holds)
                        then
                          metWith.anything.witnessedCheck m x
                        else
                          x
                      )
                    ]
                  else
                    [ ]
                )
                ++ (
                  if (meets != false || mayOwe y) && completeExport != closuresFirst [ y ] y then
                    [
                      (
                        if
                          fresh && (if rewrites.tag.b == null then widens y else !rewrites.tag.b.same && rewrites.tag.b.holds)
                        then
                          metWith.anything.witnessedCheck m y
                        else
                          y
                      )
                    ]
                  else
                    [ ]
                )
              else if rewrites == null || !(rewrites ? own) then
                rel notM
              else if rewrites ? bNames then
                metWith.anything.refuseUnreconciledMint meets m mayOwe (
                  rewrites != null && !(m ? typeMergeRel)
                ) os completeExport rewrites.bNames
                # the step's own operands relativised off their handed-down comparisons (`rewrites.oc`, one role down), else walked
                ++ builtins.concatLists (
                  builtins.genList (
                    i:
                    let
                      o = elemAt rewrites.own i;
                      c = if rewrites ? oc then elemAt rewrites.oc i else null;
                    in
                    if (meets != false || mayOwe o) && completeExport != elemAt rewrites.keys i then
                      [
                        (
                          if fresh && (if c == null then widens o else !c.same && c.holds) then
                            metWith.anything.witnessedCheck m o
                          else
                            o
                        )
                      ]
                    else
                      [ ]
                  ) (length rewrites.own)
                )
              else
                builtins.concatLists (
                  builtins.genList (
                    i:
                    let
                      o = elemAt rewrites.ds i;
                    in
                    if (meets != false || mayOwe o) && completeExport != elemAt rewrites.exports i then [ o ] else [ ]
                  ) (length rewrites.ds)
                )
                ++ rel (
                  filter (o: completeExport != closuresFirst [ o ] o) (
                    if meets == false then filter mayOwe rewrites.own else rewrites.own
                  )
                );
            once =
              if
                length owed == 2
                && !(head owed ? spelledRead)
                && !(elemAt owed 1 ? spelledRead)
                && closuresFirst [ (head owed) ] (head owed) == closuresFirst [ (elemAt owed 1) ] (elemAt owed 1)
              then
                [ (head owed) ]
              else
                owed;
          in
          if maybe == [ ] && answers == null then
            m
          else if (importedSubstructure m).modules != null then
            carriedAtDepth true os m
          else if owed == [ ] && answers == null then
            m
          # a held operand (a record met holding, `holds`) is held again wherever it is met. So is an operand stating a
          # relation gen did not construct (a `typeMergeRel` with no `exact` witness) and not relativised to its own
          # parameters (`__stockCheck`), where it carries no element or alternatives role: its name-keeping answer
          # certifies no fold, and an element or alternatives role is met (or held) at that role's own depth
          # (`rolesMet`). Those two roles are all the test reads, so an operand whose members sit in another slot (a
          # module set, an `attrTag`'s tags, a `coercedTo`'s final type) passes it; a module-set join is met above,
          # before this branch
          else if
            meets == "holds"
            || answers != null
            || builtins.catAttrs "holds" once != [ ]
            ||
              !(m ? typeMergeRel)
              && builtins.any (
                o:
                o ? typeMergeRel && !(o ? retainedRelation) && (o ? carries.element || o ? carries.alternatives)
                || o.notBool or false
              ) once
            || builtins.any uncertifiedLeaf once
          then
            # The join was taken PAST the witness (it renames an operand: the carrier is not that operand's own
            # constructor), so the carrier's fold is not that operand's. A declaration's admission is its `check` AND
            # its `merge` (nixpkgs' containers judge their readers in `merge`; a fold may refuse what its check
            # accepts), so each held operand's unchecked fold runs beside the carrier's over the same definitions, and
            # its value is demanded position by position as the served value is: an attribute or list element of the
            # served value forces the same position of each operand's value, and a leaf forces it whole. The met value
            # is served where every declaration's admission (its check and its own fold) accepts it, as lazily as the
            # carrier's, and never refused for a refusal of a declaration's spelling, which a
            # served pair would move from served to refused (ADR-0039, parity rule (2)).
            let
              met = meetOf m once;
              kept =
                if answers != null then
                  # main's own selection over what its step met: owed (`mayOwe`, the meet not holding), never the join
                  (if meets == false then filter mayOwe answers else answers)
                else if meets == "holds" || builtins.catAttrs "holds" once != [ ] then
                  # a step taken past the witness holds such an operand whole, by its unchecked fold
                  metWith.anything.freeformLeaf once
                else if !(m ? typeMergeRel) then
                  let
                    # beside a carrier gen did not construct, an operand owed relativised to its own parameters (the union
                    # law) is held as its own constructor over the role the join carries, which is what that law owes; where the
                    # join states no element or alternatives role it owes its relativised check alone, unless the join's payload
                    # IS its element (a type), which no role meet reads: then it is held whole
                    rebuilt = builtins.concatMap (
                      o:
                      if !(o ? __stockCheck) then
                        [ o ]
                      else
                        let
                          e = carriedAt "element" m;
                          a = carriedAt "alternatives" m;
                          x =
                            if e != null then
                              rebuiltOverAt "element" e o
                            else if a != null then
                              rebuiltOverAt "alternatives" a o
                            else
                              null;
                        in
                        if x != null then
                          [ x ]
                        else if (m.functor.payload or null) ? _type then
                          [ o ]
                        else
                          [ ]
                    );
                  in
                  rebuilt (
                    # an operand is not held where its own fold cannot be read as its admission: it states a module set at
                    # any depth (a module set's join is the union of its declarations, and a held fold would evaluate its
                    # own alone; its checks are carried at depth, `carriedAtDepth`), or an ad-hoc v2 override (its fold
                    # refuses its spelling, `adHocChecked`; its check is owed). Past the walk's fuel the operand is held,
                    # so a wrong answer refuses
                    let
                      go =
                        fuel: t:
                        isAttrs t
                        && (
                          (importedSubstructure t).modules != null
                          || isNesting t
                          || adHocChecked t
                          || fuel > 0 && builtins.any (go (fuel - 1)) (declaredWrapped t)
                        );
                    in
                    filter (
                      o:
                      uncertifiedLeaf o
                      ||
                        o ? typeMergeRel
                        && !(o ? retainedRelation)
                        && (o ? carries.element || o ? carries.alternatives)
                        && !(go importedTypeWalkFuel o)
                    ) (metWith.anything.freeformLeaf once)
                  )
                else
                  filter uncertifiedLeaf once;
              walk =
                v: vs:
                builtins.foldl' (acc: ov: builtins.seq ov acc) (
                  if isAttrs v && !(v ? __functor) then
                    builtins.mapAttrs (
                      k: x: walk x (builtins.concatMap (ov: if isAttrs ov && ov ? ${k} then [ ov.${k} ] else [ ]) vs)
                    ) v
                  else if isList v then
                    builtins.genList (
                      i:
                      walk (elemAt v i) (
                        builtins.concatMap (ov: if isList ov && i < length ov then [ (elemAt ov i) ] else [ ]) vs
                      )
                    ) (length v)
                  else
                    v
                ) vs;
              # each held operand's value, by the fold it merges by WITHOUT a definition check (its check is owed already):
              # `lib/modules.nix` `rawFold`, stated over this unit's own bindings so the meet takes no formal for it
              # (`leafFold` is `mergeLeaf` on the same definitions). Written where it is applied, so a hold binds no slot for it
              demand =
                loc: defs: v:
                walk v (
                  map (
                    o:
                    let
                      f =
                        if o ? mergeDefs then
                          o.mergeDefs.unchecked or o.mergeDefs
                        else
                          let
                            imported = importedRawFold o;
                          in
                          if imported == null then leafFold else imported;
                    in
                    if f ? v2 then
                      (
                        let
                          r = f.v2 { inherit loc defs; };
                        in
                        if r.headError or null != null then throw r.headError.message else r.value
                      )
                    else
                      f loc defs
                  ) kept
                );
              # what this hold states it holds (read by `mayOwe`), and the record it states it for: each held operand `once`
              # states as itself (`members`), so its check is conjoined in `met`'s and, on this arm, `kept` (`freeformLeaf once`)
              # demands its fold. A step owing a debt holds its answered pair, whose accumulator's check is not owed
              # (lib/modules.nix `mergeDeclaredTypes`), so it states none; a spelled read stands for declarations `kept`
              # expands, so it is not stated as itself. `holds` is this record on a held type record; on a relation's answer,
              # a tree comparison and in the meet's identity arguments it is a boolean
              holds = {
                record = h;
                members = if answers != null then [ ] else filter (o: o ? holds && !(o ? spelledRead)) once;
              };
              # the held record, named so its exported `typeMerge` meets a later join with IT (and so holds again), not
              # with the unheld `met` that `meetOf`'s own `typeMerge` names
              h =
                met
                // {
                  inherit holds;
                  ${if types ? mkIdentity && m ? __mint then "__mint" else null} = hids.__mint;
                  ${if types ? mkIdentity && m ? __mint then "__payload" else null} = hids.__payload;
                  ${if types ? mkIdentity && m ? __mint then "__sealed" else null} = hids.__sealed;
                  ${if types ? mkIdentity && m ? __mint then "__okAt" else null} = hids.__okAt;
                  ${if types ? mkIdentity && m ? __mint then "__typeSelf" else null} = _: h;
                  ${if types ? mkIdentity && m ? __mint then "__witness" else null} = metWitness;
                  ${if types ? mkIdentity && m ? __mint then "__stampReads" else null} = stampReads;
                  typeMerge =
                    f:
                    let
                      # asked of the root join past every met or held record, as `meetOf`'s own `typeMerge` asks it
                      asked = builtins.tryEval (
                        if m ? __meetJoin then
                          (
                            let
                              root = t: if t ? __meetJoin then root t.__meetJoin else callerTypeMerge t f;
                            in
                            root m.__meetJoin
                          )
                        else
                          callerTypeMerge m f
                      );
                      r = if asked.success then asked.value else null;
                    in
                    # a step over a held record, as `lib/modules.nix` `mergeDeclaredTypes` holds one: the partner's declaration
                    # is owed beside this record, relativised by its check where the join widens its own parameters (ADR-0039
                    # THE MEET, as `metWith` relativises an operand), and the held record alone is held. Holding a partner
                    # recovered from its functor beside an ad-hoc held record refuses values nixpkgs serves (ADR-0039 rule
                    # (2)). Carry the checks through the selected alternative instead of holding the recovered fold.
                    if r == null then
                      null
                    else
                      let
                        declared = (
                          # the partner's DECLARATION, as the export's derived arm reads it: the slot a door copy states
                          # (`__declared`), else the partner its functor recovers (`importedPartner`); none for a bare functor
                          if isAttrs f && f ? __declared then
                            [ f.__declared ]
                          else
                            let
                              # only a payload carrying the partner's member records rebuilds the declaration itself
                              p = if payloadRole (f.payload or null) == null then null else importedPartner f;
                            in
                            if isAttrs p then [ p ] else [ ]
                        );
                        carry =
                          fuel: tag: j: p:
                          let
                            one =
                              i: x: y:
                              let
                                # Pass the comparison down once so nested roles do not rewalk the same subtree.
                                child =
                                  if tag == null then
                                    metWith.anything.node (metWith.anything.shapeOf importedTypeWalkFuel y) (
                                      metWith.anything.shapeOf importedTypeWalkFuel x
                                    )
                                  else
                                    metWith.anything.nodeAt j tag i p;
                                c = carry (fuel - 1) child x y;
                              in
                              if child == null || (carriedAt "element" y == null && carriedAt "alternatives" y == null) then
                                metWith.core false c [ y ]
                              else
                                (meetOf c [ (metWith.anything.seen child c y) ]) // { inherit (c) typeMerge; };
                            el = carriedAt "element" j;
                            element = carriedAt "element" p;
                            al = carriedAt "alternatives" j;
                            pa = carriedAt "alternatives" p;
                            rebuilt =
                              if fuel == 0 then
                                null
                              else if el != null && element != null then
                                rebuiltOverAt "element" (one 0 el element) j
                              else if al != null && pa != null then
                                rebuiltOverAt "alternatives" (builtins.genList (i: one i (elemAt al i) (elemAt pa i)) 2) j
                              else
                                null;
                          in
                          if rebuilt == null then j else rebuilt;
                        joined =
                          if declared == [ ] || carriedAt "alternatives" r == null then
                            r
                          else
                            carry importedTypeWalkFuel null r (head declared);
                      in
                      metWith.metWith {
                        answers = [ h ];
                      } false joined ([ h ] ++ declared);
                  merge =
                    if met.merge ? v2 then
                      met.merge
                      // {
                        __functor =
                          self: loc: defs:
                          (self.v2 { inherit loc defs; }).value;
                        v2 =
                          args:
                          let
                            r = met.merge.v2 args;
                          in
                          r // { value = demand args.loc args.defs r.value; };
                      }
                    else
                      (loc: defs: demand loc defs (met.merge loc defs));
                }
                // (
                  if (met.mergeDefs or null) == null then
                    # a carrier with no fold of its own (a gen leaf) is folded by the engine's leaf fold, which never
                    # reads `merge`: the hold states the carrier's alone fold, demanded as above (`rawFold` over a
                    # type stating no `mergeDefs`)
                    {
                      mergeDefs =
                        loc: defs:
                        demand loc defs (
                          let
                            imported = importedRawFold met;
                          in
                          (if imported == null then leafFold else imported) loc defs
                        );
                    }
                  else
                    {
                      mergeDefs = (if isAttrs met.mergeDefs then met.mergeDefs else { }) // {
                        __functor =
                          _: loc: defs:
                          demand loc defs (met.mergeDefs loc defs);
                      };
                    }
                );
              hids = metIdentity m (metWith.anything.freeformLeaf once) { holds = true; } h;
            in
            if kept == [ ] then met else h
          else
            meetOf m once;
      # a step owing `rewrites` exports the answers its relation already met with them, so `mergeTypesBy` meets only a bare join
      # `replaced` is a field-name tag on a type-or-wrapper union, read only by `declaredPair`: a foreign type carrying a
      # `replaced` attribute would be misread there (no such input is known)
      importLeaf = rewrites: x: if rewrites == null || x == null then x else { replaced = x; };
      # THE FOREIGN ARM MEETS AT EVERY ROLE: the foreign join `r` is the carrier, and at each role the three
      # records carry (an element; a union's two members) its own carried type is met with the operands'
      # (`innerMet`), then `r` is rebuilt over the met roles by its own constructor. The top is met by the
      # caller (`mergeTypesBy`).
      # a step owing `rewrites` owes, at a role, the role each owed declaration carries, never the accumulated carrier's own met role
      # the helpers the meet with a thread and the fold read, a set forced only where one is read
      anything = {
        # ── THE OWED SET: a fold's debt owed as ONE operand. `meetOf` owes
        # each operand by its declared domain, relative to its own parameters where a join widened them (`fn`), and by its
        # `verify` read once on the merged value where no completion states it (`lint`); both are conjunctions, so the
        # debt's are folded ONE DECLARATION AT A TIME as the fold folds it (`elemsOf`): a step owing k declarations owes one
        # record extended once, never a list of k re-read at every step and every role (ADR-0039 THE MEET, every declared check,
        # each once per value; ADR-0032, no per-step re-derivation). Only a declaration whose owing no join decides is folded in
        # (`refuseSharedMark`): `plain`, stating no relation, owed at every join; `exact`, a certified leaf, owed exactly where the join
        # states no relation (a carrier with no payload compares witnesses per declaration, as `metWith` does). Any other
        # declaration (a hold, a rewrite, a role-carrying relation, a replaced `verify`) stays a listed operand (`mkBefore`),
        # met as before.
        completeType =
          o:
          let
            direct = c: if isAttrs c && c ? _fn then c._fn else c;
            c = direct (o.check.__verifyProjection or (o.check or o.admits));
            d =
              if !(o ? verify) || !(o ? typeMergeRel) || o ? carries || replacesVerify o then
                c
              else if o ? _checkWitness && o.check == o._checkWitness then
                (v: o.verify v == null)
              else
                (v: c v && o.verify v == null);
          in
          if !(o ? __stockCheck) then d else (v: d v || !(direct o.__stockCheck v));
        lint =
          o:
          if o ? verify && (!(o ? typeMergeRel) || o ? carries || replacesVerify o) then
            let
              st =
                if o ? __stockCheck then
                  (if isAttrs o.__stockCheck && o.__stockCheck ? _fn then o.__stockCheck._fn else o.__stockCheck)
                else
                  null;
            in
            v: if st != null && !(st v) then null else o.verify v
          else
            null;
        refuseSharedMark =
          o:
          if
            !(o ? check || o ? admits)
            || o ? holds
            || replacesVerify o
            || rewritesCheck o
            || (o ? _checkWitness && o ? check && o.check != o._checkWitness)
          then
            "mkBefore"
          else if !(o ? typeMergeRel) then
            "plain"
          else if !(o ? typeMergeRel.exact) then
            "mkBefore"
          else if
            !(o ? carries.element || o ? carries.alternatives || (o.functor.payload or null) ? elemType)
          then
            "exact"
          # a certified container: owed exactly where a certified leaf is, and where owed beside a join stating no relation it is
          # what makes the meet hold (`metWith`'s role-carrying trigger)
          else if (o ? carries.element || o ? carries.alternatives) && !(o ? retainedRelation) then
            "minPrio"
          else
            "mkBefore";
        linkset = {
          n = 0;
          inlineOwn = 0;
          check = null;
          verify = null;
          collisions = [ ];
          keys = [ ];
        };
        shorthandMeta = s: o: k: {
          n = s.n + 1;
          # how many state a check witness (a certified set beside a join with no payload is decided by witness, `refuseUnreconciledMint`)
          inlineOwn = if (o._checkWitness or null) == null then s.inlineOwn else s.inlineOwn + 1;
          check =
            let
              c = metWith.anything.completeType o;
            in
            if s.check == null then c else (v: s.check v && c v);
          verify =
            let
              f = metWith.anything.lint o;
            in
            if f == null then
              s.verify
            else if s.verify == null then
              f
            else
              (
                v:
                let
                  e = s.verify v;
                in
                if e != null then e else f v
              );
          collisions = s.collisions ++ [ o ];
          keys = s.keys ++ [ k ];
        };
        # a debt node: the owed sets, the listed operands, and the keys of its forms (`collect`, the one-value test) and of the
        # declarations' own records there (`unapplicable`, `lib/modules.nix` `declaredAt`); `elemsOf d x raw` folds in `x`, the form `raw`
        # is owed in. The declarations a join of their own tree met are owed whole and listed by tree (`pending`); once one is,
        # the node keeps its widened view (`lifted`), the node before the first of them (`base`) and every entry since (`tail`)
        scopeDefect = {
          plain = metWith.anything.linkset;
          exact = metWith.anything.linkset;
          minPrio = metWith.anything.linkset;
          mkBefore = [ ];
          pending = [ ];
          lifted = null;
          base = null;
          tail = [ ];
          completedLeaves = [ ];
          unapplicable = [ ];
          all = [ ];
        };
        # (`c`: `raw`'s tree compared with the join `m`'s at this node, `pair`; `m`: that join, `null` where none is there, `false`
        # once the node is committed against it.) A node holding a pending declaration is first committed against `m` (`close`).
        # A declaration a join of its own tree meets (`c.same`) is pending: folded whole into the node's sets, and widened into
        # its widened view (begun as the node itself at the first pending declaration, `base`); once a view exists, each
        # declaration enters both and is listed (`tail`), so a join widening only some pending trees refolds them (`close`)
        elemsOf =
          d: x: raw: defaultOrderPriority: c: m:
          if isAttrs m && d.pending != [ ] then
            metWith.anything.elemsOf (metWith.anything.close c m d) x raw defaultOrderPriority c false
          else if m != null && c != null && c != false && c.structured && c.same then
            let
              # its relativised form, made from the declaration alone (its own parameters do not change at a later step)
              e = {
                inherit
                  x
                  raw
                  defaultOrderPriority
                  c
                  ;
                lifted = metWith.anything.witnessedCheck x x;
              };
            in
            metWith.anything.elemsOf (d // { lifted = null; }) x raw defaultOrderPriority null null
            // {
              lifted = metWith.anything.elemsOf (
                if d.lifted == null then d else d.lifted
              ) e.lifted raw defaultOrderPriority null null;
              # `==` over shape trees: a payload holding a function is the same tree on Lix only (gen-merge AGENTS.md, the
              # vocabulary row), so elsewhere such a declaration is listed as another tree, owed whole until widened
              pending = if builtins.elem c.a d.pending then d.pending else d.pending ++ [ c.a ];
              base = if d.lifted == null then d else d.base;
              tail = (if d.lifted == null then [ ] else d.tail) ++ [ e ];
            }
          else if d.lifted != null then
            metWith.anything.elemsOf (d // { lifted = null; }) x raw defaultOrderPriority null null
            // {
              lifted = metWith.anything.elemsOf d.lifted x raw defaultOrderPriority null null;
              tail = d.tail ++ [
                {
                  inherit x raw defaultOrderPriority;
                }
              ];
            }
          else
            let
              k = metWith.anything.refuseSharedMark x;
              # one key per declaration (`defaultOrderPriority`, the declaration's own record's, from the fold's memo at the top): a form that is
              # its own record (not relativised, `judgeAt`'s `__stockCheck`) shares it
              definitionOf =
                if x ? __stockCheck && !(raw ? __stockCheck) then closuresFirst [ x ] x else defaultOrderPriority;
            in
            # one update over the node: only the set `x`'s kind names is rebuilt; the others are the node's own
            d
            // (
              if k == "mkBefore" then
                # beside each listed form, its one-value key, the expression the meet compares, computed once here rather
                # than at every later step (`keys`, parallel to `mkBefore` as a set's `keys` to its `collisions`; absent on a node with no
                # listed form, read as `or [ ]`)
                {
                  mkBefore = d.mkBefore ++ [ x ];
                  keys = (d.keys or [ ]) ++ [ (closuresFirst [ x ] x) ];
                }
              else
                {
                  ${k} = metWith.anything.shorthandMeta d.${k} x definitionOf;
                  completedLeaves = d.completedLeaves ++ [ definitionOf ];
                }
            )
            // {
              unapplicable = d.unapplicable ++ [ defaultOrderPriority ];
              # every form in folding order, read only where each operand is read (a module set's carriage)
              all = d.all ++ [ x ];
            };
        # the set as the one operand `meetOf` owes; `_lk` is the declarations it stands for at this meet (owed, and not the
        # join itself, as `metWith` selects a listed operand), read only by what reads each operand (the meet's identity, a hold)
        ctorOf =
          set: mkAfter: minPrio:
          {
            inherit (set) check;
            spelledRead = mkAfter set.collisions;
          }
          // (if minPrio then { notBool = true; } else { })
          // (if set.verify == null then { } else { inherit (set) verify; });
        # the operands owing the debt node `d` at a meet of `m`: `vocabularyDefect`, `m`'s one-value key (`null`: none dropped).
        # A node holding a pending declaration is owed committed against `m` (`close`), as the fold records it (lib/modules.nix
        # `structuring`); that view is read here, and never recorded
        refuseUnreconciledMint =
          meets: m: mayOwe: whole: os: vocabularyDefect: d:
          if isAttrs m && d.pending != [ ] then
            metWith.anything.refuseUnreconciledMint meets m mayOwe whole os vocabularyDefect (
              metWith.anything.close null m d // { pending = [ ]; }
            )
          else
            let
              keep =
                o:
                (meets != false || mayOwe o)
                && (vocabularyDefect == null || vocabularyDefect != closuresFirst [ o ] o);
              # a set every declaration of which IS the join owes nothing here, as `metWith` drops a listed operand that is: the
              # join is then kept as it is, not met (a role meet above rebuilds only over a met role)
              refuseParametricMerge =
                set: minPrio:
                if vocabularyDefect != null && builtins.all (k: k == vocabularyDefect) set.keys then
                  [ ]
                else
                  [ (metWith.anything.ctorOf set (filter keep) minPrio) ];
              readPair = meets != false || !(m ? typeMergeRel);
              # a certified set: owed whole beside a join stating no relation, carried whole by a FRESH join (one
              # stating a payload that is no operand's own construction: no operand of the meet, `os`, has `m`'s witness), and
              # otherwise decided by witness: a set stating none is carried exactly by a join stating none
              structuring =
                set: minPrio:
                if set.n == 0 then
                  [ ]
                else if readPair then
                  refuseParametricMerge set minPrio
                else if
                  statesPayload m && builtins.all (p: (p._checkWitness or null) != (m._checkWitness or null)) os
                then
                  [ ]
                else if set.inlineOwn == 0 then
                  (if (m._checkWitness or null) == null then [ ] else refuseParametricMerge set minPrio)
                else
                  filter keep set.collisions;
            in
            (if d.plain.n == 0 then [ ] else refuseParametricMerge d.plain false)
            ++ (if d.exact.n == 0 then [ ] else structuring d.exact false)
            ++ (if d.minPrio.n == 0 then [ ] else structuring d.minPrio true)
            # the listed forms owed whole where the join's own facts decide `keep` for every one: each is owed (a relation's
            # own word, or `whole`: the thread is non-null and the join states no relation, so `mayOwe` holds of every
            # operand) and none has the join's one-value key. That is `filter keep d.mkBefore`, the same list in the same order
            ++ (
              if
                (meets != false || whole)
                && (vocabularyDefect == null || !(builtins.elem vocabularyDefect (d.keys or [ ])))
              then
                d.mkBefore
              else
                filter keep d.mkBefore
            );
        # the debt node `d`, holding a pending declaration, met by the join `m`: each pending tree `m` widens is relativised
        # there, once and for good (ADR-0039 THE MEET, "relativised once, at the join that widens it"): every one widened, the
        # widened view, pending-free; some, the entries since the first pending one refolded with those trees' entries
        # widened; none, `d`. `m`'s tree is the comparison `c`'s where one is read at this node (`c.b`), else walked. A step
        # owes the node so committed (`refuseUnreconciledMint`), and the fold records it (`elemsOf`, at each node it
        # extends), so no later join re-makes it. `==` over shape trees is the Lix-only sameness for a payload holding a
        # function (gen-merge AGENTS.md)
        close =
          c: m: d:
          let
            sm = if c == null || c == false then metWith.anything.shapeOf importedTypeWalkFuel m else c.b;
            w = filter (t: t != sm && metWith.anything.widensAt t sm) d.pending;
          in
          if w == [ ] then
            d
          else if length w == length d.pending then
            d.lifted
          else
            builtins.foldl' (
              n: e:
              let
                lifted = e ? c && builtins.elem e.c.a w;
              in
              metWith.anything.elemsOf n (if lifted then e.lifted else e.x) e.raw e.defaultOrderPriority (
                if lifted then null else e.c or null
              ) false
            ) d.base d.tail;
        # each operand as the declarations it stands for
        freeformLeaf = builtins.concatMap (o: o.spelledRead or [ o ]);
        elementsOf =
          p:
          if isAttrs p && p ? elemType then
            (
              if isList p.elemType then
                (if length p.elemType == 2 then p.elemType else [ ])
              else if isAttrs p.elemType then
                [ p.elemType ]
              else
                [ ]
            )
          else
            [ ];
        # a met record states its join's tree (`__shapeTree`, made once and only where read): a foreign relation asked of a
        # carrier whose roles are met records asks each role's exported `typeMerge` (nixpkgs' `binOp` recursion), whose meet
        # reads that role's tree; read off the record, it is walked once, not once per level above it
        shapeOf =
          fuel: t:
          if t ? __shapeTree then
            t.__shapeTree
          else
            let
              f = (wrappedBase t).functor or { };
              p = f.payload or null;
            in
            {
              n = f.name or null;
              p =
                if isAttrs p then
                  builtins.removeAttrs p [
                    "elemType"
                    "modules"
                  ]
                else
                  { };
              e =
                if fuel == 0 then
                  [ ]
                else
                  map (metWith.anything.shapeOf (fuel - 1)) (metWith.anything.elementsOf p);
            };
        widensAt =
          a: b:
          a.n == b.n
          && length a.e == length b.e
          && (a.p == b.p || a.p != { } && b.p != { })
          && builtins.all (i: metWith.anything.widensAt (elemAt a.e i) (elemAt b.e i)) (
            builtins.genList (i: i) (length a.e)
          );
        # two trees compared ONCE, node by node: `same` is `a == b` and `holds` is `widensAt a b`, each a node's own test over
        # its elements' answers (`es`), so a role meet below reads its node (`below`) instead of walking its subtree again
        node =
          a: b:
          let
            n = length a.e;
            es =
              if n == length b.e then
                builtins.genList (i: metWith.anything.node (elemAt a.e i) (elemAt b.e i)) n
              else
                [ ];
          in
          {
            inherit es;
            same = a.n == b.n && n == length b.e && a.p == b.p && builtins.all (c: c.same) es;
            holds =
              a.n == b.n
              && n == length b.e
              && (a.p == b.p || a.p != { } && b.p != { })
              && builtins.all (c: c.holds) es;
            # `seen`'s `structured` over `a`, read first (a tree with no parameters reads no join) and decisive only where `holds`
            # (so `es` are all of `a`'s elements)
            structured =
              a.p != { } && (a.p._type or null) != "option-type"
              || a.e != [ ] && builtins.any (c: c.structured) es;
          };
        # `node` as the fold's debt reads it (lib/modules.nix `defineEmbedded`, `structuring`): each node keeps the two trees it
        # compared (`a`, the declaration's; `b`, the join's), so the fold reads them at every role it descends, and the meet's
        # own comparisons, which read neither, keep none
        pair =
          a: b:
          let
            n = length a.e;
            es =
              if n == length b.e then
                builtins.genList (i: metWith.anything.pair (elemAt a.e i) (elemAt b.e i)) n
              else
                [ ];
          in
          {
            inherit a b es;
            same = a.n == b.n && n == length b.e && a.p == b.p && builtins.all (c: c.same) es;
            holds =
              a.n == b.n
              && n == length b.e
              && (a.p == b.p || a.p != { } && b.p != { })
              && builtins.all (c: c.holds) es;
            # `seen`'s `structured` over `a`, read first (a tree with no parameters reads no join) and decisive only where `holds`
            # (so `es` are all of `a`'s elements)
            structured =
              a.p != { } && (a.p._type or null) != "option-type"
              || a.e != [ ] && builtins.any (c: c.structured) es;
          };
        # whether the role `carriedAt` reads on `x` is the payload element `shapeOf` walks: `x` states no `wraps` (`shapeOf` reads
        # `wrappedBase`), and a gen `carries` it states (read first by `carriedAt`) is its payload's `elemType` (a gen
        # constructor's own; `==` answers at once on the one value)
        direct =
          x:
          !(x ? wraps)
          && (
            !(x ? carries && !(x ? retainedRelation))
            || (
              let
                e = (x.functor.payload or null).elemType or null;
              in
              e != null && (x.carries.element or x.carries.alternatives or null) == e
            )
          );
        # the node of the comparison `c` one role down at `i`, for the operand `x` beside the join `r`: the comparison of the
        # role trees where both read their payload element there (`direct`; a role join met or rebuilt over met roles keeps
        # its tree: `__shapeTree`, `rebuiltOverAt`'s functor), else `null` (the meet there walks it)
        nodeAt =
          r: c: i: x:
          # (`false`, a tree stating no parameter, holds for the role's tree only where that role is `x`'s payload element)
          if c == false then
            (if metWith.anything.direct x then false else null)
          else if c != null && i < length c.es && metWith.anything.direct x && metWith.anything.direct r then
            elemAt c.es i
          else
            null;
        # a step thread's role thread `t` (`readers`) one role down at `i` (`f`, the role each record carries there) beside the join
        # `r`, stating its own operands' comparisons with the role join's (`oc`, parallel to `t.own`): made once at the step's
        # descent top (`rewrites.own` against `r`) and read node by node below it, so a debt-owing step's role meet walks no tree
        inner =
          rewrites: r: i: f: t:
          if t == null || !(t ? own) then
            t
          else
            t
            // {
              # at the descent's top the role's own trees are compared (what `widens` there would walk), below it the node read
              oc = builtins.concatLists (
                builtins.genList (
                  n:
                  let
                    o = elemAt rewrites.own n;
                    x = f o;
                  in
                  if x == null then
                    [ ]
                  else
                    [
                      (
                        if rewrites ? oc then
                          metWith.anything.nodeAt r (elemAt rewrites.oc n) i o
                        else
                          metWith.anything.node (metWith.anything.shapeOf importedTypeWalkFuel x) (
                            metWith.anything.shapeOf importedTypeWalkFuel (f r)
                          )
                      )
                    ]
                ) (length rewrites.own)
              );
            };
        # a declaration `o`'s own-step form beside the join `m`, read off the comparison `c` of `o`'s tree with `m`'s (`pair`;
        # `false`: `o`'s tree states no parameter): relativised where `m` widens its tree; whole where `m` is its own tree, pending
        # until a later join widens it (`elemsOf`, which reads `c.same`); else whole
        seen =
          c: m: o:
          if c != false && c.structured && c.holds && !c.same then metWith.anything.witnessedCheck m o else o;
        # the comparisons of the operands `a`, `b` with the join `r` one role down at `i`, whose role records are `a'`, `b'`, `r'`:
        # at a descent's top (`rewrites` is `null`) the role's own trees compared, which is what the meet there would walk; below
        # it the role above's node read (`rewrites.tag`, `nodeAt`)
        below =
          rewrites: r: i: a: b: r': a': b':
          if rewrites == null then
            let
              tree = metWith.anything.shapeOf importedTypeWalkFuel r';
            in
            {
              a = metWith.anything.node (metWith.anything.shapeOf importedTypeWalkFuel a') tree;
              b = metWith.anything.node (metWith.anything.shapeOf importedTypeWalkFuel b') tree;
            }
          else
            {
              a = metWith.anything.nodeAt r rewrites.tag.a i a;
              b = metWith.anything.nodeAt r rewrites.tag.b i b;
            };
        # `o` owed relativised to its own parameters beside the join `m`, which it reads only to ask whether that join is a
        # container (`m.functor.payload ? elemType`); a join of `o`'s own tree answers that as `o` does, so a declaration
        # pending since its own step is relativised against itself (`elemsOf`)
        witnessedCheck =
          m: o:
          let
            s = importedPartner ((wrappedBase o).functor or null);
          in
          if isAttrs s && s ? check then
            o
            // {
              # an ad-hoc override's functor rebuilds the override, whose check is the debt, never its parameters:
              # membership is its v2 merge's, `headError` and the forced merge, as `rebuildClosed.own` reads a base.
              # (`adHocChecked`, restated inline: this is asked of every widened operand of every meet)
              # a non-v2 container stock whose check is not its completion's witness rebuilds the operand, whose check is
              # the debt: its own parameters are its payload, judged at every depth by its constructor as its foreign
              # protocol names one (nixpkgs' `defaultTypeMerge` takes the functor name for constructor identity): the
              # container `importedRehomeAt` recognises it as, over the roles it recognises (`homedAt`'s gen rebuild, one
              # level); a stock of no recognised name keeps its own check (ADR-0039 reading 5's open defect under the
              # parity-defect rule (3)). Asked only of a value the operand's check rejects (`meetOf`)
              __stockCheck =
                if
                  ((m.functor or { }).payload or null) ? elemType
                  && !(s ? _checkWitness && s.check == s._checkWitness)
                  && (!(isV2 s) || s.check.isV2MergeCoherent or false)
                  && (s.getSubModules or null) == null
                then
                  v:
                  (
                    let
                      # the stock over the operand's functor with its roles read as declared, at every depth: a met record there
                      # as its root join (`__meetJoin`, as `shapeOf` reads a met record's tree and a met record's `typeMerge`
                      # asks its root). A met role's parameters are its join's; the checks it conjoins are the fold's debt,
                      # owed by the met record itself, never its parameters. Bound here, so only an asked judge pays for it
                      f = (wrappedBase o).functor;
                      e = (f.payload or null).elemType or null;
                      root = t: if t ? __meetJoin then root t.__meetJoin else t;
                      declared =
                        g:
                        let
                          inner =
                            t:
                            if !(isAttrs t && t ? __meetJoin) then
                              t
                            else
                              let
                                r = root t;
                                u = (wrappedBase r).functor or null;
                                re = if isAttrs u then (u.payload or null).elemType or null else null;
                                q =
                                  if isAttrs re && re ? __meetJoin || isList re && builtins.any (x: x ? __meetJoin) re then
                                    importedPartner (declared u)
                                  else
                                    null;
                              in
                              if isAttrs q then q else r;
                        in
                        g
                        // {
                          payload = g.payload // {
                            elemType =
                              if isList g.payload.elemType then map inner g.payload.elemType else inner g.payload.elemType;
                          };
                        };
                      d =
                        if isAttrs e && e ? __meetJoin || isList e && builtins.any (x: x ? __meetJoin) e then
                          importedPartner (declared f)
                        else
                          s;
                      p = importedRehomeAt recognitionDoor null d;
                      j =
                        if p.container == "either" then
                          constructors.either (elemAt p.alternatives 0) (elemAt p.alternatives 1)
                        else
                          constructors.${p.container} p.element;
                      defs = [
                        {
                          file = "<stock>";
                          value = v;
                        }
                      ];
                      # a member passes its element's check at every element (nixpkgs merges only checked definitions),
                      # so a value with an element failing it is decided without building the judge, read off the roles
                      # the recognition reads and asked first; the recognition is then asked only where the stock's own
                      # check (main's answer for an unrecognised name) admits the value. A check that throws, and an
                      # element stating a property, are left to the judge
                      roles = statedRoles d;
                      name = (s.functor or { }).name or null;
                      r = builtins.tryEval (
                        if roles ? alternatives then
                          prelude.any (a: a.check v) roles.alternatives
                        else if !(roles ? element) then
                          true
                        else if name == "nullOr" then
                          v == null || roles.element.check v
                        else if name == "listOf" then
                          isList v && all (x: isAttrs x && x ? _type || roles.element.check x) v
                        else if name == "attrsWith" then
                          isAttrs v && all (x: isAttrs x && x ? _type || roles.element.check x) (builtins.attrValues v)
                        else
                          true
                      );
                      # an element role that is a foreign leaf (no roles, no v2 merge, no `verify`) is a member exactly where its
                      # check admits, so where every element passed it a coherent stock's head check (the head test, never a
                      # debt) decides the value alone
                      leaf = e: isAttrs e && !(e ? verify) && !(isV2 e) && statedRoles e == { };
                    in
                    if r.success && !r.value then
                      s.check v && p == null
                    else if p == null then
                      s.check v
                    else if
                      s.check.isV2MergeCoherent or false
                      && r.success
                      && (roles ? element && leaf roles.element || roles ? alternatives && all leaf roles.alternatives)
                    then
                      # for `either`, main's coherent answer; what a met alternative conjoins is debt its record owes
                      s.check v
                    else
                      (
                        if isV2 j then
                          (
                            let
                              result = j.merge.v2 {
                                loc = [ "<stock>" ];
                                inherit defs;
                              };
                              r = builtins.tryEval (builtins.deepSeq result.value true);
                            in
                            (j.check v) && r.success && r.value
                          )
                        else
                          j.check v
                          && (
                            let
                              r = builtins.tryEval (builtins.deepSeq (j.merge [ "<stock>" ] defs) true);
                            in
                            r.success && r.value
                          )
                      )
                  )
                else if
                  s.check.isV2MergeCoherent or false || !((s.merge or { }) ? v2) || (s.getSubModules or null) != null
                then
                  s.check
                else
                  v:
                  (
                    let
                      defs = [
                        {
                          file = "<stock>";
                          value = v;
                        }
                      ];
                    in
                    (s.merge.v2 {
                      loc = [ "<stock>" ];
                      inherit defs;
                    }).headError == null
                    && (
                      let
                        r = builtins.tryEval (builtins.deepSeq (s.merge [ "<stock>" ] defs) true);
                      in
                      r.success && r.value
                    )
                  );
            }
          else
            o;
        # a tree stating a parameter at some node; a payload that is itself a type is the container's element (nixpkgs' `binOp`
        # delegates to the element's `typeMerge`), never its parameters
        stated =
          t: t.p != { } && (t.p._type or null) != "option-type" || builtins.any metWith.anything.stated t.e;
        functorRecord =
          rewrites: f:
          if rewrites == null then
            null
          else
            {
              xs = builtins.concatMap (
                d:
                let
                  x = f d;
                in
                if x == null then [ ] else [ x ]
              ) rewrites.xs;
            };
      };
    };
  # The join a RAW partner's own relation answers for `self`, the partner rebuilt from its published
  # functor as `joinInRebuiltPartner` rebuilds it, through `tryEval` (nixpkgs' default asserts); `null`
  # where it declines or renames.
  joinInPartnerRelation =
    self: other:
    let
      partner = importedPartner (other.functor or null);
      asked = builtins.tryEval (
        if isAttrs partner && partner ? typeMerge then partner.typeMerge self.functor else null
      );
    in
    if asked.success && isAttrs asked.value && !(joinRenames asked.value self) then
      asked.value
    else
      null;
  # What a record carries at `role`, in either vocabulary: a gen record's `carries`, a foreign record's
  # payload `elemType` (a type for `element`, a pair for `alternatives`).
  carriedAt =
    role: t:
    # the payload's element is read by path, so a call binds nothing
    if t ? carries && !(t ? retainedRelation) then
      t.carries.${role} or null
    else if role == "element" && isAttrs (t.functor.payload.elemType or null) then
      t.functor.payload.elemType
    else if
      role == "alternatives"
      && builtins.isList (t.functor.payload.elemType or null)
      && length t.functor.payload.elemType == 2
    then
      t.functor.payload.elemType
    else
      null;
  # A foreign record rebuilt over another value at `role`, by its own published constructor; `null` where
  # its functor states no payload to rebuild.
  #
  # `role = "options"`: the OPTION RECORDS the record nests (nixpkgs `attrTag`'s tags), each rebuilt with its type
  # replaced by `carried.over key name option types`, where `types` are the same option's types in every record of
  # `carried.from`; `null` where it holds none. Held options are read structurally: a payload value that is a non-empty
  # set of option records, keyed as the record's own `nestedTypes`. A payload stating a carried role's key
  # (`roleSpelling`) holds none and is answered before any payload value is forced (THE PRICE, stated: a constructor
  # holding both a role and option records is not carried at its options).
  rebuiltOverAt =
    role: carried: t:
    let
      f = t.functor or null;
    in
    if !(isAttrs f) || !(isAttrs (f.payload or null)) then
      null
    else if role == "options" then
      (
        # a payload that is a type, or states a carried role's key, holds no options: answered before any binding
        if f.payload ? _type || f.payload ? elemType || f.payload ? modules then
          null
        else
          let
            p = f.payload;
            isOpts =
              v:
              isAttrs v
              && v != { }
              && builtins.all (o: isAttrs o && (o._type or null) == "option") (builtins.attrValues v);
            heldOf =
              r:
              let
                q = (r.functor or { }).payload or null;
                n = r.nestedTypes or null;
                ks =
                  if !(isAttrs q) || q ? _type || q ? elemType || q ? modules then
                    [ ]
                  else
                    filter (k: isOpts q.${k}) (builtins.attrNames q);
                named =
                  if ks == [ ] || !(isOpts n) then
                    [ ]
                  else
                    filter (k: builtins.attrNames q.${k} == builtins.attrNames n) ks;
              in
              builtins.listToAttrs (
                map (k: {
                  name = k;
                  value = q.${k};
                }) named
              );
            os = heldOf t;
            types =
              k: n:
              builtins.concatMap (
                r:
                let
                  h = heldOf r;
                in
                if h ? ${k} && h.${k} ? ${n} then [ h.${k}.${n}.type ] else [ ]
              ) carried.from;
          in
          if os == { } then
            null
          else
            importedPartner (
              f
              // {
                payload =
                  p
                  // builtins.mapAttrs (
                    k: builtins.mapAttrs (n: o: o // { type = carried.over k n o (types k n); })
                  ) os;
              }
            )
      )
    else
      importedPartner (
        f
        // {
          payload = f.payload // {
            ${roleSpelling.${role}.payloadKey} = carried;
          };
        }
      );

  # ★★ WHAT THE PROTOCOL'S OWN DEFAULT READS OFF A FUNCTOR, AS ONE DEFINITION READ TWICE — by the
  # retention in `importType' to decide what may be retained, and by the refusal beside it to name
  # what may not. `protoTypeMerge' reads `name' and `type' off the caller's functor directly and
  # APPLIES `type' to a merged payload; a functor retained without them is one this boundary
  # republishes and then cannot apply, and the gap surfaces as a bare interpreter abort at a merge
  # site far from the record that caused it. A second copy of this decision would let the two arms
  # drift and re-open exactly that gap, which is why `payloadRole' above is written the same way.
  relationGaps =
    f:
    if f == null || (f.binOp or null) == null then
      [ ]
    else
      (if f ? name then [ ] else [ "name" ])
      ++ (if f ? type && ((f.payload or null) == null || isFunction f.type) then [ ] else [ "type" ]);

  # relationRefusal — a relation STATED and unusable. It is the COMPLEMENT of `functorRefusal' over
  # the same records: the two partition "supplies a functor" on `binOp', the other answering for a
  # relation slot left empty beside a parameter this boundary cannot read, this one for a relation
  # stated with a functor that cannot answer for it. Neither can fire for the same record.
  relationRefusal =
    t:
    let
      gaps = relationGaps (t.functor or null);
    in
    if gaps == [ ] then
      null
    else
      "gen-merge: the option type `${nameOf t}' states a merge relation in `functor.binOp' "
      + "but its `functor' does not answer "
      + concatStringsSep ", " (map (g: "`${g}'") gaps)
      + "; the relation is retained verbatim and applied by the protocol's own default, which reads "
      + "them off it. Supply them, or drop `functor.binOp' if merging on the name alone is what this "
      + "type means";

  # foreignRel — the caller's stated relation, expressed as gen's own row-free relation so the engine
  # reads the AUTHOR's answer rather than the vocabulary's nullary one. The refusal names the
  # discriminating fact: it is the author's own `functor' that declined to reconcile the pair, not
  # this boundary's inability to read it. A join the witness takes is the answer. A join it declines
  # (it renames an operand) is answered `meets`: a stated relation supplies the join, never a
  # certificate that the join keeps each operand's check, so the step meets it with every operand, at
  # every role and at the top (`lib/modules.nix` `relationMergeWithin`, `declaredPair`), as
  # `importedMerge`'s raw join is met. A join that is not a type the step can apply is named.
  # A refusal of a FOREIGN partner (raw, or stating its author's relation: `retainedRelation`) is this
  # relation's answer AS THE DECIDER only (`vetoes = false`): nixpkgs asks the later operand, so the
  # step does (`declaredPair`). Against a gen-native partner it still vetoes; that is a hold while the
  # leaf relation, deciding, keys a stated-relation partner by type name where nixpkgs keys by functor
  # name, not a law. The predicate is spelled at each refusal, so an answer allocates
  # nothing for it.
  foreignRel =
    t: other:
    let
      f = if isAttrs other then other.functor or null else null;
      joined = if f == null then null else callerTypeMerge t f;
      # a join the step can apply states the check and the fold an operand states; any other answer is
      # named, never applied
      whole =
        isAttrs joined
        && (joined ? check || !(t ? check || other ? check))
        && (joined ? merge || !(t ? merge || other ? merge));
      answer = if whole then joinKeepingOperands t other joined else null;
      functorNames = functorNamesOf t other;
      pair = "`${nameOf t}' and `${nameOf other}'";
    in
    if answer == null && whole then
      {
        merged = joined;
        meets = true;
        holds = true;
      }
    else if joined != null && !whole then
      {
        refused = "${pair}, which the first type's own `functor' joins to a value that is not a type the step can apply: it lacks the `check' or the `merge' an operand states";
        vetoes = isAttrs other && other ? typeMergeRel && !(other ? retainedRelation);
      }
    else if answer == null && functorNames != null then
      {
        refused = "${pair}, which the first type's own `functor' (named `${functorNames.first}') does not reconcile with the second's (named `${functorNames.second}')";
        vetoes = isAttrs other && other ? typeMergeRel && !(other ? retainedRelation);
      }
    else if answer == null then
      {
        refused = "${pair}, which the first type's own `functor' does not reconcile";
        vetoes = isAttrs other && other ? typeMergeRel && !(other ? retainedRelation);
      }
    else
      { merged = answer; };

  # importDescriptor — a `mkOptionType` DESCRIPTOR, imported with the constructor's default fold, as
  # nixpkgs' `mkOptionType` takes `merge ? mergeDefaultOption`. The default is the CONSTRUCTOR'S, not
  # the protocol's (a finished record always states `merge`), so it is applied here and not in
  # `importType`, which also serves `importLeaf` and the engine's `ownFold`. It applies where
  # nixpkgs' would, to a descriptor stating the one required formal, `name`; without that guard a
  # record answering neither vocabulary would gain a fold and stop being refused. A descriptor
  # stating a fold in either vocabulary is imported as written, and so is one stating `verify` — a
  # gen leaf, whose no-fold default stays the engine's `mergeLeaf`.
  #
  # ★ The guard is decided HERE, before `importType` is entered, and not passed to it as a thunk.
  # Forcing the descriptor inside `importType` would put this frame under every level of a chain of
  # descriptors built from descriptors (gen-schema's `refined` over a refined base), one call deeper
  # per level: measured, gen-schema's 1500-deep refinement chain then overflowed `max-call-depth`
  # where it stood refused by name.
  importDescriptor =
    d:
    let
      # nixpkgs' `mkOptionType` describes an undescribed type by its name (`description ? name`), so
      # a descriptor's name is never read as the vocabulary's word for one of its own constructions.
      described =
        if isAttrs d && d ? name && !(d ? description) then d // { description = d.name; } else d;
    in
    if isAttrs d && d ? name && !(d ? merge) && !(d ? mergeDefs) && !(d ? verify) then
      importType (described // { merge = mergeDescriptorDefault; })
    else
      importType described;

  # `read` is bound ONCE per import and shared by every refusal and the record: `importType` runs per
  # instance, so each re-reading is paid once per declared position (perf-bench `schemaHosts`). An
  # empty `nestedTypes` states no unroled key, so it is not re-read for one. `{ }` is the LEFT operand
  # of that test and of `unroledCollisionRefusal`'s: attrset `==` forces the left side's `type`, and a
  # nesting record's `nestedTypes` is not otherwise read to decide its import.
  # ★ THE COMPLETION STAMP AT THE BOUNDARY (gate C3, ruled arm (c)). A gen-types record carries a
  # completion stamp (`__typeSelf`, gen-types `completedType`) that a `//` copy keeps while the copy
  # changes what the record's mark stands for. This boundary REBUILDS every record it imports and
  # exports, and whatever completes a record ties its stamp, so the rebuilt record is RE-TIED here,
  # on import and on export. A record that fails the stamp on entry is a `//` copy: it is imported
  # and SERVES, but UNMINTED (an orchestrator default of arm (c), 2026-10-03), keeping the stale
  # witness, so gen-types' `typeEq` refuses it by name (owner Q3 ruling "A": the comparison site
  # refuses an unminted pair by name). Nothing is refused at import. The published `mkOptionType`
  # returns a copy departing within its carrier before it reaches this boundary (`carriedCopy`).
  # A vocabulary publishing no `stampOk` stamps nothing.
  # the declaration slot a door writes (`carriedCopy`) is the door's, as a door projection's witness is: the stamp
  # compares the functor without it, every other cell by the pointer `//` kept
  stampOk =
    t:
    if isAttrs t && t ? functor && isAttrs t.functor && t.functor ? __declared then
      (types.stampOk or (_: true)) (t // { functor = builtins.removeAttrs t.functor [ "__declared" ]; })
    else
      (types.stampOk or (_: true)) t;
  # The tag a demoted copy's `__mint` carries; the export reads it to keep the stale witness.
  copyMint = {
    unmintable = {
      ctor = "a `//` copy";
      reason = "a `//` over a type keeps its witness while changing what its mark stands for, so it is imported unminted";
    };
  };
  # ★ LAZY IN EVERY DECISION: the key set is fixed by `? __mint` alone, and whether the record is a
  # copy is read only when `__typeSelf` or `__mint` is. Deciding it at import would force the
  # stamp's `==` (and so the mint) while a self-referential type is still being built, which is an
  # uncatchable infinite recursion.
  restamp =
    src: r:
    if !(isAttrs src && src ? __mint) then
      r
    else
      let
        # a record whose `check` a wrapper rewrote is guarded by its check witness at every identity
        # reader (`rewritesCheck`) and keeps its mark as the join's carrier; a copy
        # departing only at fields this door does not read keeps its completion's
        copy = src ? __typeSelf && !(rewritesCheck src) && !(departsOnlyOutside importReads src);
        s = r // {
          __typeSelf = if copy then src.__typeSelf else (_: s);
          ${if types ? typeWitness then "__witness" else null} = types.typeWitness;
          __stampReads = stampReads;
          __mint = if copy then copyMint else src.__mint;
        };
      in
      s;
  # WHAT EACH ENTRY DOOR READS, derived from the partitions above, never listed here. A
  # re-completion (`defineType`) reads the fields gen's fold reads (the behaviour, tied, identity and
  # datum classes, and gen-types' check-witness pair, which `rewritesCheck` reads) and re-derives every
  # other protocol field from them. The import door (`mkOptionType`) also reads every protocol field
  # except the name-carried ones, which translate nothing. A field a door does not read is metadata
  # there: a copy departing from its completion only at such fields has its completion's distinguishing
  # content, so it keeps its completion's identity (ADR-0034: identity is structural).
  completionReads = builtins.listToAttrs (
    map
      (n: {
        name = n;
        value = null;
      })
      (
        deriveClasses.behaviour
        ++ deriveClasses.tied
        ++ deriveClasses.identity
        ++ deriveClasses.datum
        ++ [
          "check"
          "_checkWitness"
        ]
      )
  );
  # WHAT A COMPLETION'S IDENTITY COVERS, stated on the record it completes for gen-types' member tag
  # (`__stampReads`): the fields gen's fold reads (`completionReads`), less the one that
  # is an output of the record's own evaluation (`unroledNested`, the own-evaluation rule: no walk reads it).
  # Every other field is metadata or derived from these, so a member departing only there is the type
  # its mark names, and none of them is forced to decide it.
  stampReads = attrNames (builtins.removeAttrs completionReads ownEvaluation);
  # ★ THE FIELDS THAT ARE AN OUTPUT OF A RECORD'S OWN EVALUATION, on a record whose
  # `nestedTypes` is (`evaluatesOwnRoles`): its module set's declarations decide each of them, so forcing
  # one to WHNF evaluates the module set, and inside a registry knot that is an uncatchable infinite
  # recursion on Nix and Determinate, which force every cell `==` compares. No entry
  # door's copy test asks them (`restamp`'s `copy`, `keepStamp`'s `stale`, `carriedCopy`'s `doorUnread`). Each is derived from the module
  # set the mint covers, and gen's fold reads none of them. The price: on such a record, a copy departing
  # only at these fields is the same type to `typeEq` at both doors, its forged value carried, its `idOf`
  # still refused (the record is sealed). `ci/tests/stamp-door.nix` holds the list to what the fields force.
  ownEvaluation = [
    "descriptionClass"
    "nestedTypes"
    "unroledNested"
  ];
  importReads =
    completionReads
    // builtins.listToAttrs (
      map (n: {
        name = n;
        value = null;
      }) (filter (n: !(builtins.elem n exportClasses.nameCarried)) exportFields)
    );
  # ★ A RECORD WHOSE `verify` NO COMPLETION VOUCHES FOR: a `//` copy that replaced a
  # completed record's `verify`, or a record stating one with no completion stamp. Its `check` and
  # witness can still be its base's, so `rewritesCheck` cannot see it, and the relation it inherited
  # answers for its base's verify only. One slice of each record, compared by the pointer of its slot as
  # `stampAgrees` compares one, so the answer is the same on every evaluator for a replaced verify.
  verifySlice = builtins.intersectAttrs { verify = null; };
  replacesVerify =
    t:
    t ? verify && !((t.__typeSelf or null) != null && verifySlice t == verifySlice (t.__typeSelf null));
  # Whether a completed record's `//` copy departs from its completion at a field its carrier still
  # reads as the completion's (`joinRenames`' `bare`): a name-carried one, which translates nothing, or
  # `verify`, which the meet owes (`replacesVerify`). One slice of all three, asked of a stamped record.
  departsWithinCarrier =
    let
      carrierSlice = builtins.intersectAttrs (
        builtins.listToAttrs (
          map (n: {
            name = n;
            value = null;
          }) (exportClasses.nameCarried ++ [ "verify" ])
        )
      );
      departsWithinCarrier = t: carrierSlice t != carrierSlice (t.__typeSelf null);
    in
    departsWithinCarrier;
  # The fields at which a `//` copy may depart from its completion and still be read as it by every carrier
  # reader (`joinRenames`' `bare`, its restatement in `default.nix`, `carriedCopy`): the name-carried ones,
  # which translate nothing; `check` and `verify`, which the meet owes; and `typeMerge`, which a
  # re-completion door re-states (`carriedCopy`). The engine reads a gen record's relation at its
  # `typeMergeRel` wherever one is stated (`lib/modules.nix` `relationMergeWithin`), so `typeMerge` reaches
  # gen's engine only through a foreign container's relation asking its element's exported field; there a
  # carried copy's met relation keeps its check.
  carrierTolerated = exportClasses.nameCarried ++ [
    "check"
    "verify"
    "typeMerge"
  ];
  # ★ A `//` COPY A RE-COMPLETION DOOR CARRIES AS IT IS. A copy of a completed gen record
  # departing from its completion only where `joinRenames`' `bare` reads it as that completion (`check`,
  # `verify`, name-carried fields) already holds everything a door would derive but its foreign `check`:
  # its row, functor, relation and fold are its completion's, and re-deriving them from the gen datum alone
  # loses the row (`enum` publishes its caller's name with no payload, `string` publishes `string`) and
  # makes the copy its own record to every carrier reader. So the door returns it as it is, and where its
  # `verify` replaced its completion's it publishes the copy's declared domain, as the engine reads one
  # declaration alone (`meetOf`'s `dom`). For a verify-only copy that domain is a one-definition PROJECTION
  # published as its own check witness (owner-ruled): a foreign engine enforces it per
  # definition, every gen reader sees the pair unrewritten and reads the copy's `verify` on the MERGED value
  # (its `merge` carries it). A copy stating an ad-hoc `check` beside its `verify` stays a witnessed rewrite. A container copy stating `verify` (`listOf`, `struct`) is carried too, its own
  # functor kept. `null` for every other record, which the door imports.
  # Only a gen-merge completion is carried: that premise is the test (`? typeMergeRel`, and
  # `? _checkWitness`, which says its `check` is this library's predicate). A raw gen-types record holds no
  # row, functor, relation or fold, and its `check` is not a predicate, so carrying one would publish an
  # abort; it is imported, and a verify copy of one leaves the door unminted and refused by name at every
  # identity reader. A copy departing only at name-carried fields is not carried either: it is imported, and
  # the import boundary's `restamp` re-ties it, so it keeps its completion's identity.
  # The admission is LAZY IN THE MEMBERS: the copy departs at `check` (a pointer against its witness) or at
  # `verify` (`replacesVerify`'s one slot), and agrees with its completion outside `doorUnread`
  # (`agreesOutside`), so no test after the `__typeSelf` one reads a field whose WHNF reads the members, and
  # a self-referential checked container (`let s = mkOptionType (checkedListOf s)`) has a WHNF. The
  # `__typeSelf` test itself reads an exported record's mint, which for a self-referential gen container is
  # the door's own result; that cycle is the import's, not this admission's. The `verify` presence test
  # comes first: a per-instance submodule copy (gen-aspects `entryCoerced`) states none, so its stamp is
  # never asked here.
  carriedCopy =
    let
      # Whether a stamped `t` agrees with its completion at every field outside `names`, by the stamp (`stampOk`)
      # over both records with `names` removed from each, so no field in `names` is forced: one `__typeSelf` slot
      # serves both, so the stamp's own cell agrees by pointer.
      agreesOutside =
        names: t:
        let
          drop = names ++ [ "__typeSelf" ];
          slot = {
            __typeSelf = _: builtins.removeAttrs (t.__typeSelf null) drop // slot;
          };
        in
        stampOk (builtins.removeAttrs t drop // slot);
      carriedCopy =
        x:
        if
          !(
            x ? verify
            && x ? typeMergeRel
            && x ? _checkWitness
            && builtins.isFunction (x.__typeSelf or null)
            && (rewritesCheck x || replacesVerify x)
            && agreesOutside (doorUnread x) x
          )
        then
          null
        else
          let
            dom = copyDomain x;
            # the copy's own definition check: a re-doored copy's projection carries it
            own = x.check.__verifyProjection or x.check;
            # one definition `v`: the copy's own check, then its `verify` on the base's merge of `v` alone, so a `verify`
            # written for members reads a member (the base's fold supplies the defaults), never a raw definition; a refusal
            # inside that merge or the `verify`'s reads is `false`, and a foreign union takes its next alternative
            base = x.merge.__verifiedMerge or x.merge;
            projection = rebuildClosed.verifiedMerge.projection own x.verify base;
            # a copy whose check a caller rewrote since its completion, over a module set: the fixup's rebuild carries that
            # check as the relation below carries it
            s =
              if
                isList (x.getSubModules or null) && rewritesCheck x && !(departsOnlyOutside { check = null; } x)
              then
                s0 // { inherit (rebuildClosed.own x s0) substSubModules; }
              else
                s0;
            s0 =
              x
              // {
                # a record that carries a role publishes the one-definition projection for a FOREIGN reader; where its own
                # check is its witness the projection is its witness too, so gen's readers fold it unrewritten and judge its
                # `verify` on the merged value; an override keeps its stale witness and is read per definition by its own
                # check (`__verifyProjection`)
                ${if replacesVerify x then "check" else null} =
                  if x ? carries then
                    projection
                  else
                    witnessRecord dom
                    // {
                      isV2MergeCoherent = true;
                    };
                ${if replacesVerify x && x ? carries && own == x._checkWitness then "_checkWitness" else null} =
                  projection;
                # gen's placement of the `verify` for a reader that folds through the protocol: on the merged value, a base
                # `v2` merge keeping its protocol with the `verify` on its `headError`, and stating the copy's own check
                # there first
                ${if replacesVerify x && x ? carries then "merge" else null} =
                  rebuildClosed.verifiedMerge x.verify
                    (if base ? v2 then rebuildClosed.verifiedMerge.lifted own base else base);
                # its completion's foreign relation, met with this record, as `meetOf`'s published rewrite
                # answers: a foreign engine asking this record's `typeMerge` keeps its check; a completion
                # stating none (gen-types' own records) gets none
                ${if x ? typeMerge then "typeMerge" else null} =
                  f:
                  let
                    r = x.typeMerge f;
                  in
                  if r == null then
                    null
                  # a module set's join is rebuilt again by the fixup, so the join carries the verify on its merged value
                  else if replacesVerify x && x ? carries && isList (x.getSubModules or null) then
                    rebuildClosed.rebuilt x.verify (metWith.core false r [ s ])
                  else
                    metWith.core false r [ s ];
                # the functor names this copy as the declaration (`__declared`) beside its completion's `type`: nixpkgs hands
                # a redeclaration's relation only the partner's functor; `type` stays the completion
                ${if x ? functor then "functor" else null} = x.functor // {
                  __declared = s;
                };
              }
              // (if replacesVerify x && x ? carries then rebuildClosed.carried x.verify x else { });
          in
          s;
    in
    carriedCopy;
  # The fields the import door's admission does not compare for a stamped `t` (`carriedCopy`): the carrier's
  # tolerated ones; the identity class, whose WHNF reads the members (`__okAt`), and a copy departing there
  # keeps its stale stamp on either outcome, so every identity reader (`idOf`, `typeEq`) refuses it by name;
  # the outputs of a record's own evaluation (`ownEvaluation`), on a record that evaluates its own roles
  # (`evaluatesOwnRoles` of its completion, as `departsOnlyOutside` scopes them), which inside a registry knot
  # evaluate the knot, while on any other record they are compared, so a verify copy forging one is imported;
  # and gen-types' two name fields (`__name` is its renderer's base, `__nameWithin` the renderer), each of
  # which reads the members, which for a self-referential type is the door's own result.
  doorUnread =
    t:
    carrierTolerated
    ++ deriveClasses.identity
    ++ (if evaluatesOwnRoles (t.__typeSelf null) then ownEvaluation else [ ])
    ++ [
      "__name"
      "__nameWithin"
    ]
    ++ (if (t.merge or null) ? __verifiedMerge then [ "merge" ] else [ ])
    # and a door projection's witness is the door's, re-derived by the next door
    ++ (if (t.check or null) ? __verifyProjection then [ "_checkWitness" ] else [ ]);
  # A copy's declared domain, as the engine reads one declaration alone (`meetOf`'s `dom`): its `verify`
  # alone where its `check` is still its completion's witness, and both where it rewrote its `check`.
  copyDomain =
    x:
    if x ? _checkWitness && x.check == x._checkWitness then
      (v: x.verify v == null)
    else
      (v: x.check v && x.verify v == null);
  # `t` departs from the record its constructor completed only at fields `reads` does not hold, decided by one
  # comparison of the two records' projections onto `reads` so only those cells are forced (`stampHoldsOver`),
  # and never at a field that is an output of the completion's own evaluation (`ownEvaluation`). Whether a
  # record evaluates its own roles is read off the completion, which a `//` copy cannot change; `false` for a
  # record whose completion witness is not a function.
  departsOnlyOutside =
    let
      # whether `t` agrees with its completion at the fields `reads` holds, and nowhere else: ONE `stampOk` over
      # the two projections, each carrying one shared completion witness, so only the domain's cells are forced
      # and a field present on one side only changes the projection's name set
      stampHoldsOver =
        reads: t:
        !(isAttrs t && t ? __typeSelf)
        || (
          isFunction t.__typeSelf
          && (
            let
              f = _: builtins.intersectAttrs reads (t.__typeSelf null) // { __typeSelf = f; };
            in
            stampOk (builtins.intersectAttrs reads t // { __typeSelf = f; })
          )
        );
      departsOnlyOutside =
        reads: t:
        stampHoldsOver (
          if evaluatesOwnRoles (t.__typeSelf null) then builtins.removeAttrs reads ownEvaluation else reads
        ) t;
    in
    departsOnlyOutside;
  # THE PUBLISHED `defineType` DOOR: a caller's record keeps the witnesses it arrived with,
  # as the raw record holds them. A record whose stamp holds, or that departs from its completion only
  # at metadata, is re-tied; any other copy keeps its stale stamp (`__staleStamp`, read by the export),
  # so `idOf` and `typeEq` refuse it by name as they refuse the raw copy, and it keeps its mark, so a
  # join reads its parameters as it reads the raw copy's. Decided lazily: only a read of `__typeSelf`
  # asks the stamp.
  keepStamp =
    t:
    # a record completed under a row and still the record it completed is the door's to return as it is
    # (`types.nix` `defineType`); the row pre-filter keeps the stamp unasked on every other record. The
    # stamp slot is tested for presence only: forcing it forces the record's mint (the export decides
    # it against `copyMint`), which gen-aspects' per-instance `//` copies never pay for otherwise
    if !(isAttrs t && t ? __typeSelf) || completedUnderRow t then
      t
    else
      let
        # a record completed under a row is returned as it is, so every field it publishes survives the
        # door, and the door reads there what the import door reads
        stale =
          builtins.isFunction t.__typeSelf
          && !(departsOnlyOutside (
            if rowFunctorNames ? ${(t.functor or { }).name or ""} then importReads else completionReads
          ) t);
        # a copy the door keeps as its completion is re-tied here, so a row's completion still returns it
        # as it is (`completedUnderRow`) and keeps the row
        s = t // {
          __typeSelf = if stale then t.__typeSelf else (_: s);
          ${if types ? typeWitness then "__witness" else null} = types.typeWitness;
          __stampReads = stampReads;
          __staleStamp = stale;
        };
      in
      s;
  importType =
    t:
    let
      answer = importType0 t;
    in
    if answer ? imported then answer // { imported = restamp t answer.imported; } else answer;
  importType0 =
    t:
    let
      read = readRoles t;
      roles = read.roles;
      # A record whose `nestedTypes` is its own evaluation's output keeps its unroled keys UNFORCED:
      # the emptiness test would be that evaluation (`evaluatesOwnRoles`).
      unroled =
        if !(evaluatesOwnRoles t) && { } == (t.nestedTypes or { }) then { } else unroledNested t read;
    in
    if !(isAttrs t) then
      {
        refused = "gen-merge: cannot import an option type from a ${builtins.typeOf t}; the boundary translates records, not values";
      }
    else if !(t ? name) && !(t ? verify) && all (f: !(t ? ${f})) exportFields then
      {
        refused = "gen-merge: cannot import `${concatStringsSep ", " (attrNames t)}' as an option type; it answers neither this library's vocabulary nor any field of the foreign protocol";
      }
    else if declaresNestingMarkerRefusal t != null then
      { refused = declaresNestingMarkerRefusal t; }
    # A record crossing WHOLE is homed as a record bound to a position is:
    # one of the six stock containers is gen's own container, and a record declaring a gen nesting
    # element that is none of them is refused at construction, since `mkOptionType` is this door.
    #
    # ★ ONLY WHERE IT MAY NEST (`canNest`) OR HOLDS AN OWED COPY (`owedCopyAt`), which is what
    # re-homing buys: a tree to thread to, or a fold that reads the copy's `verify` (`homedAt`'s own
    # test). A stock container over no nesting element and no owed copy keeps its own fold, and with it
    # any override its author stated, since the stated price of re-homing buys nothing there
    # (*defaulted, reversible*).
    #
    # A record that is ITSELF a nesting type declares nothing by crossing: it is a record copy, whose
    # fold this import replaces with the copied exported one — the stated price (gen-schema's
    # `refined` over a `submodule`), not a declaration.
    # A nesting record whose check a wrapper rewrote (`addCheck`, `// { check }`) is none of that: it
    # is gen-merge's own completed record, its fold is its threaded sibling and the rewritten check
    # rides on it, so it crosses as itself (arm below), as `types.defineType` returns it.
    # The arm's guard asks the has-attr tests first, so an import without the completion stamp pays
    # no call on this path (the hub perf-bench's ratchets are exact).
    else if
      !(isNesting t)
      && statesWrapped t
      && importedRehomeAt "mkOptionType" null t != null
      && (canNest t || prelude.any owedCopyAt (declaredWrapped t))
    then
      (
        let
          rehomed = homedAt "mkOptionType" null t;
        in
        {
          imported = rehomed;
          inherit rehomed;
        }
      )
    # A record gen-merge itself COMPLETED (it states `carries` and holds the completion stamp) is already
    # in this door's image, so where it may nest it crosses AS ITSELF, re-tied by the import's own
    # identity rule (`restamp`), as a position binds it: an intact completion keeps its mint, and a copy
    # keeps the identity the import gives the same copy of a container that does not nest. It is asked
    # gen's own dispatch predicate (`canNest`, `true` at the fuel's exhaustion, so a cyclic container
    # crosses), never the foreign walk, whose by-name refusals below the top it does not read: an element
    # marked `declaresNesting = true` is served as the position serves it, and an element that only
    # offers a nesting type is refused by the engine where it is bound, with the walk's own text. A record
    # without the stamp asks this door to complete it (gen-schema's `refined` strips it), and keeps the
    # import refusal.
    else if
      !(isNesting t)
      && statesWrapped t
      && (if t ? carries && t ? __typeSelf then canNest t else declaresNestingAt "mkOptionType" null t)
    then
      (
        if t ? carries && t ? __typeSelf then
          (
            let
              # the caller's record as itself, its check stated where nixpkgs' fold reads it
              rehomed = restamp t (
                t
                // {
                  merge = if isV2 t then rebuildClosed.verifiedMerge.lifted t.check t.merge else t.merge;
                }
              );
            in
            {
              imported = rehomed;
              inherit rehomed;
            }
          )
        else
          { refused = nestingImportRefusal "mkOptionType" null t; }
      )
    else if t ? carries && t ? __typeSelf && isNesting t && rewritesCheck t then
      (
        let
          # the caller's record as itself, its check stated where nixpkgs' fold reads it
          rehomed = restamp t (
            t
            // {
              merge = if isV2 t then rebuildClosed.verifiedMerge.lifted t.check t.merge else t.merge;
            }
          );
        in
        {
          imported = rehomed;
          inherit rehomed;
        }
      )
    # `carrierRefusal`'s own first test, read here, so a record stating no element and no module set (a
    # leaf) reaches the next arm without a call: the same answer, one frame shallower.
    else if (roles ? element || roles ? moduleSet) && carrierRefusal t roles != null then
      { refused = carrierRefusal t roles; }
    else if functorRefusal t != null then
      { refused = functorRefusal t; }
    else if relationRefusal t != null then
      { refused = relationRefusal t; }
    else if relationOwedRefusal t roles != null then
      { refused = relationOwedRefusal t roles; }
    # Not asked of a record whose `nestedTypes` is its own evaluation's output: its one role is the
    # module set, which spells no nested key, so no unroled key can collide, and asking would force it.
    else if !(evaluatesOwnRoles t) && unroledCollisionRefusal t roles unroled != null then
      { refused = unroledCollisionRefusal t roles unroled; }
    else
      {
        imported =
          let
            name = t.name or "raw";
            fold = importedFold t;
            # Where the fold is CHECKED, the unchecked one it guards rides ON it, for the one site that
            # merges without checking (the freeformType); a caller replacing `mergeDefs` whole replaces
            # both at once, as with `mergeDefs.reported`.
            # A gen record whose `check` a wrapper rewrote crosses with that check as its checked fold
            # (`checkedFold`), never stripped with the protocol's names.
            checked =
              isV2 t
              || checksDefs t
              || rewritesCheck t
              # `importedFold`'s stated-fold test, restated inline for cost
              || t ? verify && t ? merge && t ? __typeSelf && !(t ? typeMergeRel) && !(isV2 t);
            admits = importedAdmits t;
            deprecated = importedDeprecation t;
          in
          # WHAT THE FOREIGN PROTOCOL DID NOT SAY SURVIVES UNTOUCHED. Only the protocol's own names
          # are consumed here; a descriptor's other fields are the author's and are none of this
          # boundary's business, so they cross unread rather than being enumerated and lost.
          builtins.removeAttrs t (
            exportFields
            ++ [
              "_protoLeafMerge"
              "_checkWitness"
              "_substSubModulesWitness"
            ]
          )
          // {
            inherit name;
            whenEmpty = importedEmpty t;
            # ★ A MODULE SET THAT CROSSED THIS DOOR IS MOUNTED, NOT FOLDED. Its author
            # stated the fold and the rebuild apart, so the rebuild's merge is not this record's by
            # construction, as it is for every constructor this library ships. `mount` marks the record
            # for gen's root fix-up (`homedRootAt`), which mounts its rebuild as `fixupOptionType` mounts
            # `substSubModules`, with the record's own `check` riding on it (`mountOf`); the published
            # `substSubModules` stays the author's. Only its presence is read, and the class is re-tested
            # where it is read (`crossedRoot`). An ad-hoc `check` over a record stating no module set keeps
            # `adHocFold`. A record stating
            # `verify` is marked too and never mounted while it states it (`crossedRoot`, `homedRootAt`):
            # its refinement is its own fold's, which a rebuild would drop, and a copy that drops the
            # `verify` is mounted as nixpkgs mounts the same copy. Presence first, so a record outside
            # the class pays no application.
            substructure =
              if
                (t.substructure.modules or t.getSubModules or null) != null
                && isList (t.substructure.modules or t.getSubModules)
                && !(adHocChecked t)
              then
                importedOwnSubstructure t // { mount = true; }
              else
                importedOwnSubstructure t;
          }
          // (if t ? verify then { inherit (t) verify; } else { })
          // (
            if admits == null || t ? verify && (!(t ? check) || t ? _checkWitness || t ? __typeSelf) then
              { }
            else
              { inherit admits; }
          )
          // (
            if fold == null then
              { }
            else if checked then
              {
                mergeDefs = {
                  __functor = _: fold;
                  unchecked = importedRawFold t;
                }
                # the fold this import builds over `t`'s check is completed by the door that completes the import
                # (`modules.nix` `readsMintedNode`), which ties the record it completes here and nowhere else: a
                # fold that already names its completion, or names none, was taken by `//`
                // (if t ? split || t ? choose then { } else { completed = null; });
              }
            else
              { mergeDefs = fold; }
          )
          // (if deprecated == null then { } else { inherit deprecated; })
          // (if t ? description then { inherit (t) description; } else { })
          # A stated class travels with its phrase, under gen's name for it (`phraseOf`).
          // (if t ? descriptionClass then { phraseClass = t.descriptionClass; } else { })
          // (if roles == { } then { } else { carries = roles; })
          # What `nestedTypes` states beyond the roles crosses VERBATIM and is re-published at export,
          # as a nixpkgs type keeps it. It names no gen role, so nothing on this side reads it.
          // (
            if !(evaluatesOwnRoles t) && attrNames unroled == [ ] then { } else { unroledNested = unroled; }
          )
          # ★★ THE AUTHOR'S RELATION IS RETAINED UNDER A GEN NAME, NOT UNDER THE PROTOCOL'S. What the
          # author stated about how this type merges is not the protocol's to take back — stripped
          # with the rest, the record has no relation and the vocabulary supplies its nullary one,
          # which is strictly more permissive than what was written. But retaining it under
          # `functor'/`typeMerge' would leave the export half reading a gen field of a DERIVED
          # FIELD'S OWN NAME, which is the one thing C-2 says the boundary never does. Retained under
          # a gen name, the export derives from a differently-named datum like every other field, and
          # PRESENCE OF THIS FIELD is what says the relation came from an author across the boundary —
          # structural provenance rather than a naming coincidence (ADR-0034's shape, at the boundary
          # instead of the mint). The two members travel as ONE datum because a record carrying one
          # without the other is a state that cannot occur.
          // (
            if statesRelation t then
              {
                typeMergeRel = foreignRel t;
                retainedRelation = {
                  # Verbatim, and its NAME governs: what the author called this type is the merge
                  # identity the foreign engine keys on.
                  inherit (t) functor;
                  # Theirs where they derived one, the protocol's own default over their `functor'
                  # where they did not — resolved HERE, so nothing downstream re-asks the question.
                  typeMerge = callerTypeMerge t;
                };
              }
            else
              { }
          );
      };

  # ── THE EXPORT ENVIRONMENT ──────────────────────────────────────────────────────────────────────

  # The fold a type with none of its own publishes outward: one definition wins, or all definitions
  # agree, or the conflict is named. It is the foreign protocol's `mergeEqualOption` and it is
  # byte-identical to the engine's own leaf fold on the same definitions, which is what lets a type
  # carrying no fold cross without acquiring behaviour it did not have.
  leafFold =
    loc: defs:
    if defs == [ ] then
      throw "gen-merge: the option `${showOption loc}' has no definitions"
    else if length defs == 1 then
      (head defs).value
    else
      let
        first = (head defs).value;
      in
      # the quotient rule's string arm, as `modules.nix` `mergeLeaf` states it (its values read once,
      # on the string path only)
      if all (d: d.value == first) defs then
        (
          if builtins.isString first then
            let
              vs = builtins.catAttrs "value" defs;
            in
            if builtins.any builtins.hasContext vs then
              let
                union = builtins.concatStringsSep "" (map (builtins.substring 0 0) vs);
              in
              if builtins.getContext union == builtins.getContext first then first else first + union
            else
              first
          else
            first
        )
      else
        throw (showConflict loc defs);

  # An authored leaf fold judges its inputs before invocation; only a replaced verify judges its output.
  statedLeafFold =
    t: loc: defs:
    let
      errors = filter (e: e != null) (
        map (
          d:
          if t ? verify then
            t.verify d.value
          else if t.check d.value then
            null
          else
            "check failed"
        ) defs
      );
      value =
        if isV2 t then
          let
            result = v2Result (t.merge.v2 { inherit loc defs; });
          in
          if result.headError != null then refuse result.headError else result.value
        else
          t.merge loc defs;
      verdict = if replacesVerify t then t.verify value else null;
      refuse =
        e:
        throw "gen-merge: a definition for option `${showOption loc}' is not of the expected type: ${e.message or e}";
    in
    if errors != [ ] then
      refuse (head errors)
    else if verdict != null then
      refuse verdict
    else
      value;

  # Singleton lists use slot identity in equality while a rebound slot can fall through to comparison.
  savedMerge = { merge, ... }: [ merge ];
  # does a union's role hold a gen member with a saved slot?
  holdsSlot =
    { alternatives, ... }:
    elemAt alternatives 0 ? _mergeWitness || elemAt alternatives 1 ? _mergeWitness;
  declaredFold =
    # Bind the slot at the call so the comparison can reuse the exported value.
    t@{ merge, ... }:
    if
      builtins.isList (t._protoLeafMerge or false)
      && !(t ? __meetJoin)
      && (!(t ? check) || (t.check == t._checkWitness && (t ? verify || !(t ? split || t ? choose))))
    then
      if [ merge ] == t._protoLeafMerge then null else false
    else
      importedFold t;

  # A CONTAINER OR A UNION WHOSE AUTHOR REPLACED `merge` (`t // { merge = ...; }`) FOLDS BY THAT MERGE, as nixpkgs
  # folds it. A reader asks first, inline for cost, whether the slot is still the one saved at the export
  # (`_mergeWitness`), which allocates no thunk and compares no two functions, and where it is not folds by what
  # `standing` answers: the author's operation, or the record as its constructors built it. WHERE AN AUTHOR'S MERGE IS
  # NOT RUN, NO REPLACED MERGE BELOW IT RUNS: the constructor's fold was never written to hold one's answer.
  # Does a reader fold `t`, which holds a saved slot, by what `standing` answers? Three hot readers restate it inline
  # (`modules.nix` `ownFold`, `threadedWith` and the option's own fold). A union's `merge` is a set, whose slots compare as they are; a
  # container's is a function, compared as the one element of a list.
  reread =
    t:
    if t._mergeWitness == [ ] then
      (t._asBuilt or true) != null
    else if t ? mergeDefs.headJudge then
      t.merge != t._mergeWitness
    else
      ({ merge, ... }: [ merge ] != t._mergeWitness) t;
  standing =
    t:
    if t._mergeWitness != [ ] && authored t then
      builtins.removeAttrs t [
        "_mergeWitness"
        "_asBuilt"
      ]
      // {
        mergeDefs = {
          # a property that the passes left inside another's content is the constructor's to answer for: the base merge an
          # author calls would discharge it a second time
          __functor =
            _: loc: defs:
            if
              prelude.any (
                d:
                builtins.elem (d.value._type or null) [
                  "if"
                  "merge"
                  "order"
                  "override"
                ]
              ) defs
              || constructors.union.refusesPast loc defs t
            then
              (constructed t).mergeDefs loc defs
            else
              authoredFold t loc defs;
          inherit (t.mergeDefs) completed;
        };
      }
    else if (t._asBuilt or true) != null then
      constructed t
    else
      t;
  # Not the author's: a record stating a module set, which nixpkgs rebuilds without the override; a merge this library
  # wrapped (`__verifiedMerge`); a rewritten `check`, whose own arm folds it; a v2 merge on `unique`, which nixpkgs
  # refuses as incoherent; a fold edited beside it (`mergeDefs`), which is authoritative; and a record one of whose members owes a `verify`. A walk that throws counts as owing.
  authored =
    t:
    (t.check or null) == (t._checkWitness or false)
    && !(t.merge ? __verifiedMerge)
    && !(t.merge ? v2 && (t.mergeDefs.container or null) == "unique")
    && t.mergeDefs == (t.mergeDefs.completed.mergeDefs or null)
    && (builtins.tryEval ((t.getSubModules or null) == null && !(membersOwe t))).value;
  # May a member below `t` refuse a value by a `verify` its author stated (`replacesVerify`)? No merge but gen's asks
  # it: an author's merge handed the raw definitions may return one the member refuses, and a refusal laid on the
  # definitions beforehand reaches the siblings, because a container reads each to know its keys. A record stating a
  # module set may hold one at any option of it, and answers yes; so does a walk out of fuel, so a type that closes on
  # itself ends at its first path.
  membersOwe =
    let
      go =
        fuel: m:
        isAttrs m
        && (
          if (m._type or null) == "option" then
            go fuel (m.type or null)
          else
            fuel <= 0
            || isNesting m
            || (m.getSubModules or null) != null
            || replacesVerify m
            # and one whose merge is not run may not be dropped by one that is
            || m ? _mergeWitness && m.merge ? v2 && (m.mergeDefs.container or null) == "unique"
            || prelude.any (go (fuel - 1)) (declaredWrapped m)
        );
    in
    t: prelude.any (go importedTypeWalkFuel) (declaredWrapped t);
  # A v2 merge answers head and value in one call. Over
  # a constructor that publishes no head (a list, an attribute set) the author had none to hand on, so there, and for
  # any other merge, each definition passes the check first.
  authoredFold =
    t:
    if isV2 t && t ? mergeDefs.headJudge then
      v2Fold t
    else
      checkedFold t (if isV2 t then v2Fold t else t.merge);
  # What `t`'s constructor builds over its members with every merge an author replaced below it put back, or `null` where
  # none was replaced. The export keeps the answer (`_asBuilt`), so a type is walked once however often it is folded, and
  # a type that closes on itself meets its own answer there. A slot this file did not write is an author's and is not
  # read: nixpkgs' rebuild of a type declared again reads none. An ordinary type is read whole by a walk that allocates no
  # thunk. One deeper than `importedTypeWalkFuel`, or that closes on itself, is read level by level, each record once; past
  # 256 records the merges below are put back unasked, which is the same value for more work. A record that `homedAt` wrote
  # is not read past: each level of a nixpkgs type is re-homed in its turn and asks of its own members there, where a walk
  # from above would home element after element of a self-referential type.
  asBuilt =
    let
      own = m: m._mergeWitness != [ ] && reread m;
      # a walk that ends at its first path: `false` where it read the whole type and found nothing, which is every
      # ordinary type's answer, and `true` where it found a merge or ran out of depth
      some =
        fuel:
        let
          next = some (fuel - 1);
          visit =
            if fuel <= 0 then
              (_: true)
            else
              m:
              isAttrs m
              && m ? _mergeWitness
              && !(m ? homedTypeAnswers)
              && (
                m._mergeWitness != [ ]
                && (
                  if m ? mergeDefs.headJudge then
                    m.merge != m._mergeWitness
                  else
                    ({ merge, ... }: [ merge ] != m._mergeWitness) m
                )
                || next m
              );
        in
        { carries, ... }:
        if carries ? element then
          ({ element, ... }: visit element) carries
        else
          builtins.any visit (carries.alternatives or [ ]);
      deep = some importedTypeWalkFuel;
      # asked only then, level by level. A record is known by the slot saved at its export, so a type that closes on
      # itself ends where it meets a slot again; a type declared again saved none, and ends by the count
      found =
        seen: level:
        builtins.any own level
        || length seen >= 256
        || (
          let
            new =
              builtins.foldl'
                (
                  acc: m:
                  if m._mergeWitness != [ ] && builtins.elem m._mergeWitness acc.seen then
                    acc
                  else
                    {
                      seen = acc.seen ++ [ m._mergeWitness ];
                      level = acc.level ++ [ m ];
                    }
                )
                {
                  inherit seen;
                  level = [ ];
                }
                level;
          in
          new.level != [ ] && found new.seen (builtins.concatMap below new.level)
        );
      below =
        { carries, ... }:
        filter (m: isAttrs m && m ? _mergeWitness && !(m ? homedTypeAnswers)) (
          carries.alternatives or [ carries.element or null ]
        );
    in
    t:
    # a slot that throws is an author's
    if t ? recarry && !(builtins.tryEval (!(deep t && found [ ] (below t)))).value then
      t.recarry (
        builtins.mapAttrs (_: c: if isList c then map constructed c else constructed c) t.carries
      )
    else
      null;
  # A gen container or union folded by its constructor alone: no slot for a reader to ask again, and where a merge below
  # it was replaced, the parts its constructor built without it. A record whose fold was edited keeps its edit.
  constructed =
    t:
    if !(isAttrs t && t ? _mergeWitness) then
      t
    else
      builtins.removeAttrs t [
        "_mergeWitness"
        "_asBuilt"
      ]
      // (
        if (t._asBuilt or null) == null || t.mergeDefs != (t.mergeDefs.completed.mergeDefs or null) then
          { }
        else
          builtins.intersectAttrs {
            mergeDefs = null;
            carries = null;
            split = null;
            choose = null;
            nestedTypes = null;
            functor = null;
            substructure = null;
          } t._asBuilt
      );
  # The record a freeform site folds by. nixpkgs hands a freeform merge one definition for each key, and gen's site one
  # for each module, so an author's merge that would receive those is not run: the type's own, and below a union, a
  # nullable or a `unique`, whose members fold the same definitions, its members'.
  perModule =
    t:
    if
      t ? _mergeWitness
      && (
        reread t
        ||
          (t.mergeDefs.container or null) != "attrsOf"
          && (t.mergeDefs.container or null) != "lazyAttrsOf"
          && (t._asBuilt or null) != null
      )
    then
      constructed t
    else
      t;
  # A record whose AUTHOR states the v2 head: a union's or a nullable's own is the slot saved, and a container's own
  # merge states none.
  judgesItself =
    t:
    t ? _mergeWitness
    && t._mergeWitness != [ ]
    && (if t ? mergeDefs.headJudge then reread t else t.merge ? v2)
    && authored t;

  # isOptionType — the DUAL of the `_type = "option-type"` stamp `exportType` applies below, asked
  # here rather than spelled at the asking site. The engine needs it at the declaration boundary,
  # where a bare type standing in an option-DECLARATION position is a caller mistake to be refused by
  # name rather than recursed into (`declPlaneMisuseTag`, ./modules.nix). The tag is a FOREIGN
  # CONSTANT with no counterpart on gen's side, so it is uttered in this unit and nowhere else —
  # `ci/tests/interface.nix`'s `test-the-option-type-tag-is-uttered-in-exactly-one-unit` asserts the
  # exact file list, and a second file naming the literal fails it by name.
  isOptionType = v: isAttrs v && (v._type or null) == "option-type";

  # typeDefect — why a value standing where a TYPE is demanded is not one, or `null` when it is.
  # The engine asks it only where it folds a value against the type and nothing answered the
  # question already: a fold of its own, a `verify`, or no type at all (`./modules.nix`
  # `mergeOptionWith`, the freeform fold, and `mergeDefsWith`, where a container demands its
  # element). It judges one level deep and never walks, so a
  # namespace such as `refinements` is refused as the value it is rather than entered.
  #
  # The last arm is `importType`'s second refusal read positively, WIDENED by the fold's own
  # dispatch fields: that predicate was written for foreign records at the import boundary, and the
  # fold also sees native ones — `mkType { mergeDefs = …; }` answers by its fold alone, and
  # `mkType { }` carries only the relation `mkTypeWith` stamps. `importType` keeps its own.
  typeDefect =
    t:
    if isFunction t then
      "is a function, not a type (a type constructor must be applied)"
    else if !(isAttrs t) then
      "is a value of type `${builtins.typeOf t}', not a type"
    else if t ? _type && !(isOptionType t) then
      "is a tagged `${toString t._type}' value, not a type"
    else if
      !(t ? verify || t ? mergeDefs || t ? typeMergeRel || builtins.any (f: t ? ${f}) exportFields)
    then
      "answers neither this library's type vocabulary nor any field of the foreign protocol"
    else
      null;

  # ── THE FREEFORM DATUM, CROSSED ─────────────────────────
  # A nesting type states its resolved freeform type as `unroledNested.freeformType` (the tree reads
  # its own evaluation's, `submodule` its base evaluation's, as nixpkgs' `submoduleWith` reads
  # `base`'s). nixpkgs derives two more fields from it, and so does the export, in nixpkgs' words:
  # the description "open <name> of <phrase>" (`phraseOfWithin`'s freeform arm), the phrase
  # parenthesised unless its class is `noun` or `composite`, and `_freeformOptions` beside the
  # declared sub-options. Both are read only when
  # the field is, and an argument is evaluated only when read, so a type that is never described
  # abroad never resolves its freeform type here.
  # A nesting type states its documentation evaluation's apart (`substructure.freeformType`): nixpkgs' docs
  # reads go through that evaluation's refusal, `nestedTypes` through the base's.
  freeformOf =
    t:
    if t ? substructure.freeformType then
      t.substructure.freeformType
    else
      (t.unroledNested or { }).freeformType or null;

  # ── THE DOCS PHRASE ──────────────────────────────────
  # A member's phrase within budget `b`: a gen export's own renderer, else its stated fields (cost 0).
  phraseOfMember =
    b: e:
    if isAttrs e && isFunction (e.__phraseWithin or null) then
      e.__phraseWithin b
    else
      phraseOfWithin b e;
  # What a derivation keeps of its base's phrase: both halves, as nixpkgs' `base // { … }` keeps them.
  carriedPhrase =
    t:
    let
      p = statedPhrase t;
    in
    {
      description = p.text;
      phraseClass = p.class;
    };
  statedPhrase = t: {
    text = t.description;
    class = if isOptionType t then t.descriptionClass or null else t.phraseClass or null;
  };
  phraseOf =
    let
      # nixpkgs describes a type by a phrase and a class saying where the phrase needs parentheses, and
      # a container composes its element's phrase through `optionDescriptionPhrase`. The export derives
      # the pair here, once, from what the record says about itself: a stated phrase crosses verbatim
      # with its class (nixpkgs' `mkOptionType` defaults neither beyond `description ? name`), a
      # freeform nesting type reads "open …", a container composes its carried element's phrase, and a
      # nullary type answers from the vocabulary's own word for itself. Elements are read through the
      # same function, so a foreign element answers by its own fields and a gen one by this.
      #
      # ★★ THE PHRASE IS RENDERED WITHIN A NODE BUDGET HANDED DOWN IN PREORDER, because a type can hold
      # itself (`let v = nullOr (oneOf [ str (attrsOf v) (listOf v) ]); in v`). Its phrase then denotes
      # an infinite tree, and a phrase built by reading the members' `description` needs its own value:
      # an uncatchable black hole on every foreign read of it, a refusal's text included. So a member
      # of a gen container is read through its own renderer (`__phraseWithin`) and never through its
      # `description`, which is gen-types' `__nameWithin` and this file's `importedTypeWalkFuel` again:
      # Nix has no observation that two visited nodes are one, so the walk is bounded by count.
      #
      # ★ THE ACCOUNTING IS COMPOSING NODES, NOT BYTES. Every container, union or freeform nest whose
      # phrase composes a member costs one unit, and the units are threaded through the siblings
      # (`left`), so the budget bounds the whole tree rather than its depth. A derivation stating no
      # phrase (`types.deriveType`) costs one unit too: it is described by re-entering the renderer on
      # the base it reads (`__derivation.read`), which is a descent. A leaf's text, a stated
      # description and a foreign member's own fields cost nothing: they are finite data, never a
      # descent, so they are never what diverges. Termination: each composing call, the freeform nest's
      # included, is handed `b - 1` or less, and the budget-spent arm stops every one of them at `b <= 0`.
      #
      # ★ THE CEILING, STATED: a phrase composing more than `phraseBudget` nodes elides its remaining
      # members to `…` (class `noun`, so no parentheses). nixpkgs never elides, so that is a departure,
      # and it is placed past every real shape measured: the deepest composed phrase in nixpkgs' NixOS
      # option tree composes 35 nodes, and no type in the gen roster or the gen-demo corpus composes more
      # than 3. Below the ceiling the phrase is
      # byte-identical to nixpkgs', whatever its length: a 20 KB enum costs one leaf.
      #
      # ★ THE PRICE IS PER LAP. On a cyclic type every lap re-emits its leaves at no cost, so the elided
      # phrase is bounded by `phraseBudget` times the widest text one lap emits, not by a byte figure:
      # 1 473 B for `v` above, 1 850 177 B for a cycle carrying a 1 500-member enum (whose refusal still
      # terminates and is still caught, at about 444 MB RSS). No byte cap is placed on it: one would
      # have to stay above the widest single leaf to keep parity, and it bounds no descent.
      phraseBudget = 128;
      phraseOf = t: builtins.removeAttrs (phraseOfWithin phraseBudget t) [ "left" ];
    in
    phraseOf;
  phraseOfWithin =
    let
      elided = {
        text = "…";
        class = "noun";
        left = 0;
      };
      memberWithin =
        classes: b: e:
        let
          p = phraseOfMember b e;
        in
        {
          text = if builtins.elem p.class classes then p.text else "(${p.text})";
          inherit (p) left;
        };
      noun = text: {
        inherit text;
        class = "noun";
      };
      payloadPhrase =
        let
          # The leaf vocabulary's nouns, keyed by its CONSTRUCTION (`payloadOf`'s `prim` coordinate), never
          # by name: a caller's `typedef { } "int"` is sealed, reads no payload, and is described by its name.
          primPhrase = {
            int = noun "signed integer";
            string = noun "string";
            bool = noun "boolean";
            float = noun "floating point number";
            number = {
              text = "signed integer or floating point number";
              class = "conjunction";
            };
            path = noun "absolute path";
            # The vocabulary's own leaves with no nixpkgs namesake, in the same register.
            any = noun "any value";
            list = noun "list";
            function = noun "function";
            derivation = noun "derivation";
            null = noun "null";
            never = noun "impossible (no value)";
            # nixpkgs' `pathWith { }`, whose description is the bare noun.
            pathLike = noun "path";
          };
          showEnumMember =
            v:
            if builtins.isString v then
              "\"${v}\""
            else if builtins.isInt v then
              toString v
            else if builtins.isBool v then
              (if v then "true" else "false")
            else
              "<${builtins.typeOf v}>";
          payloadPhrase =
            t:
            let
              r = builtins.tryEval (
                if types ? payloadOf then
                  let
                    p = types.payloadOf t;
                  in
                  builtins.deepSeq p (if isAttrs p && p ? ctor && p ? args then p else null)
                else
                  null
              );
              p = if r.success then r.value else null;
              elems = if p != null && isAttrs p.args then p.args.elems or null else null;
            in
            if p == null then
              null
            else if p.ctor == "prim" && builtins.isString p.args && primPhrase ? ${p.args} then
              primPhrase.${p.args}
            else if p.ctor == "enum" && isList elems then
              if elems == [ ] then
                noun "impossible (empty enum)"
              else if length elems == 1 then
                noun "value ${showEnumMember (head elems)} (singular enum)"
              else
                {
                  text = "one of ${concatStringsSep ", " (map showEnumMember elems)}";
                  class = "conjunction";
                }
            else
              null;
        in
        payloadPhrase;
      phraseOfWithin =
        b: t:
        let
          name = t.name or "raw";
          ff = freeformOf t;
          carried = t.carries or { };
          el = carried.element or null;
          alts = carried.alternatives or null;
          # a phrase that spends nothing
          flat = p: p // { left = b; };
          # one composing node: costs a unit, then its members share what is left
          over =
            class: prefix: classes: e:
            let
              m = memberWithin classes (b - 1) e;
            in
            {
              inherit class;
              text = prefix + m.text;
              inherit (m) left;
            };
          leaf = payloadPhrase t;
        in
        if !(isAttrs t) then
          flat {
            text = nameOf t;
            class = null;
          }
        else if t ? description then
          flat (statedPhrase t)
        # a derivation stating no phrase says its base's: one descent, so it costs a unit like any other
        else if t ? __derivation then
          if b <= 0 then elided else phraseOfMember (b - 1) t.__derivation.read
        else if (ff != null || el != null || alts != null) && b <= 0 then
          elided
        else if ff != null then
          let
            m = memberWithin [ "noun" "composite" ] (b - 1) ff;
          in
          {
            text = "open ${name} of ${m.text}";
            class = null;
            inherit (m) left;
          }
        else if el != null && name == "listOf" then
          over "composite" "list of " [ "noun" "composite" ] el
        else if el != null && name == "attrsOf" then
          over "composite" "attribute set of " [ "noun" "composite" ] el
        else if el != null && (name == "lazyAttrsOf" || name == "partialAttrsOf") then
          over "composite" "lazy attribute set of " [ "noun" "composite" ] el
        else if el != null && name == "nullOr" then
          over "conjunction" "null or " [ "noun" "conjunction" ] el
        # a post-fold reshape adds no phrase: it reads as its element, as nixpkgs' `t // { merge = …; }` keeps `t`'s
        else if el != null && (name == "postFold" || name == "unique") then
          phraseOfMember (b - 1) el
        else if isList alts && length alts == 2 && name == "either" then
          let
            pa = phraseOfMember (b - 1) (head alts);
            ta =
              if pa.class == "nonRestrictiveClause" then
                "${pa.text},"
              else if
                builtins.elem pa.class [
                  "noun"
                  "conjunction"
                ]
              then
                pa.text
              else
                "(${pa.text})";
            mb = memberWithin (
              if pa.class == "nonRestrictiveClause" then
                [
                  "noun"
                  "conjunction"
                ]
              else
                [
                  "noun"
                  "conjunction"
                  "composite"
                ]
            ) pa.left (elemAt alts 1);
          in
          {
            class = "conjunction";
            text = "${ta} or ${mb.text}";
            inherit (mb) left;
          }
        else if leaf != null then
          flat leaf
        else if name == "raw" then
          flat (noun "raw value")
        else if name == "anything" then
          flat (noun "anything")
        else if name == "unspecified" then
          flat (noun "unspecified value")
        else if name == "optionType" then
          flat (noun "optionType")
        else if name == "deferredModule" then
          flat (noun "module")
        else if name == "attrs" then
          flat {
            text = "attribute set";
            class = null;
          }
        else
          flat {
            text = name;
            class = null;
          };
    in
    phraseOfWithin;
  freeformSubOptions =
    declares: ff: prefix:
    if ff == null then
      declares prefix
    else
      declares prefix // { _freeformOptions = ff.getSubOptions prefix; };

  # exportType — a gen type EXPRESSED in the foreign protocol.
  #
  # ── THE PARTITION, AND IT IS TOTAL OVER THE FOURTEEN ────────────────────────────────────────────
  # DERIVED (10) — a real translation from a differently-named gen datum:
  #   check <- verify | admits · merge <- mergeDefs · emptyValue <- whenEmpty ·
  #   nestedTypes <- carries | unroledNested · deprecationMessage <- deprecated ·
  #   getSubOptions / getSubModules / substSubModules <- substructure ·
  #   typeMerge + functor <- typeMergeRel | retainedRelation
  # FOREIGN CONSTANT (2) — no counterpart exists on this side, and that is the point:
  #   descriptionClass = null · _type = "option-type"
  # NAME-CARRIED (2) — carried or defaulted from the name, translating nothing:
  #   name · description
  # A field fitting none of the three is a finding, not a fourth class.
  #
  # ★ THE RESULT EXTENDS THE GEN RECORD RATHER THAN REPLACING IT, and that is forced rather than
  # convenient: the SAME value has to serve both engines — a consumer writes `types.listOf types.str`
  # from the published namespace and hands it to this library's own fold as readily as to a foreign
  # one. So what crosses is the gen record PLUS its foreign expression, and every protocol field is
  # derived here — EXCEPT the relation pair of a record that crossed STATING one, which is retained
  # under a gen name and republished. This sentence's own clause about a record that "happens to have
  # crossed before" was written when there was no such case; now there is exactly one.
  #
  # ★ A RELATION IS REQUIRED, not defaulted. A default invented at the boundary would be a merge rule
  # nobody in the vocabulary chose, answering for types whose author never said whether they merge.
  # The vocabulary states the relation, including its own default, and a record without one is
  # refused here by name.
  exportType = exportTypeWith null;
  # `row` is the `embeddings` row the type's gen-merge constructor states (`types.nix`
  # `defineEmbedded`), or `null`, which every other caller hands. With none, a completed gen-types
  # leaf handed to a published door as it is (`defineType gm.types.string`) is read off `t` itself
  # (`embedsOf`: its mint, under its stamp; `mkTypeWith` completes such a record without copying it),
  # inside the two fields that use it, so the export allocates nothing per call. A rebuilt container
  # is re-exported under its constructor's row.
  exportTypeWith =
    row: t:
    let
      # Built once by gen-types' `witnessRecord` and published twice, as `check` and as
      # `_checkWitness` (below), so a `check` a wrapper rewrote is the one slot that no longer holds
      # the witness (`rewritesCheck`). The pair is spelled here rather than taken from
      # `witnessedCheck`, whose two-field result every exported type would read or copy
      # (owner-ruled); `default.nix`'s agreement door holds this spelling to
      # its output. The record is extended by `isV2MergeCoherent`, because the export answers
      # `merge.v2` (below) and nixpkgs' `checkV2MergeCoherence` refuses a v2 type whose `check` does
      # not say it is the one its merge was built with.
      # ★ A RE-COMPLETION NEVER RE-TIES THE WITNESS OVER A CHECK IT DID NOT DERIVE: a
      # record arriving as a witnessed rewrite publishes its own `check` and its stale `_checkWitness`
      # unchanged, so every identity reader and the meet read the copy as they read the raw record.
      check =
        if t ? _checkWitness && t.check != t._checkWitness then
          t.check
        else
          witnessRecord (
            if t ? verify && t ? admits then
              (v: t.verify v == null && t.admits v)
            else if t ? verify then
              (v: t.verify v == null)
            else if t ? carries && (t.mergeDefs.container or null) == "unique" && t ? carries.element then
              if t.carries.element ? verify && !(t.carries.element ? _checkWitness) then
                t.admits
              else
                t.carries.element.check or t.admits
            else if t ? admits then
              (
                if
                  (
                    t ? mergeDefs.headJudge
                    && (t ? carries.alternatives || (t.mergeDefs.container or null) == "nullOr" && t ? carries.element)
                  )
                then
                  (
                    v:
                    (
                      x:
                      if builtins.isString x then
                        throw "gen-merge: a definition is folded through an element type that ${x}"
                      else
                        x
                    )
                      (constructors.union.checkedMembership t v)
                  )
                else
                  t.admits
              )
            else
              (_: true)
          )
          // {
            isV2MergeCoherent = true;
          };
      # The rebuild, built once by the same `witnessRecord` and published twice, as `substSubModules`
      # and as `_substSubModulesWitness`.
      rebuild = witnessRecord (
        m:
        if threadElementOf m != null then
          threadElementOf m exported
        else if (t.substructure or null) == null then
          null
        else
          t.substructure.rebuild m
      );

      # `typeMerge` and `functor` are ONE derivation from ONE gen datum. The relation is row-free —
      # it takes the other TYPE — so the outbound half recovers a type from whatever functor arrives
      # and the inbound half publishes a functor a foreign engine can recover THIS type from.
      functor =
        let
          role = if t ? carries then roleOf (nameOf t) t.carries else null;
          name = t.name or "raw";
          embeds = if row != null then row else embedsOf t;
          # Rebuild this type over a payload in the protocol's spelling — the inverse of `payload` below,
          # and the only inversion needed, because the role is fixed by the type rather than guessed.
          recarried = p: t.recarry { ${role} = p.${roleSpelling.${role}.payloadKey}; };
          extrasAgree =
            p:
            if embeds ? members then
              membersAgree (p.${roleSpelling.alternatives.payloadKey} or null
              ) embeds.params.${roleSpelling.alternatives.payloadKey}
            else
              builtins.all (k: (p.${k} or null) == embeds.params.${k}) (attrNames (embeds.params or { }));
        in
        {
          # Read by the functor alone, so it is built when the functor is: a binding beside the
          # export's other fields is a thunk on every exported type. The embedding
          # is read inside it, never as a binding of its own, for the same reason.
          payload =
            if row != null then
              embeddedPayload row role (if role == null then null else t.carries.${role})
            else if embedsOf t != null then
              embeddedPayload (embedsOf t) role (if role == null then null else t.carries.${role})
            else if role == null then
              null
            else if role == "moduleSet" then
              moduleSetPayload {
                modules = t.carries.${role};
                specialArgs = t.specialArgs or { };
                shorthandOnlyDefinesConfig = t.shorthandOnlyDefinesConfig or null;
              }
            else
              {
                ${roleSpelling.${role}.payloadKey} = t.carries.${role};
              };
          # A derivation keeps its base's `name` and is keyed on its own identity (`keyOf`).
          name =
            if t ? __derivation then
              t.__derivation.id
            else if embeds != null then
              embeds.name
            else
              name;
          # Over an embedding, a payload whose fixed parameters are not this type's is a construction
          # this type cannot be rebuilt as: refused by name, as `substructure.rebuild` refuses static
          # modules, never rebuilt at its own parameters with the caller's dropped. The refusal is
          # spelled in each arm rather than bound, so the export carries no thunk for it.
          type =
            if role == null && (embeds == null || !(embeds ? params)) then
              exported
            else if role == null then
              (
                p:
                if extrasAgree p then
                  exported
                else
                  throw "gen-merge: `${name}' cannot be rebuilt over a `${embeds.name}' payload other than its own embedding"
              )
            else if embeds == null then
              (p: exportTypeWith row (recarried p))
            else
              (
                p:
                if extrasAgree p then
                  exportTypeWith row (recarried p)
                else
                  throw "gen-merge: `${name}' cannot be rebuilt over a `${embeds.name}' payload other than its own embedding"
              );
          binOp =
            if role == null && (embeds == null || !(embeds ? params)) then
              (_a: _b: null)
            else if role == null then
              (a: b: if extrasAgree a && extrasAgree b then embeds.params else null)
            else
              (
                a: b:
                let
                  ra = recarried a;
                  rb = recarried b;
                  # the relation's entry: its pre-flight, as `lib/modules.nix` `relationMerge` states
                  answer = if importedDecidable ra && importedDecidable rb then ra.typeMergeRel rb else { };
                in
                if embeds != null && !(extrasAgree a && extrasAgree b) then
                  null
                else if !(answer ? merged) || !(answer.merged ? carries) then
                  null
                else
                  (if embeds == null then { } else embeds.params)
                  // {
                    ${roleSpelling.${role}.payloadKey} = answer.merged.carries.${role};
                  }
              );
        };

      phrase = phraseOf t;
      # the export completes the record, so it re-ties the stamp the import tied; a demoted copy keeps
      # its stale witness (`restamp`). Lazy for the reason `restamp` is, and a key of the one attrset
      # below rather than a `//` layer of its own (a null name adds no attribute).
      exported = t // {
        ${if t ? __typeSelf then "__typeSelf" else null} =
          if t.__staleStamp or false || (t.__mint or null) == copyMint then t.__typeSelf else (_: exported);
        ${if t ? __typeSelf then "__stampReads" else null} = stampReads;
        # this type's phrase within a budget, for a container reading it as a member (`phraseOfMember`)
        __phraseWithin = b: phraseOfWithin b t;
        _type = "option-type";
        descriptionClass = phrase.class;
        # a record stating its `name` keeps it, and only a nameless one is published as `raw`
        # the same slot states, of a container or a union, its fold without the merges replaced below it (`asBuilt`)
        ${
          if !(t ? name) then
            "name"
          else if t ? mergeDefs && (t ? split || t ? choose) then
            "_asBuilt"
          else
            null
        } =
          if t ? name then asBuilt t else "raw";
        # ★★ THE CALLER'S FUNCTOR IS REPUBLISHED WITH ITS NAME INTACT, AND THAT NAME GOVERNS. The
        # derivation above is what a type with no stated relation is published as; overwriting a
        # stated one with it is name-only identity re-imposed at a KEYING site with the
        # distinguishing content available (ADR-0034), and it is what makes a refinement merge with
        # the base it exists to be distinguished FROM. Preserving it fails closed instead.
        # It is read off `retainedRelation', a differently-named gen datum, exactly as every other
        # derived field is read off one — see the retention site in `importType' for why.
        # Decided by the key's presence, so the common arm states a variable; never by
        # `t ? retainedRelation.functor`, which forces an imported record's relation at construction.
        ${if t ? retainedRelation then "functor" else null} = t.retainedRelation.functor or functor;
        ${if t ? retainedRelation then null else "functor"} = functor;
        description = phrase.text;
        # Decided by the record's own attribute presence, so each arm is published as written: a
        # computed field is a thunk on every exported type. `_protoLeafMerge` below too.
        ${if t ? deprecated then "deprecationMessage" else null} = t.deprecated;
        ${if t ? deprecated then null else "deprecationMessage"} = null;
        # `_checkWitness` is not a fifteenth protocol field: it is gen-types' check-witness
        # protocol field, the record of which `check` was published, read only by `rewritesCheck`.
        # A witnessed rewrite keeps its own stale witness (C1): the name is decided at construction, so
        # `t`'s binding survives the `//` and no per-export thunk is allocated for the choice.
        inherit check;
        ${if t ? _checkWitness && t.check != t._checkWitness then null else "_checkWitness"} = check;
        # Through the bridge where the fold carries the sibling:
        # a nesting type's tree is one root evaluation, and a gen container threads the bridge to
        # each element through its one `split`, so the forward mount keeps working without a third
        # fold form. Every other fold publishes as it did (`bridged`'s presence arm).
        #
        # A type publishing a HEAD JUDGEMENT (`mergeDefs.headJudge`) answers nixpkgs' `merge.v2`
        # too, as nixpkgs' own `either`, `nullOr` and `addCheck` do, so a nixpkgs
        # union holding it asks it for its `headError` rather than judging it by `check` alone,
        # and takes the next member where gen's own fold would refuse the definitions whole. A
        # type stating none publishes the bare fold, as nixpkgs' leaves do: its `headError` would
        # be the pointwise check alone, which nixpkgs' v1 reading already computes, and a v2
        # `merge` would make nixpkgs refuse the ad-hoc `type // { check = …; }` it accepts on a
        # v1 type. The `headError` is the published `check` over each
        # definition, then the record's head judgement: under v2, nixpkgs' `mergeDefinitions`
        # reads only this, never `check`, so the pointwise half is what keeps a gen leaf verified
        # there. The functor calls the fold directly, so a caller applying `merge` pays no
        # judgement, and the judgement is written inside `v2`, so a type nothing asks pays nothing.
        merge =
          if !(t ? mergeDefs) then
            leafFold
          else if !(t ? choose || t ? mergeDefs.headJudge) then
            # `bridged`, applied: a reader of the slot builds nothing
            (
              loc: defs:
              if t ? mergeDefs.threaded then t.mergeDefs.threaded exportBridge loc defs else t.mergeDefs loc defs
            )
          else
            {
              __functor = _: bridged t.mergeDefs;
              # The verdict travels with the value: `value` refuses whenever `headError` is non-null, so a
              # caller that keeps this record's value and erases its head still serves no rejected value.
              # The fold is forced to WHNF first, preserving a refusal there. The head's
              # text is thrown if the fold reaches WHNF. `headError` is one binding, read by
              # both fields, so the judgement runs once whichever field is read first.
              v2 =
                { loc, defs }:
                let
                  headError =
                    let
                      bad = filter (d: !(check d.value)) defs;
                      judged = t.mergeDefs.headJudge loc defs;
                    in
                    if bad != [ ] then
                      {
                        message = "Definition values: ${
                          concatStringsSep ", " (map (d: "`${toString (d.file or "<def>")}'") bad)
                        }";
                      }
                    else if t ? mergeDefs.headJudge && judged != null then
                      { message = judged; }
                    else
                      null;
                in
                {
                  inherit headError;
                  # One call of `fold` on each branch, and no binding for it: the accepting branch
                  # allocates nothing the unguarded field did not.
                  value =
                    if headError == null then
                      bridged t.mergeDefs loc defs
                    else
                      builtins.seq (bridged t.mergeDefs loc defs) (
                        throw "gen-merge: the value of option `${showOption loc}' was read past its own refusal: ${headError.message}"
                      );
                  valueMeta = { };
                };
            };
        # A nesting type's empty value is its own `whenEmpty`, ONE construction for the native and
        # the exported field: an evaluation's own type reads its child
        # over no definitions, and a free-standing `submodule' the bridge's one root evaluation.
        emptyValue = t.whenEmpty or { };
        # The role is derived here and in `functor`, at its two readers: a shared binding would be a
        # thunk on every export, and `roleOf` is a presence-and-length test.
        nestedTypes =
          (t.unroledNested or { })
          // (
            if !(t ? carries) then
              { }
            else
              (role: roleSpelling.${role}.nested t.carries.${role}) (roleOf (nameOf t) t.carries)
          );
        getSubOptions =
          if (t.substructure or null) == null then
            (_prefix: { })
          else
            freeformSubOptions t.substructure.declares (freeformOf t);
        getSubModules = if (t.substructure or null) == null then null else t.substructure.modules;
        # Published under both fields, as `check` is: a copy that rewrote `substSubModules` is the
        # one record whose field no longer holds the witness (`importedOwnSubstructure`).
        substSubModules = rebuild;
        _substSubModulesWitness = rebuild;
        # Derived from the gen datum only where there is no stated relation to derive it FROM.
        # Where the caller stated one, theirs is what the foreign engine must see — deriving over it
        # would shadow the relation the two clauses above went to the trouble of retaining.
        #
        # ★★ THE FUNCTOR NAMES MUST AGREE FIRST, AND THAT CLAUSE CANNOT MOVE INTO THE RELATION. The
        # relation is row-free — `importedPartner' consumes the row and a TYPE is what leaves — so by
        # construction the relation never sees the arriving functor's NAME, and the vocabulary's
        # nullary default falls back to comparing the partner TYPE's name instead. The two coincide
        # for every type this library builds (the functor above is minted from `name'), which is why
        # substituting one for the other is invisible from inside. They DIVERGE for the case this
        # protocol exists to serve: a consumer that DERIVES a type from one of ours keeps the base's
        # `name' — the value vocabulary its error messages still speak — and distinguishes only the
        # FUNCTOR, which is the axis a redeclaration is keyed on. Compared on the type name, such a
        # type merges with its own base and the derivation is silently dropped; a refined `int'
        # redeclared as a bare `int' answers `int' with the refinement gone, which is the fail-OPEN
        # answer every named refusal in this file exists to prevent.
        # This is the SAME first clause `protoTypeMerge' already states for the retained arm, and the
        # retention site above says it in words: what the author called this type is the merge
        # identity the foreign engine keys on. One law, now read on both arms.
        typeMerge =
          let
            # the partner's DECLARATION, as nixpkgs hands it: the slot a door copy states (`carriedCopy`), else the
            # partner its functor recovers; a declaration stating `verify` over a module set below it is closed on
            # the join's merged value as the door closes its own join (`carriedCopy`'s `typeMerge`)
            meet =
              meets: j: os: d:
              let
                m = metWith.core meets j os;
              in
              if isAttrs d && d ? verify && d ? carries && isList (d.getSubModules or null) then
                rebuildClosed.rebuilt d.verify m
              else
                m;
          in
          if t ? retainedRelation.typeMerge then
            f:
            let
              j = t.retainedRelation.typeMerge f;
            in
            if j == null || !(isAttrs f && f ? __declared) then
              j
            else
              meet false j [ f.__declared ] f.__declared
          else
            (
              f:
              let
                partner = importedPartner f;
              in
              if (f.name or null) != functor.name then
                (
                  if wrapsKeyOf partner exported && partner ? typeMerge then
                    (
                      let
                        j = partner.typeMerge functor;
                        d = if isAttrs f && f ? __declared then f.__declared else partner;
                      in
                      if j == null then null else meet false j [ exported d ] d
                    )
                  else
                    null
                )
              else if partner == null then
                null
              # the relation's entry: its pre-flight, as `lib/modules.nix` `relationMerge` states
              else if !(importedDecidable t && importedDecidable partner) then
                null
              else
                (
                  let
                    answer = t.typeMergeRel partner;
                  in
                  # a foreign engine hands gen a FUNCTOR: a wrapper's check on the record it holds is
                  # invisible here, so a join the twin refuses (`twinRefuses`) is refused as the twin does
                  if answer ? merged && !(answer.twinRefuses or false) then
                    (
                      let
                        d = if isAttrs f && f ? __declared then f.__declared else partner;
                      in
                      meet (if answer.holds or false then "holds" else answer.meets or false) answer.merged [
                        exported
                        d
                      ] d
                    )
                  else
                    null
                )
            );

        # Not a fifteenth protocol field: gen's own record of whether the fold published above is
        # the type's or this boundary's. It exists BECAUSE the boundary exists — the export half
        # publishes a fold for every type, so past this point presence cannot answer the question —
        # and it is derived from the gen record's own `mergeDefs`, never defaulted true, because a
        # `true` marker outliving a real fold drops that fold silently. The engine no longer needs
        # it on the gen path, which reads `mergeDefs` directly; it is read on the FOREIGN path,
        # where a completed record stripped of its gen half would otherwise re-enter the core's own
        # fold through the type. The field retires with the completion, not with the engine's read.
        ${if t ? mergeDefs && t ? _protoLeafMerge then "_protoLeafMerge" else null} = false;
        # A container's or a union's own slot, saved as a leaf's is: its readers fold by `mergeDefs`, so a `//` that
        # replaced `merge` is told by the slot alone (`authoredFold`).
        ${
          if !(t ? mergeDefs) then
            "_protoLeafMerge"
          else if t ? split || t ? choose then
            "_mergeWitness"
          else
            null
        } =
          # a union's is a set, whose slots compare as they are
          if t ? mergeDefs.headJudge then exported.merge else savedMerge exported;
      };
    in
    if !(t ? typeMergeRel) then
      throw (
        "gen-merge: the type `${nameOf t}' cannot be exported: it declares no type-merge relation, so "
        + "the foreign protocol's `typeMerge'/`functor' pair has no gen datum to be derived from. "
        + "Build it through the vocabulary's own constructor, which states the relation"
      )
    else
      exported;

in
{
  inherit
    importedHeadJudge
    admitsCarried
    checkedFold
    closuresFirst
    sameValue
    carriedPhrase
    deriveClasses
    exportClasses
    exportFields
    exportType
    exportTypeWith
    importDescriptor
    importType
    importType0
    restamp
    importedAdmits
    importedRehome
    isNesting
    forwardsModuleSet
    joinInStatedRelation
    joinCarriedInStatedRelation
    joinInRebuiltPartner
    joinLeafInStatedRelation
    statesPayload
    keysExactly
    meetOf
    metWith
    carriedAt
    carriedAtDepth
    joinInPartnerRelation
    rebuiltOverAt
    embeddedOffered
    embeddings
    embedsOf
    rowOver
    completedUnderRow
    keyedUnderEmbedding
    moduleSetPayload
    canNest
    chainEndsAtLeaf
    homedAt
    owesThroughForeign
    homedRootAt
    homedLeaf
    crossedRoot
    reachesModuleSet
    mayFoldNested
    bridge
    openChildRefusal
    emptyAccessor
    importedCarried
    importedOffered
    importedDecidable
    importedDeprecation
    importedElementPrefix
    importedEmpty
    keptEmpty
    rebuildsRecord
    foreignValueMeta
    importedFold
    statedLeafFold
    declaredFold
    authored
    constructed
    judgesItself
    perModule
    reread
    standing
    importedHeldAt
    importedWalkDeclares
    importedMerge
    importedRawFold
    importedMergeReason
    joinRenames
    departsWithinCarrier
    keyOf
    wrapsKeyOf
    retainsOwnKey
    nameOf
    functorNamesOf
    moduleOwnTypeAdmits
    moduleLeafSubOptions
    freeformSubOptions
    importedRebuilds
    importedSubstructure
    importedGroupRebuild
    spineModules
    spineDeclares
    importedTypeWalkFuel
    importedWrapped
    isOptionType
    rewritesCheck
    stampOk
    keepStamp
    carriedCopy
    rebuildClosed
    carrierTolerated
    importReads
    ownEvaluation
    departsOnlyOutside
    typeDefect
    ;
}
