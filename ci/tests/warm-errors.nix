{
  evalRequest,
  genMerge,
  genMergeCore,
  interface,
  nixpkgsLib,
  ...
}:
let
  H = import ./_fixtures/warm-helpers.nix { inherit genMerge nixpkgsLib; };
  inherit (H)
    anchor
    anchored
    byteOracle
    coldOf
    deferredStatic
    evalModuleTree
    f5
    flatBase
    gm
    hostSub
    idOf
    jsonEq
    mkChain
    mkForce
    mkOption
    npIdMod
    npSub
    overMod
    overSub
    placeOther
    plantLive
    regBase
    regMoves
    satin
    silk
    stash
    strip
    t
    warmOf
    wrapped
    wrappedMoves
    ;
  movedAt = at: {
    type = "ThrownError";
    msg = "^gen-memo\\.identitiesHeld: minted identity moved on a warm re-compose at '${at}' \\(kind 'thimble', was 'thimble:${builtins.hashString "sha256" "silk"}', now 'thimble:${builtins.hashString "sha256" "satin"}', re-merged declarations: h, 1 instance\\(s\\) moved\\)$";
  };
  notAFunction = {
    type = "TypeError";
    msg = "attempt to call something which is not a function but an integer";
  };
in
{
  # THE OTHER HALF OF `test-freeform-edited-toplevel-freeformtype-remerges-byte`, AND THE ONLY WARM
  # CELL THAT STATES THIS. Both freeformType-edit cells above now `mkForce` their edit, so nothing on
  # the warm path would otherwise say what happens when a warm edit contributes a freeformType at the
  # SAME priority as the base's: the contributions compete, `lazyAttrsOf anything` and `lazyAttrsOf
  # str` do not merge, and the eval refuses by name. That is the shape the top-level cell used to
  # carry, where the freeform plane's last-wins selection silently discarded one of the two and the
  # byte oracle read `true` over a destroyed declaration. It was found by that cell
  # FLIPPING rather than by any oracle, which is why it is written down instead of left for the next
  # person to rediscover.
  #
  # The MESSAGE is asserted, not a bare throw: the reason names both element types, the file list
  # names both contributors, and `<unknown-file>` is the base module's `_file` fallback — it declares
  # none, which is exactly what an author hitting this needs told.
  #
  # ★ IT IS ON THE `testsError` PLANE THOUGH IT LIVES IN THIS FILE, and that is forced rather than
  # stylistic. `mkCi`'s `checks.default` asserter quantifies over `flake.tests` and evaluates every
  # cell's `expr` UNCONDITIONALLY, so a throwing `expr` CRASHES that gate instead of failing it —
  # measured here, not assumed: with this cell on `flake.tests.warm`, `nix flake check ./ci` died
  # carrying this refusal (exit 1), against exit 0 and "all checks passed!" on the same tree without
  # it. `ci/tests-error.nix`'s header states the same rule; the plane is the fix, the file is not.
  flake.testsError.warm = {
    test-freeform-edited-toplevel-freeformtype-at-equal-priority-refuses =
      let
        base = [
          {
            config._module.freeformType = t.lazyAttrsOf t.str;
            options.a = mkOption { type = t.str; };
          }
          {
            _file = "ca";
            a = "av";
            extra = "ev";
          }
        ];
        edited = [
          {
            _file = "edit-fft";
            freeformType = t.lazyAttrsOf t.anything;
          }
        ];
      in
      {
        expr = byteOracle base edited;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the freeform type is defined with types that do not merge \\(`lazyAttrsOf' over `anything' and `lazyAttrsOf' over `string', whose element types do not merge: `anything' and `string'\\); defined in edit-fft, <unknown-file>$";
        };
      };

    # ══ region 2 — THE REFUSAL, on both module shapes ═════════════════════════════════════════════
    #
    # A warm re-compose whose minted identity moved does not fall back to cold and does not populate
    # `reason`. Cold emits the SAME moved identity — the move is a property of the module set, not of
    # the reuse path — so there is no degraded arm that is correct and the plane throws instead.
    #
    # The MESSAGE is asserted rather than a bare throw, and each thing it names is load-bearing: the
    # COORDINATE is what the caller has to go look at, the KIND says which registry moved under it,
    # BOTH identities let a caller diff against whatever it pinned, and the re-merged declarations
    # are the contributing side in this engine's own vocabulary. A refusal that said only "an
    # identity moved" would send its reader back to a full diff of two configs.

    # FLAT — the moved instance is the config root, so its coordinate is the empty path.
    test-identity-move-on-a-flat-warm-recompose-refuses-by-name = {
      expr = (warmOf flatBase plantLive).config.id_hash;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-memo\\.identitiesHeld: minted identity moved on a warm re-compose at '' \\(kind 'host', was 'host:[0-9a-f]{64}', now 'host:[0-9a-f]{64}', re-merged declarations: .*, 1 instance\\(s\\) moved\\)";
      };
    };

    # REGISTRY — the moved instance is below a declared leaf, which is the shape `remerged` cannot
    # name. The coordinate is the instance's, and it is the one the arming arm above proves this
    # predicate does NOT produce for an edit that moves nothing minted.
    test-identity-move-on-a-registry-warm-recompose-refuses-by-name = {
      expr = (warmOf regBase regMoves).config.hosts.pewter.id_hash;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-memo\\.identitiesHeld: minted identity moved on a warm re-compose at 'hosts\\.pewter' \\(kind 'thimble', was 'thimble:[0-9a-f]{64}', now 'thimble:[0-9a-f]{64}', re-merged declarations: hosts, 1 instance\\(s\\) moved\\)";
      };
    };

    # NULLABLE — the instance sits AT the wrapper's own position, because `nullOr` adds no path level,
    # so the coordinate is `h` and not one of the instance's own keys. The hold arm is on
    # `flake.tests.warm` (`…-wrapper-without-a-path-level-holds-its-instance-in-place`).
    test-identity-move-in-a-nullable-refuses-by-name = {
      expr = (warmOf (wrapped (t.nullOr hostSub)) wrappedMoves).config.h.id_hash;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-memo\\.identitiesHeld: minted identity moved on a warm re-compose at 'h' \\(kind 'thimble', was 'thimble:[0-9a-f]{64}', now 'thimble:[0-9a-f]{64}', re-merged declarations: h, 1 instance\\(s\\) moved\\)";
      };
    };

    # A MODULE WHERE THE DECLARATION PLACES AN INSTANCE — the refusal's own words, on an unrelated
    # edit's warm `.config` read: the door and the option, what the declaration claims, and the shape
    # of the value that contradicts it. The pair is on `flake.tests.warm`
    # (`test-a-deferred-module-where-an-instance-is-declared-is-refused-warm`).
    test-a-deferred-module-where-an-instance-is-declared-refuses-by-name = {
      expr = (warmOf (anchored deferredStatic silk) placeOther).config.other;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: `evalModuleTree' at option `h': the warm identity walk reads the option as an instance \\(its declaration declares `id_hash'\\), and the value there is a set without `id_hash': the type declared there holds its module set somewhere its declaration does not say$";
      };
    };

    # A `getSubOptions` THAT REACHES NO FUNCTION: the moved identity is refused in the unmodified record's words,
    # at `h.p` as gen `attrsOf`'s element and at `h` at the position (the hold arms are on `flake.tests.warm`,
    # `test-a-getSubOptions-reaching-no-function-is-walked-through-the-rebuild`), each beside the unmodified record.
    test-a-getSubOptions-reaching-no-function-refuses-the-moved-element =
      let
        ed =
          (warmOf (anchored (t.attrsOf (overSub f5)) { p = silk; }) [
            {
              _file = "place-edit";
              config.h = mkForce { p = satin; };
            }
          ]).config;
      in
      {
        expr = builtins.deepSeq ed ed;
        expectedError = movedAt "h\\.p";
      };
    test-the-unmodified-element-refuses-the-moved-element =
      let
        ed =
          (warmOf (anchored (t.attrsOf npSub) { p = silk; }) [
            {
              _file = "place-edit";
              config.h = mkForce { p = satin; };
            }
          ]).config;
      in
      {
        expr = builtins.deepSeq ed ed;
        expectedError = movedAt "h\\.p";
      };
    test-a-getSubOptions-reaching-no-function-refuses-the-moved-instance =
      let
        ed =
          (warmOf (anchored (overMod f5) silk) [
            {
              _file = "place-edit";
              config.h = mkForce satin;
            }
          ]).config;
      in
      {
        expr = builtins.deepSeq ed ed;
        expectedError = movedAt "h";
      };
    test-the-unmodified-record-refuses-the-moved-instance =
      let
        ed =
          (warmOf (anchored (strip (nixpkgsLib.types.nullOr npSub)) silk) [
            {
              _file = "place-edit";
              config.h = mkForce satin;
            }
          ]).config;
      in
      {
        expr = builtins.deepSeq ed ed;
        expectedError = movedAt "h";
      };
    # A record whose rebuild states no callable declaration (`substSubModules` returning no type record) is not
    # read through it: the walk calls the record's own field and aborts, the class it read before. The container
    # states no module set (`getSubModules = null`), so no mount reads the element's rebuild and the walk alone
    # reaches it (K-rebuild reds it: the walk goes blind and serves; and K-field, whose field-level rebuild tests no
    # rebuilt value). nixpkgs never rebuilds at such a root and serves there: an open residue, not this read's.
    test-a-getSubOptions-reaching-no-function-without-a-rebuild-aborts =
      let
        noRebuild = npSub // {
          substSubModules = _m: null;
          getSubOptions = f5;
        };
      in
      {
        expr =
          (warmOf (anchored (t.attrsOf noRebuild // { getSubModules = null; }) { p = silk; }) placeOther)
          .config.h.p.spool;
        expectedError = notAFunction;
      };
    # A chain of 33 steps exhausts the verdict's fuel and is applied as given: one ending at 5 aborts as before.
    test-a-getSubOptions-chain-past-the-fuel-is-applied-as-given = {
      expr = (warmOf (anchored (overMod (mkChain 33 5)) silk) placeOther).config.h.spool;
      expectedError = notAFunction;
    };
    # The field itself is not classified: the published read of the record as gen `listOf`'s element calls it and
    # aborts as before (K-field reds it: the rebuild at the field serves the names).
    test-the-published-read-of-a-getSubOptions-reaching-no-function-is-unchanged = {
      expr = builtins.attrNames ((t.listOf (overSub f5)).getSubOptions [ "x" ]);
      expectedError = notAFunction;
    };
  };
}
