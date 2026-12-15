{
  evalRequest,
  lib,
  genMerge,
  genMergeCore,
  nixpkgsLib,
  interface,
  genMergeVocab,
  genMergeWith,
  genMergeWithScope,
  genMergeWithLib,
  genTypes,
  genTypesFlake,
  genLinkset,
  genScope,
  prelude,
  ...
}:
let
  H = import ./_helpers.nix { inherit evalRequest genMerge; };
  inherit (H) gm t;
in
{
  # The shape-directed default-merge law's terminal arm. ci/tests/parity-surface.nix asserts THAT
  # it refuses and that the refusal is catchable; only this output can assert WHAT IT SAYS, and a
  # law whose whole contract is "a value or a NAMED refusal" (ADR-0025 §1) owes the name.
  # The text is `showConflict`'s, the ONE conflict text, naming every definition's file.
  # ★ Both patterns are anchored `^…$` — nix-unit SEARCHES `expectedError.msg`, so an unanchored
  # one pins a substring and would keep passing if the message grew a wrong clause on either side.
  # The one ERE metacharacter the messages carry, the `.` of the option path, is escaped.
  flake.testsError.default-merge-law = {
    # DIFFERING INTS are one of exactly two inputs that reach this arm — differing bools are OR'd
    # and differing strings are concatenated, so "scalars refuse" would be the wrong reading and
    # this cell is half of what fences it.
    test-differing-ints-refuse-by-name = {
      expr =
        gm.mergeDefaultOption
          [ "svc" "port" ]
          [
            {
              file = "<a>";
              value = 1;
            }
            {
              file = "<b>";
              value = 2;
            }
          ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `svc\\.port' has conflicting definitions:\\n- In `<a>': 1\\n- In `<b>': 2$";
      };
    };
    # A TYPE-HETEROGENEOUS definition list is the other one, and it reaches the same refusal by a
    # different route — no shape predicate holds of the list at all.
    test-heterogeneous-defs-refuse-by-name = {
      expr =
        gm.mergeDefaultOption
          [ "svc" "port" ]
          [
            {
              file = "<a>";
              value = 1;
            }
            {
              file = "<b>";
              value = "two";
            }
          ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `svc\\.port' has conflicting definitions:\\n- In `<a>': 1\\n- In `<b>': \"two\"$";
      };
    };
    # LIVE CONTROL, same run: the same law on the same option path with definitions that DO
    # combine. Without it both cells above are consistent with a law that refuses everything —
    # and the whole point of the ruled arm is that most shapes do not refuse.
    test-control-the-same-law-combines-rather-than-refusing = {
      expr =
        gm.mergeDefaultOption
          [ "svc" "port" ]
          [
            {
              file = "<a>";
              value = [ 1 ];
            }
            {
              file = "<b>";
              value = [ 2 ];
            }
          ];
      expected = [
        1
        2
      ];
    };
  };
  # THE UNTYPED OPTION'S REFUSALS. An option stating no `type` folds as nixpkgs'
  # `types.unspecified` at the four combining shapes and by the leaf fold elsewhere
  # (`mergeUntyped`); every refusal is the ONE conflict text, naming every definition's file
  # (ADR-0025 item 1). Three cells are green at gen-merge 8db2b9f, whose untyped fold was
  # agree-or-refuse and refused them by the same text: they pin that the text survives the new
  # fold. The shared-key cell carries its `mkoptiontype-default-merge` twin's text, which names the
  # key, so the two move together. RED for each was driven by a planted mutant,
  # recorded per cell.
  flake.testsError.untyped-default-merge =
    let
      heddle =
        a: b:
        (genMerge.evalModuleTree { } [
          { options.heddle = genMerge.mkOption { }; }
          {
            _file = "/demo/warp.nix";
            heddle = a;
          }
          {
            _file = "/demo/weft.nix";
            heddle = b;
          }
        ]).config.heddle;
    in
    {
      # nixpkgs' own law refuses here too. RED (a fold serving the last definition): ❌, a value and
      # no error.
      test-differing-ints-refuse-naming-files = {
        expr = heddle 1 2;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': 2\\n- In `/demo/warp\\.nix': 1$";
        };
      };
      # THE CARVE-OUT (parity criterion, owner 2026-09-25): nixpkgs' shallow `//` keeps warp's
      # `{ a = 1; }` and drops weft's without a word. The fold decides the key where it is read, so
      # the refusal names `heddle.a`. RED (the untyped fold as `mergeDefaultOption` unmodified): ❌,
      # a value and no error; (agree-or-refuse, 8db2b9f): ❌, the whole option refused unnamed.
      test-differing-values-at-a-shared-attrset-key-refuse-naming-files = {
        expr = heddle { a = 1; } { a = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `heddle\\.a' has conflicting definitions:\\n- In `/demo/weft\\.nix': 2\\n- In `/demo/warp\\.nix': 1$";
        };
      };
      # nixpkgs applies functions pointwise and then aborts uncatchably or silently unwraps a
      # `{ value = …; }` result, so there is no value to take. RED (the untyped fold as
      # `mergeDefaultOption` unmodified): ❌, a function and no error.
      test-functions-refuse-naming-files = {
        expr = heddle (x: [ x ]) (x: [ (x + 1) ]);
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a lambda>\\n- In `/demo/warp\\.nix': <a lambda>$";
        };
      };
      # Mixed shapes: nixpkgs' law refuses too. RED (a fold serving the last definition): ❌, a value
      # and no error.
      test-a-string-beside-an-int-refuses-naming-files = {
        expr = heddle "warp" 1;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': 1\\n- In `/demo/warp\\.nix': \"warp\"$";
        };
      };
    };
  # The REFUSING arms of a check-only `mkOptionType`'s default fold (lib/interface.nix
  # `importDescriptor`; the combining arms are ci/tests/parity-surface.nix's). Each refusal is the
  # ONE conflict text, naming every definition's file (ADR-0025 item 1). An attrset disagreement is
  # refused where its key is read (`unionAgreeing`), so its text is at the key's path (`heddle.a`)
  # and shows the definers' values at that key; the whole-option refusals (scalars, functions) stay
  # at `heddle`. Each RED was driven by a planted mutant, recorded per cell. Both patterns anchor
  # `^…$` and carry the whole multi-line message.
  flake.testsError.mkoptiontype-default-merge =
    let
      heddle =
        descriptor: a: b:
        (genMerge.evalModuleTree { } [
          { options.heddle = genMerge.mkOption { type = genMerge.mkOptionType descriptor; }; }
          {
            _file = "/demo/warp.nix";
            heddle = a;
          }
          {
            _file = "/demo/weft.nix";
            heddle = b;
          }
        ]).config.heddle;
      thread = {
        name = "thread";
        check = v: v != null;
      };
    in
    {
      # nixpkgs' own law refuses here too. RED (the default without the rider — `mergeDefaultOption`
      # refusing by its old text): ❌, the message named no file.
      test-differing-ints-refuse-naming-files = {
        expr = heddle thread 1 2;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': 2\\n- In `/demo/warp\\.nix': 1$";
        };
      };
      # THE CARVE-OUT (parity criterion, owner 2026-09-25): nixpkgs' shallow `//` keeps `{ a = 1; }`
      # (warp's, the first file's) and drops weft's without a word, so this fold keeps a named refusal. RED (the
      # default as nixpkgs' law unmodified): ☢, a value and no error.
      test-differing-values-at-a-shared-attrset-key-refuse-naming-files = {
        expr = heddle thread { a = 1; } { a = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `heddle\\.a' has conflicting definitions:\\n- In `/demo/weft\\.nix': 2\\n- In `/demo/warp\\.nix': 1$";
        };
      };
      # nixpkgs' function arm aborts uncatchably, or silently unwraps a `{ value = …; }` result, so
      # there is no value to take and the refusal stays (as for `anything`). RED (the
      # default as nixpkgs' law unmodified): ☢, a function and no error.
      test-functions-refuse-naming-files = {
        expr = heddle thread (x: [ x ]) (x: [ (x + 1) ]);
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a lambda>\\n- In `/demo/warp\\.nix': <a lambda>$";
        };
      };
      # A `setFunctionArgs` wrapper is a function to nixpkgs' `lib.isFunction`, so one wrapper
      # written twice takes that same refusal; the conflict text renders it as the
      # attrset it is. RED (the builtin `isFunction` at this site): ❌ NOERROR, a value served.
      test-one-functor-written-twice-refuses-naming-files =
        let
          f = nixpkgsLib.setFunctionArgs (x: [ x ]) { };
        in
        {
          expr = heddle thread f f;
          expectedError = {
            type = "ThrownError";
            msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a set>\\n- In `/demo/warp\\.nix': <a set>$";
          };
        };
      # A shared key compares each definer's own value slot (`slotsDiffer`), and identity is
      # sound only while DISTINCT closures stay unequal: two closures of one lambda over different
      # environments, and two function literals, refuse on all three evaluators. RED (a fold that
      # calls every shared function equal): ☢, a value and no error, ×3.
      test-distinct-closures-of-one-lambda-refuse-naming-files = {
        expr =
          let
            mkF = _: x: x;
          in
          heddle thread { a = mkF 1; } { a = mkF 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `heddle\\.a' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a lambda>\\n- In `/demo/warp\\.nix': <a lambda>$";
        };
      };
      test-two-function-literals-refuse-naming-files = {
        expr = heddle thread { a = y: y; } { a = y: y; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `heddle\\.a' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a lambda>\\n- In `/demo/warp\\.nix': <a lambda>$";
        };
      };
      # A NESTED disagreement: nixpkgs' shallow `//` keeps `{ p = 1; }` (warp's) and drops weft's `q`
      # without a word, so it is refused, at the top key the definitions disagree on. RED (the fold
      # deciding every shared key before it returns the set): ❌, the refusal named `heddle'.
      test-a-nested-disagreement-refuses-at-the-top-key = {
        expr = heddle thread { a.p = 1; } { a.q = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `heddle\\.a' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a set>\\n- In `/demo/warp\\.nix': <a set>$";
        };
      };
      # R-4's FENCE: a descriptor stating `verify` is a gen leaf, whose no-fold default stays
      # `mergeLeaf` — lists that nixpkgs' law would concatenate are still refused. RED (the
      # `verify` guard struck from `importDescriptor`): ☢, a value and no error.
      test-control-a-verify-descriptor-keeps-agree-or-refuse = {
        expr = heddle {
          name = "thread";
          verify = _: null;
        } [ "warp" ] [ "weft" ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `heddle' has conflicting definitions:\\n- In `/demo/weft\\.nix': <a list>\\n- In `/demo/warp\\.nix': <a list>$";
        };
      };
    };
  # A raw foreign container named like gen's `listOf` whose payload names MORE than the element
  # (`attrsWith`'s shape) is not read whole, so the container relation does not hand the pair to its
  # `binOp` (`interface.joinCarriedInStatedRelation`): it refuses by name, as it did before that rule,
  # and does not abort on the payload key it never offered. `tryEval` cannot tell the two apart.
  flake.testsError.mixed-container-redeclaration =
    let
      np = nixpkgsLib;
      lazyList = np.mkOptionType {
        name = "listOf";
        description = "lazyList";
        check = builtins.isList;
        merge = (np.types.listOf np.types.int).merge;
        functor = {
          name = "listOf";
          wrapped = null;
          payload = {
            elemType = np.types.int;
            lazy = true;
          };
          type =
            p:
            np.mkOptionType {
              name = "listOf";
              description = if p.lazy then "lazy" else "strict";
              check = builtins.isList;
              merge = (np.types.listOf np.types.int).merge;
              functor = lazyList.functor // {
                payload = p;
              };
              nestedTypes.elemType = p.elemType;
            };
          binOp =
            a: b:
            let
              m = a.elemType.typeMerge b.elemType.functor;
            in
            if m == null then
              null
            else
              {
                elemType = m;
                lazy = a.lazy;
              };
        };
        nestedTypes.elemType = np.types.int;
      };
    in
    {
      test-extra-payload-partner-first-refuses-by-name = {
        expr =
          (gm.evalModuleTree { } [
            { options.x = gm.mkOption { type = lazyList; }; }
            { options.x = gm.mkOption { type = t.listOf t.int; }; }
          ]).options.x.type.description;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `x' is declared with types that do not merge \\(`listOf' and a partner that states no element type of its own\\); declared in <unknown-file>, <unknown-file>$";
        };
      };
    };
  # A mixed `attrsOf` pair whose join refuses states the ELEMENT pair's reason, as the same
  # pair under `listOf` does (the control): the partner's element is read through the embedding
  # (`interface.embeddedOffered`), so "a partner that states no element type of its own" would be false.
  flake.testsError.mixed-embedded-redeclaration =
    let
      np = nixpkgsLib.types;
      decl =
        Ts:
        (gm.evalModuleTree { } (map (T: { options.x = gm.mkOption { type = T; }; }) Ts))
        .options.x.type.description;
      reason =
        ctor:
        "^gen-merge: option `x' is declared with types that do not merge \\(`${ctor}' over `int' and `${ctor}' over `str', whose element types do not merge: `int' and `str'\\); declared in <unknown-file>, <unknown-file>$";
    in
    {
      test-attrs-element-mismatch-states-the-element-pair = {
        expr = decl [
          (np.attrsOf np.str)
          (t.attrsOf t.int)
        ];
        expectedError = {
          type = "ThrownError";
          msg = reason "attrsOf";
        };
      };
      test-control-list-element-mismatch-states-the-element-pair = {
        expr = decl [
          (np.listOf np.str)
          (t.listOf t.int)
        ];
        expectedError = {
          type = "ThrownError";
          msg = reason "listOf";
        };
      };
    };
  # The refusals of the leaf relation NAME their partner, in both declaration orders. A gen
  # leaf beside a foreign partner keyed under no embedding is refused naming that partner (`int`),
  # never as "a `str' partner": this is the one observable of `keyedUnderEmbedding`'s name test, since
  # a declined embedding join is refused either way. A partner keyed under the embedding whose relation
  # declines the join (`str` with a payload, a stricter check) and a constrained `pathWith`
  # (`pathInStore`) are each refused by the embedding's own reason. A gen leaf beside a SAME-KEYED
  # partner stating a payload is refused naming the payload, in both orders.
  flake.testsError.leaf-embedding-refusal =
    let
      np = nixpkgsLib.types;
      strict = nixpkgsLib.mkOptionType {
        name = "str";
        check = x: builtins.isString x && x != "x";
        merge = nixpkgsLib.options.mergeEqualOption;
        functor = np.defaultFunctor "str" // {
          payload.strict = true;
          binOp = _a: _b: null;
        };
      };
      declared =
        Ts: v:
        builtins.deepSeq
          (gm.evalModuleTree { } (map (T: { options.o = gm.mkOption { type = T; }; }) Ts ++ [ { o = v; } ]))
          .config
          null;
      refusal = reason: {
        type = "ThrownError";
        msg = "^gen-merge: option `o' is declared with types that do not merge \\(${reason}\\); declared in <unknown-file>, <unknown-file>$";
      };
      pairs = {
        another-key = {
          g = t.str;
          p = np.int;
          v = "s";
          reason = "`string' and `int'";
        };
        declined-join = {
          g = t.str;
          p = strict;
          v = "x";
          reason = "`string' and a `str' partner whose relation declines the join";
        };
        same-key-payload = {
          g = t.int;
          p = nixpkgsLib.mkOptionType {
            name = "int";
            check = x: builtins.isInt x && x != 7;
            merge = nixpkgsLib.options.mergeEqualOption;
            functor = np.defaultFunctor "int" // {
              payload.strict = true;
              binOp = _a: _b: null;
            };
          };
          v = 7;
          reason = "`int' and a `int' partner stating a payload, which a leaf does not";
        };
        constrained-payload = {
          g = t.path;
          p = np.pathInStore;
          v = "/s";
          reason = "`path' and a `path' partner whose payload is not this type's embedding";
        };
      };
    in
    builtins.listToAttrs (
      builtins.concatMap (
        name:
        let
          P = pairs.${name};
        in
        [
          {
            name = "test-${name}-partner-first-names-the-partner";
            value = {
              expr = declared [
                P.p
                P.g
              ] P.v;
              expectedError = refusal P.reason;
            };
          }
          {
            name = "test-${name}-gen-first-names-the-partner";
            value = {
              expr = declared [
                P.g
                P.p
              ] P.v;
              expectedError = refusal P.reason;
            };
          }
        ]
      ) (builtins.attrNames pairs)
    );
  # nixpkgs' `bothHave` guard: two declarations both stating `default`, `example`, `description` or
  # `apply` are refused, naming the field, the earliest declaration stating it and the one that states it
  # again, ahead of the type decision; the text keeps nixpkgs' "is already declared in", so modules.sh's
  # own pattern matches it. The values both engines read are `ci/tests/bothhave-guard.nix`'s.
  flake.testsError.bothhave-guard =
    let
      deep =
        decls:
        builtins.deepSeq
          (gm.evalModuleTree { } (
            map (d: {
              _file = d.file;
              options.deep = d.opt;
            }) decls
            ++ [ { config.deep = 1; } ]
          )).config.deep
          null;
      d = file: opt: { inherit file opt; };
      text =
        earlier: later: k:
        "^"
        + prelude.escapeRegex "gen-merge: The option `deep' in `${earlier}' is already declared in `${later}': both declarations state `${k}'"
        + "$";
      refuses = expr: msg: {
        inherit expr;
        expectedError = {
          type = "ThrownError";
          inherit msg;
        };
      };
    in
    {
      test-two-defaults-refused-by-name = refuses (deep [
        (d "dup-a.nix" (
          gm.mkOption {
            type = t.int;
            default = 2;
          }
        ))
        (d "dup-b.nix" (
          gm.mkOption {
            type = t.int;
            default = 2;
          }
        ))
      ]) (text "dup-a.nix" "dup-b.nix" "default");
      test-two-descriptions-refused-by-name = refuses (deep [
        (d "dup-a.nix" (
          gm.mkOption {
            type = t.int;
            description = "a";
          }
        ))
        (d "dup-b.nix" (
          gm.mkOption {
            type = t.int;
            description = "b";
          }
        ))
      ]) (text "dup-a.nix" "dup-b.nix" "description");
      test-two-examples-refused-by-name = refuses (deep [
        (d "dup-a.nix" (
          gm.mkOption {
            type = t.int;
            example = 1;
          }
        ))
        (d "dup-b.nix" (
          gm.mkOption {
            type = t.int;
            example = 2;
          }
        ))
      ]) (text "dup-a.nix" "dup-b.nix" "example");
      test-two-applies-refused-by-name = refuses (deep [
        (d "dup-a.nix" (
          gm.mkOption {
            type = t.int;
            apply = x: x + 1;
          }
        ))
        (d "dup-b.nix" (gm.mkOption { apply = x: x * 10; }))
      ]) (text "dup-a.nix" "dup-b.nix" "apply");
      # the raw form, no `mkOption` door on either side
      test-two-raw-defaults-refused-by-name = refuses (deep [
        (d "dup-a.nix" {
          _type = "option";
          type = t.int;
          default = 2;
        })
        (d "dup-b.nix" {
          _type = "option";
          type = t.int;
          default = 2;
        })
      ]) (text "dup-a.nix" "dup-b.nix" "default");
      # nixpkgs' `lib.mkOption` door
      test-two-nixpkgs-door-defaults-refused-by-name = refuses (deep [
        (d "dup-a.nix" (
          nixpkgsLib.mkOption {
            type = t.int;
            default = 2;
          }
        ))
        (d "dup-b.nix" (
          nixpkgsLib.mkOption {
            type = t.int;
            default = 2;
          }
        ))
      ]) (text "dup-a.nix" "dup-b.nix" "default");
      # N = 3, the pair not adjacent, and adjacent at the end; N = 4, the pair at the ends
      test-a-non-adjacent-pair-names-both-ends = refuses (deep [
        (d "dup-a.nix" (
          gm.mkOption {
            type = t.int;
            default = 2;
          }
        ))
        (d "dup-b.nix" (gm.mkOption { type = t.int; }))
        (d "dup-c.nix" (gm.mkOption { default = 3; }))
      ]) (text "dup-a.nix" "dup-c.nix" "default");
      test-an-adjacent-pair-at-the-end-names-it = refuses (deep [
        (d "dup-a.nix" (gm.mkOption { type = t.int; }))
        (d "dup-b.nix" (gm.mkOption { default = 2; }))
        (d "dup-c.nix" (gm.mkOption { default = 3; }))
      ]) (text "dup-b.nix" "dup-c.nix" "default");
      test-a-pair-at-the-ends-of-four-names-them = refuses (deep [
        (d "dup-a.nix" (
          gm.mkOption {
            type = t.int;
            default = 2;
          }
        ))
        (d "dup-b.nix" (gm.mkOption { type = t.int; }))
        (d "dup-c.nix" (gm.mkOption { description = "c"; }))
        (d "dup-d.nix" (gm.mkOption { default = 4; }))
      ]) (text "dup-a.nix" "dup-d.nix" "default");
      # both state `default` over types that do not merge: the guard fires first, as nixpkgs' does
      test-the-guard-fires-ahead-of-the-type-decision = refuses (deep [
        (d "dup-a.nix" (
          gm.mkOption {
            type = t.int;
            default = 2;
          }
        ))
        (d "dup-b.nix" (
          gm.mkOption {
            type = t.str;
            default = "x";
          }
        ))
      ]) (text "dup-a.nix" "dup-b.nix" "default");
    };
}
