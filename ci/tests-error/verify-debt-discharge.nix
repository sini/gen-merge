# THE VERIFY DEBT OF A STOCK SUBMODULE GEN EVALUATED, DISCHARGED ONCE (ADR-0039: "a fold owes the declarations it
# has folded"). On the replacement bar's bridge (`modules-sh-lib.nix`) nixpkgs' `submoduleWith` evaluates its nested
# configuration on gen's engine, whose fold judges every `//` copy there as the root judges it; so the guard a stock
# submodule carries (`guardedSubmodule`, `lib/interface.nix`) serves that configuration as folded, and a refusal
# below it is the root's own. Each cell is one request on the bridge, a stock submodule `s` hosting the option `y`;
# `../tests/verify-debt-discharge.nix` holds the values served and the poison controls that are served. Nested in
# nixpkgs' own engine the guard stays (`carriage-and-verify.nix`, its "rejected by the copy" cells untouched).
# Which defect each cell answers to, each seed applied alone:
#   guard-everywhere       the guard refolds a configuration gen evaluated (the discharge undone): every cell pinning
#                          the root's text below a host (the rejected override, each union, `coercedTo`, the `attrsOf`
#                          prefix, the overridden element) gives the guard's text or, the overridden element, its value
#   adhoc-unnamed          the ad-hoc override's refusal loses its cause: every override cell, at the root and in the host
#   discharge-drops-value  the discharge serves something other than the value folded: every cell below a host
#   root-values-printed    gen's checked fold prints the rejected values (an outside caller's unread ones too): the four
#                          cells of a value no member takes, below a host and at the root
#   verify-skipped    gen's fold applies no copy's `verify`: every copy cell is served, the poisoned one too
#   forced-unread     the discharge forces a copied record's `emptyValue`: the poisoned copy gives the poison's text
#   override-as-addCheck   the override restated as `np.addCheck` in the two cells without a copy: both are served,
#                          so the `// { check }` override alone is what refuses them
#   poison-inert      the poisoned field no longer throws: the poison control is served (the instrument's own control)
{
  modulesShLib,
  ...
}:
let
  L = modulesShLib;
  np = L.types;
  ev =
    modules:
    builtins.deepSeq (removeAttrs (L.evalModules { inherit modules; }).config [ "_module" ]) null;
  hostedIn =
    T: V:
    ev [
      { options.s = L.mkOption { type = np.submodule { options.y = L.mkOption { type = T; }; }; }; }
      { config.s.y = V; }
    ];
  hostedFile =
    file: T: V:
    ev [
      { options.s = L.mkOption { type = np.submodule { options.y = L.mkOption { type = T; }; }; }; }
      {
        _file = file;
        config.s.y = V;
      }
    ];
  rootIn =
    T: V:
    ev [
      { options.y = L.mkOption { type = T; }; }
      { config.y = V; }
    ];
  owedCopy = np.attrsOf np.int // {
    verify = v: if v ? a && v.a == 7 then "rejected by the copy" else null;
  };
  subCopy = np.submodule { options.a = L.mkOption { type = np.int; }; } // {
    verify = v: if v.a == 7 then "rejected by the submodule copy" else null;
  };
  overridden = owedCopy // {
    check = _: true;
  };
  poisoned = owedCopy // {
    emptyValue = throw "poisoned field forced";
    deprecationMessage = throw "poisoned field forced";
    descriptionClass = throw "poisoned field forced";
  };
  byCopy = loc: {
    type = "ThrownError";
    msg = "^gen-merge: a definition for option `${loc}' is not of the expected type: rejected by the copy$";
  };
  adHoc = loc: {
    type = "ThrownError";
    msg = "^gen-merge: the option `${loc}' has a type `attribute set of signed integer' that uses an ad-hoc `type // [{] check = [.][.][.]; [}]' override, which the v2 merge protocol refuses; state the check with `addCheck' instead$";
  };
in
{
  flake.testsError.verify-debt-discharge = {
    # The override of a copy's `check` is refused by name as at the root, the value its `verify` rejects and the one it
    # admits alike: the declaration is refused before any value is judged, so no copy verdict is appended.
    test-an-overridden-copy-in-a-gen-evaluated-host-refuses-what-it-rejects = {
      expr = hostedIn overridden { a = 7; };
      expectedError = adHoc "s[.]y";
    };
    test-an-overridden-copy-in-a-gen-evaluated-host-refuses-what-it-admits = {
      expr = hostedIn overridden { a = 1; };
      expectedError = adHoc "s[.]y";
    };
    test-an-overridden-copy-at-the-root-refuses-what-it-rejects = {
      expr = rootIn overridden { a = 7; };
      expectedError = adHoc "y";
    };
    test-an-overridden-copy-at-the-root-refuses-what-it-admits = {
      expr = rootIn overridden { a = 1; };
      expectedError = adHoc "y";
    };
    # `either` over a copy: the union's refusal keeps the locus, each member's cause (the copy's verdict among them)
    # and the definition's source, each asserted alone and then whole.
    test-an-either-over-a-copy-in-a-gen-evaluated-host-names-its-locus = {
      expr = hostedFile "def-either.nix" (np.either np.str owedCopy) { a = 7; };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `s[.]y' has definitions no single `either' member accepts ";
      };
    };
    test-an-either-over-a-copy-in-a-gen-evaluated-host-names-each-members-cause = {
      expr = hostedFile "def-either.nix" (np.either np.str owedCopy) { a = 7; };
      expectedError = {
        type = "ThrownError";
        msg = "[(]`str' rejects [^;]*; `attrsOf' refuses them whole: rejected by the copy[)]$";
      };
    };
    test-an-either-over-a-copy-in-a-gen-evaluated-host-names-the-definitions-source = {
      expr = hostedFile "def-either.nix" (np.either np.str owedCopy) { a = 7; };
      expectedError = {
        type = "ThrownError";
        msg = "`str' rejects def-either[.]nix;";
      };
    };
    test-an-either-over-a-copy-in-a-gen-evaluated-host-refuses-as-at-the-root = {
      expr = hostedFile "def-either.nix" (np.either np.str owedCopy) { a = 7; };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `s[.]y' has definitions no single `either' member accepts [(]`str' rejects def-either[.]nix; `attrsOf' refuses them whole: rejected by the copy[)]$";
      };
    };
    # Every copy is judged again by the nested fold: bare, two hosts deep, copied again, its `verify` itself
    # overridden, and below `listOf`, `nullOr (attrsOf …)` and at a root `listOf`.
    test-a-copy-in-a-gen-evaluated-host-refuses-as-the-copy = {
      expr = hostedIn owedCopy { a = 7; };
      expectedError = byCopy "s[.]y";
    };
    test-a-copy-two-gen-evaluated-hosts-deep-refuses-as-the-copy = {
      expr = ev [
        {
          options.t = L.mkOption {
            type = np.submodule {
              options.s = L.mkOption { type = np.submodule { options.y = L.mkOption { type = owedCopy; }; }; };
            };
          };
        }
        { config.t.s.y.a = 7; }
      ];
      expectedError = byCopy "t[.]s[.]y";
    };
    test-a-copy-of-a-copy-in-a-gen-evaluated-host-refuses-as-the-copy = {
      expr = hostedIn (owedCopy // { description = "copied again"; }) { a = 7; };
      expectedError = byCopy "s[.]y";
    };
    test-a-copy-whose-verify-is-overridden-in-a-gen-evaluated-host-refuses-by-the-override = {
      expr = hostedIn (
        owedCopy
        // {
          verify = v: if v ? a && v.a == 3 then "rejected by the override" else owedCopy.verify v;
        }
      ) { a = 3; };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `s[.]y' is not of the expected type: rejected by the override$";
      };
    };
    test-a-copy-under-listOf-in-a-gen-evaluated-host-refuses-as-the-copy = {
      expr = hostedIn (np.listOf owedCopy) [ { a = 7; } ];
      expectedError = byCopy ''s[.]y[.]"\[definition 1-entry 1\]"'';
    };
    test-a-copy-under-nullOr-attrsOf-in-a-gen-evaluated-host-refuses-as-the-copy = {
      expr = hostedIn (np.nullOr (np.attrsOf owedCopy)) { k.a = 7; };
      expectedError = byCopy "s[.]y[.]k";
    };
    test-a-copy-under-a-root-listOf-refuses-as-the-copy = {
      expr = rootIn (np.listOf owedCopy) [ { a = 7; } ];
      expectedError = byCopy ''y[.]"\[definition 1-entry 1\]"'';
    };
    # A refused poisoned copy refuses as the copy: no field its fold never reads is forced on the way.
    test-a-poisoned-copy-in-a-gen-evaluated-host-refuses-as-the-copy-unforced = {
      expr = hostedIn poisoned { a = 7; };
      expectedError = byCopy "s[.]y";
    };
    # Every shape below is refused below a gen-evaluated host with the text gen's root gives the same type; the guard's
    # refold gave another text, or (the overridden `listOf` element) served the admitted value where the root refuses it.
    # An ad-hoc `check` override on an element is refused by name, the value it admits too, below the host and at the root.
    test-an-overridden-copy-under-listOf-in-a-gen-evaluated-host-refuses-what-it-admits = {
      expr = hostedIn (np.listOf overridden) [ { a = 1; } ];
      expectedError = adHoc ''s[.]y[.]"\[definition 1-entry 1\]"'';
    };
    test-an-overridden-copy-under-a-root-listOf-refuses-what-it-admits = {
      expr = rootIn (np.listOf overridden) [ { a = 1; } ];
      expectedError = adHoc ''y[.]"\[definition 1-entry 1\]"'';
    };
    # What refuses the overridden element is the override alone: the same `// { check }` with no copy is refused, below
    # the host and at the root, by nixpkgs' own v2 coherence guard, as nixpkgs' engine refuses it (a copy with no
    # override is served, `../tests/verify-debt-discharge.nix`).
    test-an-override-without-a-copy-under-listOf-in-a-gen-evaluated-host-refuses-what-it-admits = {
      expr = hostedIn (np.listOf (np.attrsOf np.int // { check = _: true; })) [ { a = 1; } ];
      expectedError = {
        type = "ThrownError";
        msg = ''^The option `s[.]y[.]"\[definition 1-entry 1\]"' has a type `attribute set of signed integer' that uses'';
      };
    };
    test-an-override-without-a-copy-under-a-root-listOf-refuses-what-it-admits = {
      expr = rootIn (np.listOf (np.attrsOf np.int // { check = _: true; })) [ { a = 1; } ];
      expectedError = {
        type = "ThrownError";
        msg = ''^The option `y[.]"\[definition 1-entry 1\]"' has a type `attribute set of signed integer' that uses'';
      };
    };
    # `either`, `oneOf` and `listOf (either …)` over a copy: the union's refusal, each member's cause in member order.
    test-an-either-with-the-copy-first-in-a-gen-evaluated-host-refuses-as-at-the-root = {
      expr = hostedIn (np.either owedCopy np.str) { a = 7; };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `s[.]y' has definitions no single `either' member accepts [(]`attrsOf' refuses them whole: rejected by the copy; `str' rejects <unknown-file>[)]$";
      };
    };
    test-an-either-of-two-copies-in-a-gen-evaluated-host-refuses-as-at-the-root = {
      expr = hostedIn (np.either owedCopy (
        np.attrsOf np.str // { verify = v: if v ? a then "rejected by the second copy" else null; }
      )) { a = 7; };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `s[.]y' has definitions no single `either' member accepts [(]`attrsOf' refuses them whole: rejected by the copy; `attrsOf' refuses them whole: rejected by the second copy[)]$";
      };
    };
    test-a-listOf-either-over-a-copy-in-a-gen-evaluated-host-refuses-as-at-the-root = {
      expr = hostedIn (np.listOf (np.either np.str owedCopy)) [ { a = 7; } ];
      expectedError = {
        type = "ThrownError";
        msg = ''^gen-merge: option `s[.]y[.]"\[definition 1-entry 1\]"' has definitions no single `either' member accepts [(]`str' rejects <unknown-file>; `attrsOf' refuses them whole: rejected by the copy[)]$'';
      };
    };
    test-a-oneOf-over-a-copy-in-a-gen-evaluated-host-refuses-as-at-the-root = {
      expr = hostedIn (np.oneOf [
        np.str
        owedCopy
      ]) { a = 7; };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `s[.]y' has definitions no single `either' member accepts [(]`str' rejects <unknown-file>; `attrsOf' refuses them whole: rejected by the copy[)]$";
      };
    };
    test-an-either-over-a-submodule-copy-in-a-gen-evaluated-host-refuses-as-at-the-root = {
      expr = hostedIn (np.either np.str subCopy) { a = 7; };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `s[.]y' has definitions no single `either' member accepts [(]`str' rejects <unknown-file>; `submodule' refuses them whole: rejected by the submodule copy[)]$";
      };
    };
    # an override on a union member is refused by name, as at the root, the value it admits too
    test-an-either-over-an-overridden-copy-in-a-gen-evaluated-host-refuses-what-it-admits = {
      expr = hostedIn (np.either np.str overridden) { a = 1; };
      expectedError = adHoc "s[.]y";
    };
    # `coercedTo` over a copy: the root's typed refusal, the type named and the cause kept; under `attrsOf`, gen's prefix.
    test-a-coercedTo-over-a-copy-in-a-gen-evaluated-host-refuses-a-coerced-value-as-at-the-root = {
      expr = hostedIn (np.coercedTo np.str (_: { a = 7; }) owedCopy) "x";
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `s[.]y' is not of type `[(]attribute set of signed integer[)] or string convertible to it'[.] TypeError: the merged value is outside the domain of `attrsOf'$";
      };
    };
    test-a-coercedTo-over-a-copy-in-a-gen-evaluated-host-refuses-a-final-value-as-at-the-root = {
      expr = hostedIn (np.coercedTo np.str (_: { a = 1; }) owedCopy) { a = 7; };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `s[.]y' is not of type `[(]attribute set of signed integer[)] or string convertible to it'[.] TypeError: the merged value is outside the domain of `attrsOf'$";
      };
    };
    test-a-coercedTo-from-int-over-a-copy-in-a-gen-evaluated-host-refuses-as-at-the-root = {
      expr = hostedIn (np.coercedTo np.int (i: { a = i; }) owedCopy) 7;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `s[.]y' is not of type `[(]attribute set of signed integer[)] or signed integer convertible to it'[.] TypeError: the merged value is outside the domain of `attrsOf'$";
      };
    };
    test-an-attrsOf-coercedTo-over-a-copy-in-a-gen-evaluated-host-refuses-with-gens-prefix = {
      expr = hostedIn (np.attrsOf (np.coercedTo np.str (_: { a = 7; }) owedCopy)) { k = "x"; };
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `s[.]y[.]k' is not of type `[(]attribute set of signed integer[)] or string convertible to it'[.] TypeError: the merged value is outside the domain of `attrsOf'$";
      };
    };
    # A value no member takes, the copy not its cause: the root's text for the same type, its files named and its values
    # not (gen's checked fold names a value only where the engine is known to have read it; nixpkgs prints the value).
    # The root twin of each is pinned beside it.
    test-an-either-with-the-copy-first-in-a-gen-evaluated-host-refuses-a-value-neither-member-takes = {
      expr = hostedIn (np.either owedCopy np.str) 5;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `s[.]y' is not of type `[(]attribute set of signed integer[)] or string', in `<unknown-file>'$";
      };
    };
    test-an-either-with-the-copy-first-at-the-root-refuses-a-value-neither-member-takes = {
      expr = rootIn (np.either owedCopy np.str) 5;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `y' is not of type `[(]attribute set of signed integer[)] or string', in `<unknown-file>'$";
      };
    };
    test-a-nullOr-copy-in-a-gen-evaluated-host-refuses-a-string = {
      expr = hostedIn (np.nullOr owedCopy) "s";
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `s[.]y' is not of type `null or [(]attribute set of signed integer[)]', in `<unknown-file>'$";
      };
    };
    test-a-nullOr-copy-at-the-root-refuses-a-string = {
      expr = rootIn (np.nullOr owedCopy) "s";
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `y' is not of type `null or [(]attribute set of signed integer[)]', in `<unknown-file>'$";
      };
    };
    # The poison control: the poisoned field read directly throws, so a cell that forced it would show it.
    test-the-poisoned-field-throws-when-read = {
      expr = poisoned.emptyValue;
      expectedError = {
        type = "ThrownError";
        msg = "^poisoned field forced$";
      };
    };
  };
}
