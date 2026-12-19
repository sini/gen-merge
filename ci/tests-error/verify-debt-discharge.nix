# THE VERIFY DEBT OF A STOCK SUBMODULE GEN EVALUATED, DISCHARGED ONCE (ADR-0039: "a fold owes the declarations it
# has folded"). On the replacement bar's bridge (`modules-sh-lib.nix`) nixpkgs' `submoduleWith` evaluates its nested
# configuration on gen's engine, whose fold judges every `//` copy there as the root judges it; so the guard a stock
# submodule carries (`guardedSubmodule`, `lib/interface.nix`) serves that configuration as folded, and a refusal
# below it is the root's own. Each cell is one request on the bridge, a stock submodule `s` hosting the option `y`;
# `../tests/verify-debt-discharge.nix` holds the values served and the poison controls that are served. Nested in
# nixpkgs' own engine the guard stays (`carriage-and-verify.nix`, its "rejected by the copy" cells untouched).
# Which defect each cell answers to, each seeded alone:
#   guard-everywhere  the guard refolds a configuration gen evaluated (the discharge undone): the override and `either`
#                     cells give the guard's "rejected by the copy" in place of the root's refusal, and the source
#                     cell loses the definition's file
#   verify-skipped    a copy's `verify` is not applied by gen's nested fold (`replacesVerify` answers false): every
#                     `vcopy-*` refusal below is served instead
#   forced-unread     the discharge forces a copied record's fields its fold never reads (`emptyValue`): the poisoned
#                     refusal gives the poison's text
#   poison-inert      the poisoned field no longer throws: the poison control is served (it is the instrument's control)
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
