# THE RECURSIVE UNION'S REFUSALS, as the engine raises them without held answers, over nixpkgs' toml value type (`pkgs.formats.toml`'s, under
# `addCheck … isAttrs` where Home Manager declares it) and the shapes beside it. The value-node walk reads the answers a
# re-homed record holds (`homedTypeAnswers`, `lib/interface.nix`) in place of a predicate per node, and homes a key's
# element once where homing returns it unchanged; no refusal moves with either:
#   - e1, e2, e4 and e7 are pinned-string regression guards on refusal paths the held answers do not reach (the union's
#     member judgement, the root's refinement, the ad-hoc member's rule). The two type-error texts are pinned on their
#     head and tail: the middle is nixpkgs' description of the self-referential type, which no change here writes.
#   - e6 names the key: a homing refusal under the key walk's attribute-keyed arm is raised by the per-key `homedAt` at
#     `loc.k`. Red: hoisting that call with the container's `loc` names `h."[definition 1-entry 1]"`.
#   - l2 is the laziness of a held answer: an option whose held answer refuses (a member stating the engine's field in a
#     shape it does not write), read where no value-node reader asks it, refuses with its own type error, as without held answers.
#     Red: forcing the answer where the record is built raises the held-answer refusal in its place.
{ nixpkgsLib, genMerge, ... }:
let
  gm = genMerge;
  np = nixpkgsLib.types;
  t = gm.types;
  toml =
    let
      v =
        np.oneOf [
          np.bool
          np.int
          np.float
          np.str
          np.path
          (np.attrsOf v)
          (np.listOf v)
        ]
        // {
          description = "TOML value";
        };
    in
    v;
  wrapped = np.addCheck toml builtins.isAttrs;
  opt =
    type: defs:
    builtins.deepSeq
      (gm.evalModuleTree { } (
        [ { options.h = gm.mkOption { inherit type; }; } ] ++ map (d: { config.h = d; }) defs
      )).config.h
      null;
  sub = t.submodule { options.x = gm.mkOption { type = t.int; }; };
  # a hand-rolled forwarding container over a gen nesting type, whose rebuild drops its element: homing refuses it
  fwd = nixpkgsLib.mkOptionType {
    name = "fwd";
    check = _: true;
    merge = loc: defs: sub.merge loc defs;
    nestedTypes.elemType = sub;
    inherit (sub) getSubOptions getSubModules;
    substSubModules = _: sub;
  };
  leaves = "boolean or signed integer or floating point number or string or absolute path";
  notToml = at: {
    type = "ThrownError";
    msg = "^gen-merge: a definition for option `${at}' is not of type `${leaves} or attribute set of [(]${leaves} or attribute set of [(].* or …', in `<unknown-file>'$";
  };
in
{
  flake.testsError.union-fold = {
    # (e1) a function value at a nested toml node
    test-a-function-at-a-nested-toml-node-is-refused = {
      expr = opt wrapped [ { a.b = x: x; } ];
      expectedError = notToml "h[.]a[.]b";
    };
    # (e2) a list at the root, which the refinement reads as no attribute set
    test-a-list-at-the-refined-root-is-refused = {
      expr = opt wrapped [ [ 1 ] ];
      expectedError = notToml "h";
    };
    # (e4) definitions no single member takes, across the union's chain
    test-conflicting-definitions-across-the-union-are-refused-whole = {
      expr = opt wrapped [
        { a.b = 1; }
        { a.b = "x"; }
      ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: option `h[.]a[.]b' has definitions no single `either' member accepts [(]`either' refuses them whole: The option `h[.]a[.]b` is neither a value of type `boolean or signed integer or floating point number or string` nor `absolute path`, Definition values: ?\n- In `<unknown-file>': \"x\"\n- In `<unknown-file>': 1; `attrsOf' rejects <unknown-file>, <unknown-file>; `listOf' rejects <unknown-file>, <unknown-file>[)]$";
      };
    };
    # (e6) a homing refusal under the key walk's attribute-keyed arm names the key
    test-a-homing-refusal-under-the-key-walk-names-the-key = {
      expr = opt (t.listOf (t.attrsOf fwd)) [ [ { k.x = 1; } ] ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: `evalModuleTree' at option `h[.]\"\\[definition 1-entry 1\\]\"[.]k': the option type `fwd' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], and it cannot thread the evaluation to that nested tree here[.] Use attrsOf, lazyAttrsOf, listOf, nullOr, either or oneOf; or, bound in gen's own evaluation rather than through `mkOptionType', a container whose `substSubModules' rebuild states its element and whose `check' does not read the nested tree; or state `declaresNesting = false' on the type and take the stated price: a nested tree it forwards to is then evaluated standalone$";
      };
    };
    # (e7) an ad-hoc `// { check }` member inside a re-homed union
    test-an-ad-hoc-member-of-a-re-homed-union-is-refused-by-its-rule = {
      expr = opt (np.either ((np.listOf np.int) // { check = _: true; }) sub) [ 1.5 ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: the option `h' has a type `list of signed integer' that uses an ad-hoc `type // \\{ check = \\.\\.\\.; \\}' override, which the v2 merge protocol refuses; state the check with `addCheck' instead$";
      };
    };
    # (l2) a held answer that refuses is not forced where the record is built: the option refuses with its type error
    test-a-held-answer-that-refuses-is-not-forced-by-the-fold = {
      expr = opt (
        let
          v = np.either (np.str // { homedTypeAnswers = { }; }) (np.either (np.attrsOf v) (np.listOf v));
        in
        v
      ) [ 1 ];
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `h' is not of type `string or [(]attribute set of [(]string or [(]attribute set of [(].* or …', in `<unknown-file>'$";
      };
    };
  };
}
