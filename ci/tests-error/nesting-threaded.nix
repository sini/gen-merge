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
  inherit (H) force gm t;
in
{
  # The import refusal at both of its doors, and the fuel
  # refusal at the engine's. The engine's names `evalModuleTree` and the option; `mkOptionType`'s
  # names that door. Each names the container and what in it declared the element.
  # `ci/tests/nesting-threaded.nix` pins that each is catchable. The one `submodule` row of U2-o
  # (a lax tree inside a `submodule`, whose child evaluates in the submodule's called mode) keeps
  # today's literal, and the `$` is load-bearing: a message with a suffix fails it.
  flake.testsError.nesting-threaded =
    let
      np = nixpkgsLib.types;
      sub = t.submodule { options.x = gm.mkOption { type = t.int; }; };
      # A record built through gen's own `mkOptionType` door whose fold is its rebuild's.
      coherentDoor =
        let
          ySub = np.submodule { options.x = nixpkgsLib.mkOption { type = np.int; }; };
          self = gm.mkOptionType {
            name = "coherent";
            check = builtins.isAttrs;
            merge = loc: defs: ySub.merge loc defs;
            inherit (ySub) getSubOptions;
            getSubModules = [ ];
            substSubModules = _: ySub;
            functor = nixpkgsLib.types.defaultFunctor "coherent" // {
              binOp = a: _: a;
              payload = { };
              type = _: self;
            };
          };
        in
        self;
      fanOut =
        l: r:
        nixpkgsLib.mkOptionType {
          name = "fanOut";
          check = x: l.check x || r.check x;
          merge =
            loc: defs: if builtins.all (d: l.check d.value) defs then l.merge loc defs else r.merge loc defs;
          nestedTypes = {
            left = l;
            right = r;
          };
          substSubModules = m: fanOut (l.substSubModules m) (r.substSubModules m);
        };
      # A stock submodule with a defaulted option: what nixpkgs gives it is `{ y = 7; }`.
      consumer = np.submodule {
        options.y = nixpkgsLib.mkOption {
          type = np.int;
          default = 7;
        };
      };
      opt =
        type: def:
        force
          (gm.evalModuleTree { } [
            {
              options.h = gm.mkOption { inherit type; };
              config.h = def;
            }
          ]).config.h;
      protocol = {
        inherit (sub) getSubOptions getSubModules;
        substSubModules = _: sub;
      };
      valueType = np.nullOr (
        np.oneOf [
          np.str
          (np.attrsOf valueType)
          (np.listOf valueType)
        ]
      );
      # The remedies are the ones that exist: the six, a container whose
      # rebuild threads, and the opt-out with its price.
      rule = "and it cannot thread the evaluation to that nested tree here[.] Use attrsOf, lazyAttrsOf, listOf, nullOr, either or oneOf; or, bound in gen's own evaluation rather than through `mkOptionType', a container whose `substSubModules' rebuild states its element and whose `check' does not read the nested tree; or state `declaresNesting = false' on the type and take the stated price: a nested tree it forwards to is then evaluated standalone$";
      # The option's value applied to `null`, forced: a function-valued option's body.
      call =
        type: def:
        force (
          (gm.evalModuleTree { } [
            {
              options.h = gm.mkOption { inherit type; };
              config.h = def;
            }
          ]).config.h
            null
        );
      # The verdict on a refined gen element under a threaded container and under its sibling.
      refinedElement = {
        type = "ThrownError";
        msg = "^gen-merge: a definition for option `h[.]a' is not of type `submodule', in `<unknown-file>'$";
      };
      # A hand-rolled forwarding container: its rebuild is `drop` where given, and otherwise
      # forwards the module list to its element, as nixpkgs' own containers do.
      fwdBy =
        drop: elem:
        nixpkgsLib.mkOptionType {
          name = "fwd";
          check = _: true;
          merge = loc: defs: elem.merge loc defs;
          nestedTypes.elemType = elem;
          inherit (elem) getSubOptions getSubModules;
          substSubModules = if drop != null then drop else (m: fwdBy null (elem.substSubModules m));
        };
      # The door and the option, as the caller named them.
      atEngine = "`evalModuleTree' at option `h': ";
      atImport = "`mkOptionType': ";
      # OQ1 arm (ii-a): the walk's offer refusal, opened with the caller's door.
      offered =
        door: name:
        "^gen-merge: ${door}the option type `${name}' offers a type declaring a gen nesting type to merge on [(]its functor payload's `elemType'[)] but states no element it carries; a payload says what a type merges on, not what it carries, so its fold would evaluate the nested tree standalone and nothing would say so[.] State the element in `nestedTypes[.]elemType' or a top-level `elemType', or state `declaresNesting = false' on the type and take that stated price$";
      # OQ2 arm (b): the disagreement between what a record carries and what it merges on.
      disagrees =
        name: what:
        "^gen-merge: ${atEngine}the option type `${name}' states its ${what} in a carrying spelling and offers a different one to merge on in its functor payload's `elemType'; it would carry one type and merge on another, so no reading of it is the type it states[.] State the same type in both$";
      # nixpkgs' `types.json` shape, built once per call: two calls are two distinct constructions
      # of one shape, each with a self-referential `description`.
      json =
        _:
        let
          v = np.nullOr (
            np.oneOf [
              np.str
              (np.attrsOf v)
              (np.listOf v)
            ]
          );
        in
        v;
      # A strict tree record, built once per call: two calls are two distinct constructions.
      tree = _: (gm.evalModuleTree { } [ { options.a = gm.mkOption { type = t.int; }; } ]).type;
    in
    {
      # A merge over no definitions is at its `loc`: an option of the tree it
      # merges, used and never defined, is named at the host's loc, as nixpkgs names `h.u'.
      test-a-merge-over-no-definitions-names-the-hosts-loc = {
        expr =
          let
            g = t.submodule { options.u = gm.mkOption { type = t.int; }; };
          in
          force
            (nixpkgsLib.evalModules {
              modules = [
                {
                  options.h = nixpkgsLib.mkOption {
                    type = nixpkgsLib.mkOptionType {
                      name = "zero";
                      inherit (g) check;
                      merge = loc: _: g.merge loc [ ];
                      nestedTypes.elemType = g;
                    };
                  };
                }
                { config.h = { }; }
              ];
            }).config.h.u;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `h[.]u' is used but not defined$";
        };
      };
      # F2 α (M3): a rebuild that drops its argument does not bring the threaded element back marked
      # (`threadsAt`), and would reach the tree through the bridge, so it is refused by name (one
      # that forwards it threads: `ci/tests/nesting-threaded.nix`, `nesting-threaded-rehome`).
      # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { x = 1; }; this pins the refusal, not a verdict that it is right.
      test-a-rebuild-that-drops-its-element-is-refused-by-name = {
        expr = opt (fwdBy (_: sub) sub) { x = 1; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `fwd' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
        };
      };
      # A record stating `carries` and no `substructure`: the walk reads its carried element (gen's), the
      # forward step reads its `nestedTypes.elemType` (`int`), so no level forms there, and the chain is
      # refused by name as it was before `levelOf` read FACTS: FACTS are threaded only by `nestedTypes` key,
      # where `declaredWrapped` reads `nestedTypes`, never by position.
      # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { a = 1; }; this pins the refusal, not a verdict that it is right.
      test-a-carried-element-the-forward-step-does-not-read-is-refused-by-name = {
        expr = opt (np.uniq ((np.lazyAttrsOf np.int) // { carries.element = sub; })) { a = 1; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `unique' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
        };
      };
      # A fan-out container hands the marker to every position it rebuilds, so a SIBLING
      # of the threaded element that substitutes a module set would get the marker in place of the
      # set nixpkgs leaves it. It is judged on the ORIGINAL record (its own `substSubModules` over
      # the marker answers non-null), whatever its rebuild then says: one that relabels the list,
      # one whose rebuild drops `getSubModules`, and one that stores the list as its value.
      # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { y = 7; }; this pins the refusal, not a verdict that it is right.
      test-a-sibling-that-relabels-the-module-list-is-refused-by-name = {
        expr = opt (np.uniq (
          fanOut (np.listOf sub) (
            consumer
            // {
              substSubModules =
                m: consumer.substSubModules (map (nixpkgsLib.setDefaultModuleLocation "relabel") m);
            }
          )
        )) { };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `unique' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
        };
      };
      # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { y = 7; }; this pins the refusal, not a verdict that it is right.
      test-a-sibling-whose-rebuild-drops-its-module-set-is-refused-by-name = {
        expr = opt (np.uniq (
          fanOut (np.listOf sub) (
            consumer // { substSubModules = m: consumer.substSubModules m // { getSubModules = null; }; }
          )
        )) { };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `unique' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
        };
      };
      # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves 1; this pins the refusal, not a verdict that it is right.
      test-a-sibling-that-stores-the-module-list-is-refused-by-name = {
        expr = builtins.length (opt (fanOut (np.listOf sub) np.deferredModule) { }).imports;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `fanOut' declares a gen nesting type as an element [(]its `nestedTypes[.]left'[)], ${rule}";
        };
      };
      # A sibling stating no module set is not asked by the walk, so its override
      # dereferencing the stock rebuild's `null` is never called; a stock `either` as the element is
      # then refused by name as it is beside any sibling (`nesting-threaded-rehome` serves the gen
      # ones).
      # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { x = 1; }; this pins the refusal, not a verdict that it is right.
      test-a-stock-either-beside-a-sibling-stating-no-module-set-is-refused-by-name = {
        expr =
          let
            readsNull =
              a:
              a
              // {
                merge = loc: defs: a.merge loc (builtins.tail defs);
                substSubModules = m: readsNull (a.substSubModules m);
              };
          in
          opt (np.coercedTo (readsNull np.int) (_: throw "coerced") (np.either sub np.str)) { x = 1; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `coercedTo' declares a gen nesting type as an element [(]its `nestedTypes[.]finalType'[)], ${rule}";
        };
      };
      # OPEN DEFECTS (the owner's parity-defect rule, 2026-10-09, rule 1; ruled
      # 2026-10-10): nixpkgs serves each of these, a foreign `either` or `oneOf` holding a gen
      # submodule below a container that does not thread; the value twin is
      # `ci/tests/nesting-threaded.nix`, `nesting-threaded-open-defects`.
      test-a-foreign-either-below-coercedTo-is-refused-by-name = {
        expr = opt (np.coercedTo np.int (_: throw "coerced") (np.either sub np.str)) { x = 1; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `coercedTo' declares a gen nesting type as an element [(]its `nestedTypes[.]finalType'[)], ${rule}";
        };
      };
      test-a-foreign-oneOf-below-coercedTo-is-refused-by-name = {
        expr = opt (np.coercedTo np.int (_: throw "coerced") (
          np.oneOf [
            np.str
            np.bool
            sub
          ]
        )) { x = 1; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `coercedTo' declares a gen nesting type as an element [(]its `nestedTypes[.]finalType'[)], ${rule}";
        };
      };
      # The same refusal where the gen element sits deep, or behind a copy of a self-referential type: the walk
      # that finds it is the one whose answer a homed record holds (`homedAt`), and none of these is answered by it.
      test-a-foreign-either-twenty-deep-below-coercedTo-is-refused-by-name = {
        expr =
          let
            nest = k: ty: if k == 0 then ty else nest (k - 1) (np.listOf ty);
            val = k: v: if k == 0 then v else [ (val (k - 1) v) ];
          in
          opt (np.coercedTo np.int (_: throw "coerced") (nest 20 (np.either sub np.str))) (val 20 { x = 1; });
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `coercedTo' declares a gen nesting type as an element [(]its `nestedTypes[.]finalType'[)], ${rule}";
        };
      };
      test-a-toml-copy-holding-a-gen-element-below-coercedTo-is-refused-by-name = {
        expr =
          let
            tc = np.toml // {
              nestedTypes = np.toml.nestedTypes // {
                extra = sub;
              };
            };
          in
          opt (np.coercedTo np.int (_: throw "coerced") (np.listOf tc)) [ { a = 1; } ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `coercedTo' declares a gen nesting type as an element [(]its `nestedTypes[.]finalType'[)], ${rule}";
        };
      };
      test-a-union-copy-holding-a-gen-element-as-its-own-element-is-refused-by-name = {
        expr =
          let
            rt = np.either np.str (np.attrsOf rp);
            rp = rt // {
              nestedTypes = {
                left = sub;
                right = np.str;
              };
            };
          in
          opt (np.coercedTo np.int (_: throw "coerced") rt) "s";
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `coercedTo' declares a gen nesting type as an element [(]its `nestedTypes[.]finalType'[)], ${rule}";
        };
      };
      test-a-foreign-either-below-uniq-is-refused-by-name = {
        expr = opt (np.uniq (np.either sub np.str)) { x = 1; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `unique' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
        };
      };
      test-a-foreign-oneOf-below-uniq-is-refused-by-name = {
        expr = opt (np.uniq (
          np.oneOf [
            np.str
            np.bool
            sub
          ]
        )) { x = 1; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `unique' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
        };
      };
      test-a-foreign-either-below-a-listOf-below-coercedTo-is-refused-by-name = {
        expr = opt (np.coercedTo np.int (_: throw "coerced") (np.listOf (np.either sub np.str))) [
          { x = 1; }
        ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `coercedTo' declares a gen nesting type as an element [(]its `nestedTypes[.]finalType'[)], ${rule}";
        };
      };
      # A consumer the declarations do not show reads the marker as modules and meets its import,
      # which refuses by name: never an empty module folded silently.
      # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { y = 7; }; this pins the refusal, not a verdict that it is right.
      test-an-undeclared-consumer-meets-the-marker-and-is-refused-by-name = {
        expr = opt (
          let
            hid =
              e: h:
              nixpkgsLib.mkOptionType {
                name = "hid";
                check = builtins.isAttrs;
                merge = loc: defs: h.merge loc defs;
                nestedTypes.elemType = e;
                substSubModules = m: hid (e.substSubModules m) (h.substSubModules m);
              };
          in
          hid sub consumer
        ) { };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `hid' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
        };
      };
      # nixpkgs mounts a type as its rebuild at the option's ROOT only. Below a union, which states
      # no module set, it folds the member by the member's own merge, so gen does not rebuild it
      # there: it is refused by name, never served by a rebuild nixpkgs does not take.
      # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves "OWN-MERGE"; this pins the refusal, not a verdict that it is right.
      test-a-member-below-a-union-is-not-mounted-as-its-rebuild = {
        expr = opt (np.either np.int (
          nixpkgsLib.mkOptionType {
            name = "own";
            check = builtins.isAttrs;
            merge = _: _: "OWN-MERGE";
            getSubModules = [ ];
            substSubModules = _: np.submodule { options.x = gm.mkOption { type = t.int; }; };
            nestedTypes.elemType = sub;
          }
        )) { x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `own' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
        };
      };
      # A root whose rebuild is not an option type (`mkOptionType`'s default `m: null`) is not
      # mounted as one. Parity refusal: nixpkgs aborts (`expected a set but found null`).
      test-a-root-whose-rebuild-is-not-a-type-is-refused-by-name = {
        expr = opt (nixpkgsLib.mkOptionType {
          name = "nullsub";
          check = builtins.isAttrs;
          merge = nixpkgsLib.mergeOneOption;
          getSubModules = [ ];
          nestedTypes.elemType = sub;
        }) { x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `nullsub' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
        };
      };
      # A root stating a module set with NO gen element whose rebuild is not an option type
      # is refused by name, where nixpkgs aborts on the null type it mounts.
      test-a-root-with-no-gen-element-whose-rebuild-is-not-a-type-is-refused-by-name = {
        expr = opt (nixpkgsLib.mkOptionType {
          name = "nullsub";
          check = builtins.isAttrs;
          merge = nixpkgsLib.mergeOneOption;
          getSubModules = [ ];
        }) { x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `nullsub' states a module set [(]`getSubModules'[)], and its `substSubModules' rebuild over that set is not an option type[.]";
        };
      };
      # The same root whose rebuild is a functor returning no function (gen-prelude's `applicability`
      # answers false) is refused by name too, where calling it aborts uncatchably in both engines.
      test-a-root-whose-rebuild-is-a-functor-returning-no-function-is-refused-by-name = {
        expr = opt (nixpkgsLib.mkOptionType {
          name = "fnsub";
          check = builtins.isAttrs;
          merge = nixpkgsLib.mergeOneOption;
          getSubModules = [ ];
          substSubModules = {
            __functor = _: 5;
          };
        }) { x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `fnsub' states a module set [(]`getSubModules'[)], and its `substSubModules' rebuild over that set is not an option type[.]";
        };
      };
      # A copy of a built nixpkgs submodule, its rebuild rewritten to such a functor, the same.
      test-a-submodule-copy-whose-rebuild-is-a-functor-returning-no-function-is-refused-by-name = {
        expr = opt (
          np.submodule { options.x = nixpkgsLib.mkOption { type = np.int; }; }
          // {
            substSubModules = {
              __functor = _: 5;
            };
          }
        ) { x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `submodule' states a module set [(]`getSubModules'[)], and its `substSubModules' rebuild over that set is not an option type[.]";
        };
      };
      # A door record stating a module set whose rebuild is not an option type is refused by
      # name, where nixpkgs aborts on the null type it mounts.
      test-a-door-root-whose-rebuild-is-not-a-type-is-refused-by-name = {
        expr = opt (
          (
            let
              self = gm.mkOptionType {
                name = "nullsub";
                check = builtins.isAttrs;
                merge = _: _: "OWN-MERGE";
                getSubOptions = _: { };
                getSubModules = [ ];
                substSubModules = _: null;
                functor = nixpkgsLib.types.defaultFunctor "nullsub" // {
                  binOp = a: _: a;
                  payload = { };
                  type = _: self;
                };
              };
            in
            self
          )
        ) { x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `nullsub' states a module set [(]`getSubModules'[)], and its `substSubModules' rebuild over that set is not an option type[.]";
        };
      };
      # A door record stating a v2 merge beside a plain `check` over a module set has its check
      # ride on the mount, as a foreign root's does: what the check rejects is refused.
      test-a-door-root-with-an-adhoc-check-refuses-what-it-rejects = {
        expr = opt (
          let
            ySub = np.submodule { options.x = nixpkgsLib.mkOption { type = np.int; }; };
            self = gm.mkOptionType {
              name = "adhoc";
              check = v: builtins.isAttrs v && v.x != 2;
              inherit (ySub) merge getSubOptions;
              getSubModules = [ ];
              substSubModules = _: ySub;
              functor = nixpkgsLib.types.defaultFunctor "adhoc" // {
                binOp = a: _: a;
                payload = { };
                type = _: self;
              };
            };
          in
          self
        ) { x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h' is not of type `submodule', in `<unknown-file>'$";
        };
      };
      # A door record stating `verify` is a gen leaf, never mounted: a refinement over a gen
      # submodule (gen-schema's `refined` shape) still refuses what it rejects under a gen container.
      test-a-door-record-stating-verify-keeps-its-refinement-under-a-gen-container = {
        expr = opt (t.attrsOf (
          let
            self = gm.mkOptionType (
              builtins.removeAttrs sub [
                "functor"
                "typeMerge"
                "__mint"
              ]
              // {
                verify = v: if (v.x or 0) > 5 then null else "x must exceed 5";
                functor = {
                  name = "refined<submodule>";
                  type = _: self;
                  payload = null;
                  binOp = _: _: null;
                };
              }
            );
          in
          self
        )) { a.x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h[.]a' is not of the expected type: x must exceed 5";
        };
      };
      # A door record's own `check` rides on its rebuild under a gen container, so the
      # definition it rejects is refused, where nixpkgs' fix-up erases the check.
      test-a-door-root-s-own-check-rides-on-its-rebuild-under-a-gen-container = {
        expr = opt (t.attrsOf (
          (
            let
              self = gm.mkOptionType {
                name = "strict";
                check = v: builtins.isAttrs v && v ? z;
                merge = _: _: "OWN-MERGE";
                getSubOptions = _: { };
                getSubModules = [ ];
                substSubModules = _: np.submodule { options.x = nixpkgsLib.mkOption { type = np.int; }; };
                functor = nixpkgsLib.types.defaultFunctor "strict" // {
                  binOp = a: _: a;
                  payload = { };
                  type = _: self;
                };
              };
            in
            self
          )
        )) { a.x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h[.]a' is not of type";
        };
      };
      # A crossed door record passed through the door again outside the class keeps the
      # `mount` its first crossing stated (`importedSubstructure` copies `substructure`), so the
      # class is re-tested where the mark is read (`crossedRoot`): under a gen container, gen-schema's
      # `refined` derivation of it still refuses what its refinement rejects.
      test-a-re-doored-refined-door-record-keeps-its-refinement-under-a-gen-container = {
        expr = opt (t.attrsOf (
          let
            self = gm.mkOptionType (
              builtins.removeAttrs coherentDoor [
                "functor"
                "typeMerge"
                "__mint"
              ]
              // {
                verify = v: if builtins.isAttrs v && (v.x or 0) > 5 then null else "x must exceed 5";
                functor = {
                  name = "refined<coherent>";
                  type = _: self;
                  payload = null;
                  binOp = _: _: null;
                };
              }
            );
          in
          self
        )) { a.x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h[.]a' is not of the expected type: x must exceed 5$";
        };
      };
      # The same stale mark under an ad-hoc `// { check }` over a crossed door record: under a
      # gen container the override's check still refuses what it rejects, because the mount's
      # carriage is built from the record handed in (`mountOf`), never from its first crossing.
      test-an-adhoc-override-of-a-door-record-keeps-its-refusal-under-a-gen-container = {
        expr = opt (t.attrsOf (coherentDoor // { check = v: builtins.isAttrs v && v ? z; })) { a.x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h[.]a' is not of type";
        };
      };
      # The record's own `check` rides on the root's rebuild, so an `addCheck`
      # over a stock submodule root still refuses the definition it rejects.
      test-a-root-s-own-check-rides-on-its-rebuild = {
        expr = opt (np.addCheck (np.submodule {
          freeformType = np.attrsOf np.int;
        }) (v: !(v ? z))) { z = 3; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h' is not of type `open submodule of attribute set of signed integer'";
        };
      };
      # The record's own `check` rides on a rebuild that is gen's own type too, so an
      # `addCheck` over a root whose rebuild is a gen submodule still refuses what it rejects.
      test-a-root-s-own-check-rides-on-a-gen-rebuild = {
        expr = opt (np.addCheck (nixpkgsLib.mkOptionType {
          name = "ownG";
          check = builtins.isAttrs;
          merge = nixpkgsLib.mergeOneOption;
          getSubModules = [ ];
          substSubModules = _: t.submodule { options.x = gm.mkOption { type = t.int; }; };
        }) (v: (v.x or 9) > 5)) { x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h' is not of type `submodule'";
        };
      };
      # The check rides on the rebuild of a payload-null copy of a freeform submodule too,
      # so the definition the `addCheck` rejects is refused, where nixpkgs' fix-up erases the check.
      test-a-copied-freeform-submodule-root-s-own-check-rides-on-its-rebuild = {
        expr = opt (np.addCheck (
          let
            ff = np.submodule { freeformType = np.attrsOf sub; };
          in
          nixpkgsLib.mkOptionType {
            name = "submodule";
            inherit (ff)
              check
              merge
              getSubOptions
              getSubModules
              substSubModules
              nestedTypes
              emptyValue
              description
              ;
          }
        ) (v: v ? k)) { q.x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h' is not of type `open submodule of attribute set of [(]submodule[)]'";
        };
      };
      # A rebuild stating a `merge` but no `check` is no option type, refused by name.
      test-a-root-whose-rebuild-states-no-check-is-refused-by-name = {
        expr = opt (nixpkgsLib.mkOptionType {
          name = "nocheck";
          check = builtins.isAttrs;
          merge = nixpkgsLib.mergeOneOption;
          getSubModules = [ ];
          substSubModules = _: { merge = nixpkgsLib.mergeOneOption; };
        }) { x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `nocheck' states a module set [(]`getSubModules'[)], and its `substSubModules' rebuild over that set is not an option type[.]";
        };
      };
      # An ad-hoc `check` on a copied submodule rides on the mount, which would otherwise erase
      # it silently: what it rejects is refused by the checked fold.
      test-an-adhoc-check-on-a-copied-submodule-root-refuses-what-it-rejects = {
        expr = opt (
          let
            r = np.submodule { options.x = gm.mkOption { type = t.int; }; };
          in
          nixpkgsLib.mkOptionType {
            name = "submodule";
            inherit (r)
              check
              merge
              getSubOptions
              getSubModules
              substSubModules
              nestedTypes
              emptyValue
              description
              ;
          }
          // {
            check = v: v.x > 5;
          }
        ) { x = 2; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h' is not of type `submodule'";
        };
      };
      # A rebuild whose marked element is stated, but beside a position that CONSUMED the marker
      # (a copied submodule, which now states the marker as its module set), is not the container
      # nixpkgs merges with: threading it would fold the copy as an empty module and drop its
      # defaulted option, silently. The record states no module set to be mounted over, so it is
      # refused by name.
      # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { y = 7; }; this pins the refusal, not a verdict that it is right.
      test-a-rebuild-beside-a-consumed-marker-is-refused-by-name = {
        expr =
          let
            pair =
              l: r:
              nixpkgsLib.mkOptionType {
                name = "pair";
                check = x: l.check x || r.check x;
                merge =
                  loc: defs: if builtins.all (d: l.check d.value) defs then l.merge loc defs else r.merge loc defs;
                nestedTypes = {
                  left = l;
                  right = r;
                };
                substSubModules = m: pair (l.substSubModules m) (r.substSubModules m);
              };
            s = np.submodule {
              options.y = nixpkgsLib.mkOption {
                type = np.int;
                default = 7;
              };
            };
            copy = nixpkgsLib.mkOptionType {
              name = "submodule";
              inherit (s)
                check
                merge
                getSubOptions
                getSubModules
                substSubModules
                nestedTypes
                emptyValue
                description
                ;
            };
          in
          opt (np.uniq (pair (np.listOf sub) copy)) { };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `unique' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
        };
      };
      # A record whose `substSubModules` is null beside a null `getSubModules` is valid nixpkgs
      # (it never calls the field), so it is not called: it rebuilds nothing and states no module
      # set to be mounted over as nixpkgs' `fixupOptionType` mounts one, so it is refused by name.
      # (A record that does state one is mounted so and gives nixpkgs' value,
      # `ci/tests/nesting-threaded.nix`, `nesting-threaded-parity-residue`.)
      # ★ OPEN DEFECT (parity-defect rule 1): nixpkgs serves { x = 1; }; this pins the refusal, not a verdict that it is right.
      test-a-null-rebuild-is-refused-by-name = {
        expr = opt (
          let
            s = np.submodule { options.x = gm.mkOption { type = t.int; }; };
          in
          nixpkgsLib.mkOptionType {
            name = "submodule";
            inherit (s)
              check
              merge
              getSubOptions
              emptyValue
              description
              ;
            getSubModules = null;
            substSubModules = null;
            nestedTypes.elemType = sub;
          }
        ) { x = 1; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h': the option type `submodule' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
        };
      };
      # Condition (2) (M4): `functionTo` folds its element inside the function it returns, where its
      # merge exposes no site, so a nested-tree read there is refused by name; a member that never
      # reads the tree (a string definition) still answers (`nesting-threaded-rehome`).
      test-a-tree-folded-where-the-merge-does-not-expose-it-is-refused-by-name = {
        expr = call (np.functionTo (t.either (tree null) t.str)) (_: {
          a = 1;
        });
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `h[.]<function body>': the option type `functionTo' folds its gen nesting element at a position its own merge does not expose when the option is merged [(]inside a value it returns, such as a function body[)], so that nested tree cannot be threaded into this evaluation[.] Declare the tree at a position the merge returns as a value, or state `declaresNesting = false' on the type and take the stated price: a nested tree it forwards to is then evaluated standalone$";
        };
      };
      # M8: the record's own `check` rides on the threaded fold, and the verdict names the
      # container. Over `attrsWith{placeholder}` the name is `attrsOf', as on the sibling.
      test-a-container-refinement-is-enforced-on-the-threaded-fold = {
        expr = opt (np.addCheck (np.attrsWith {
          elemType = sub;
          placeholder = "host";
        }) (_: false)) { a.x = 1; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h' is not of type `attrsOf', in `<unknown-file>'$";
        };
      };
      test-a-unique-refinement-is-enforced-on-the-threaded-fold = {
        expr = opt (np.addCheck (np.uniq sub) (_: false)) { x = 1; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h' is not of type `unique', in `<unknown-file>'$";
        };
      };
      # A rewrite over `unique` whose check reads the tree is evaluated on the value (the tree's
      # `check` is its module-value domain), so a passing one serves.
      test-a-unique-refinement-that-reads-the-tree-is-served = {
        expr =
          (gm.evalModuleTree { } [
            {
              options.h = gm.mkOption { type = np.addCheck (np.uniq (tree null)) (_: true); };
              config.h = {
                a = 1;
              };
            }
          ]).config.h;
        expected = {
          a = 1;
        };
      };
      # G1: a refinement on the ELEMENT under `unique` leaves a lambda in the compared slot, which is
      # never read as stock (`==` on a lambda is evaluator-dependent), so it is refused, never served.
      test-a-unique-over-a-refined-tree-union-is-refused = {
        expr = opt (np.unique { message = "m"; } (np.addCheck (t.either (tree null) t.str) (_: false))) {
          a = 1;
        };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h' is not of type `unique', in `<unknown-file>'$";
        };
      };
      # A `coercedTo` over a union holding the tree is served: the union's check reads only the value.
      test-a-coerced-to-over-a-tree-union-is-served = {
        expr =
          (gm.evalModuleTree { } [
            {
              options.h = gm.mkOption { type = np.coercedTo np.bool (_: null) (t.either (tree null) t.str); };
              config.h = {
                a = 1;
              };
            }
          ]).config.h;
        expected = {
          a = 1;
        };
      };
      # G2: a refinement on the threaded ELEMENT is carried as the engine's threaded site carries it,
      # so `attrsWith{placeholder}` and `attrListOf` refuse exactly as the sibling `attrsOf` does.
      test-an-element-refinement-is-carried-on-a-placeholder-attrs-with = {
        expr = opt (np.attrsWith {
          elemType = np.addCheck sub (_: false);
          placeholder = "host";
        }) { a.x = 1; };
        expectedError = refinedElement;
      };
      test-an-element-refinement-is-carried-on-an-attr-list-of = {
        expr = opt (np.attrListOf (np.addCheck sub (_: false))) { a.x = 1; };
        expectedError = refinedElement;
      };
      test-an-element-refinement-is-carried-on-the-sibling-attrs-of = {
        expr = opt (np.attrsOf (np.addCheck sub (_: false))) { a.x = 1; };
        expectedError = refinedElement;
      };
      test-an-element-refinement-that-reads-the-tree-is-refused-by-name = {
        expr = opt (np.attrsWith {
          elemType = np.addCheck (t.either (tree null) t.str) (_: false);
          placeholder = "host";
        }) { a.x = 1; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a definition for option `h[.]a' is not of type `${
            nixpkgsLib.escapeRegex (np.either (np.submodule { }) np.str).description
          }', in `<unknown-file>'$";
        };
      };
      test-a-hand-rolled-container-declaring-by-nested-types-is-refused-at-construction = {
        expr = force (
          gm.mkOptionType (
            {
              name = "fwd";
              merge = loc: defs: sub.merge loc defs;
              nestedTypes.elemType = sub;
            }
            // protocol
          )
        );
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `mkOptionType': the option type `fwd' declares a gen nesting type as an element [(]its `nestedTypes[.]elemType'[)], ${rule}";
        };
      };
      # The payload answers only what a type merges on (the 2026-09-25 ruling), so a record whose
      # payload is its only statement declares nothing; offering a nesting element there is
      # refused by name (OQ1 arm (ii-a)), at construction and at the engine alike.
      test-a-hand-rolled-container-offering-by-payload-is-refused-at-construction = {
        expr = force (
          gm.mkOptionType (
            {
              name = "fwd";
              merge = loc: defs: sub.merge loc defs;
              functor = {
                name = "fwd";
                payload.elemType = sub;
                binOp = _: _: null;
                type = _: null;
                wrapped = null;
              };
            }
            // protocol
          )
        );
        expectedError = {
          type = "ThrownError";
          msg = offered atImport "fwd";
        };
      };
      test-a-stock-container-stripped-of-its-nested-types-is-refused-at-the-engine = {
        expr = opt (np.listOf sub // { nestedTypes = { }; }) [ { x = 1; } ];
        expectedError = {
          type = "ThrownError";
          msg = offered atEngine "listOf";
        };
      };
      # The top-level `elemType` is a carrying spelling `statedRoles` reads, so a record stating
      # its element only there declares it.
      test-a-hand-rolled-container-declaring-by-top-level-elemType-is-refused-at-construction = {
        expr = force (
          gm.mkOptionType (
            {
              name = "fwd";
              merge = loc: defs: sub.merge loc defs;
              elemType = sub;
            }
            // protocol
          )
        );
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `mkOptionType': the option type `fwd' declares a gen nesting type as an element [(]its `elemType'[)], ${rule}";
        };
      };
      # OQ2 arm (b): a stock container whose payload offers one element and whose `nestedTypes`
      # states another is refused, never re-homed over either.
      test-a-container-whose-two-elements-disagree-is-refused-at-the-engine = {
        expr = opt (np.listOf np.str // { nestedTypes.elemType = sub; }) [ "a" ];
        expectedError = {
          type = "ThrownError";
          msg = disagrees "listOf" "element";
        };
      };
      test-a-union-whose-two-member-lists-disagree-is-refused-at-the-engine = {
        expr = opt (
          np.either np.int np.str
          // {
            nestedTypes = {
              left = sub;
              right = np.str;
            };
          }
        ) "a";
        expectedError = {
          type = "ThrownError";
          msg = disagrees "either" "members";
        };
      };
      # A tree is compared as every type is, and a disagreement over it is this refusal: a tree
      # stated over another element offered, and two trees constructed apart.
      test-a-container-stating-a-tree-and-offering-another-element-is-refused-at-the-engine = {
        expr = opt (np.listOf np.str // { nestedTypes.elemType = tree 1; }) [ "a" ];
        expectedError = {
          type = "ThrownError";
          msg = disagrees "listOf" "element";
        };
      };
      # The guard is symmetric: a tree OFFERED against another element stated is refused by name
      # too, and does not fall back to comparing the tree's `check` (M0 gate C2).
      test-a-container-offering-a-tree-and-stating-another-element-is-refused-at-the-engine = {
        expr = opt (np.listOf (tree 1) // { nestedTypes.elemType = np.str; }) [ { } ];
        expectedError = {
          type = "ThrownError";
          msg = disagrees "listOf" "element";
        };
      };
      test-two-constructions-of-a-tree-disagree-by-name = {
        expr = opt (np.listOf (tree 1) // { nestedTypes.elemType = tree 2; }) [ { } ];
        expectedError = {
          type = "ThrownError";
          msg = disagrees "listOf" "element";
        };
      };
      # The disagreement is judged whether or not the record would be re-homed: a container over
      # no nesting element whose two statements differ is refused with the same reason.
      test-a-non-nesting-container-whose-two-elements-disagree-is-refused-at-the-engine = {
        expr = opt (np.listOf np.str // { nestedTypes.elemType = np.int; }) [ "a" ];
        expectedError = {
          type = "ThrownError";
          msg = disagrees "listOf" "element";
        };
      };
      # Two separate constructions of a self-referential type are two elements: compared by their
      # `check` and `merge` closures, never whole, the disagreement is the named refusal and not an
      # uncatchable recursion through `description`.
      test-two-constructions-of-a-self-referential-element-disagree-by-name = {
        expr = opt (np.listOf (json 1) // { nestedTypes.elemType = json 2; }) [ "x" ];
        expectedError = {
          type = "ThrownError";
          msg = disagrees "listOf" "element";
        };
      };
      test-two-constructions-of-a-self-referential-member-disagree-by-name = {
        expr = opt (
          np.either (json 1) np.str
          // {
            nestedTypes = {
              left = json 2;
              right = np.str;
            };
          }
        ) "x";
        expectedError = {
          type = "ThrownError";
          msg = disagrees "either" "members";
        };
      };
      # The payload-side element is not compared whole, so a `type` it carries is never read.
      test-a-payload-element-s-type-is-not-read-to-judge-a-disagreement = {
        expr = opt (
          np.listOf (np.str // { type = throw "gen-merge test: the payload element's type was read"; })
          // {
            nestedTypes.elemType = np.int;
          }
        ) [ "a" ];
        expectedError = {
          type = "ThrownError";
          msg = disagrees "listOf" "element";
        };
      };
      test-an-unmarked-self-referential-element-is-refused-at-the-engine = {
        expr = opt (np.uniq valueType) "x";
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: cannot decide whether the option type `unique' declares a gen nesting type as an element: its type structure nests deeper than the walk's fuel [(]32[)], as a self-referential element does[.] Wrap the element in a recognised container [(]attrsOf, lazyAttrsOf, listOf, nullOr, either, oneOf[)], declare no gen nesting element, or state the answer with `declaresNesting = false' on the type$";
        };
      };
      test-a-lax-tree-inside-a-submodule-refuses-its-finding-as-today = {
        expr =
          (gm.evalModuleTree { } [
            {
              options.s = gm.mkOption {
                type = t.submodule {
                  options.t = gm.mkOption {
                    type =
                      (gm.evalModuleTree { check = false; } [ { options.x = gm.mkOption { type = t.int; }; } ]).type;
                  };
                };
              };
              config.s.t = {
                x = 1;
                bogus = 2;
              };
            }
          ]).config.s.t.x;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `s[.]t[.]bogus' is not declared by the nested tree that owns it$";
        };
      };
      # An identity override nixpkgs' mount keeps threads, so its definitions are built
      # by the foreign merge and a `declAt` read is refused BY NAME, never served empty (a
      # stated price). The served value and the stock control are `ci/tests/nesting-threaded.nix`.
      test-an-identity-override-nixpkgs-mount-keeps-refuses-its-addresses-by-name = {
        expr =
          let
            ids =
              a:
              a
              // {
                merge = loc: defs: a.merge loc defs;
                substSubModules = m: ids (a.substSubModules m);
              };
            s0 = t.submodule {
              options.x = gm.mkOption { type = t.int; };
              options.seen = gm.mkOption {
                type = t.listOf t.anything;
                default = [ ];
              };
            };
            recording = t.defineType (
              s0
              // {
                nests = s0.nests // {
                  entry = d: {
                    imports = [ (s0.nests.entry { inherit (d) file value; }) ];
                    config.seen = [ (d.declAt or null) ];
                  };
                  declAt = true;
                };
              }
            );
          in
          opt (ids (np.attrsOf recording)) { k.x = 1; };
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `declAt': option `h': the definition at `h[.]k' was built by the foreign merge of `attrsOf', which hands each definition only `[{] file; value; [}]' and states no declaring position, so it has no declaration address$";
        };
      };
    };
}
