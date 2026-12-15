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
  inherit (H)
    cfg
    fnResultMsg
    force
    gm
    readerSelfFn
    t
    withControl
    ;
in
{
  flake.testsError.nesting-keys = {
    # A container record copied to state a nested tree's `nests` is keyed by the
    # walk as a nested tree, while its fold is still a container's. The fold refuses by name rather than
    # read a container's value off a tree's record. (A RENAME reads as its fold: `name-tested-carriage`.)
    test-a-container-the-walk-keyed-as-a-tree-is-refused-by-name = {
      expr =
        force
          (gm.evalModuleTree { } [
            {
              options.o = gm.mkOption {
                type =
                  t.lazyAttrsOf (
                    t.attrsOf (t.submodule { options.x = gm.mkOption { type = t.int; }; })
                    // {
                      inherit (t.submodule { options.x = gm.mkOption { type = t.int; }; }) nests;
                    }
                  )
                  // {
                    name = "overRoot";
                  };
              };
            }
            {
              config.o = {
                foo.k.x = 1;
                bar.k.x = 2;
              };
            }
          ]).config.o.foo.k.x;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: `evalModuleTree': option `o[.]foo': its type `attrsOf' folds as a container, but the key walk keyed this position as a nested tree, so the two read the type's structure differently; a type record copied with `//' to state a nested tree [(]`nests'[)] over a container's fold reads as a nested tree to the walk[.] Build the type through the constructor of the fold it states$";
      };
    };
    # A consumer's stepped container whose fold narrows the site its
    # element's accessor forwards to `child` (here to the position alone) leaves the accessor unable
    # to state what the walk minted. The element's fold refuses by name rather than read the
    # answer's wrong kind, which would abort uncatchably.
    test-a-consumer-accessor-narrowing-the-site-is-refused-by-name =
      let
        narrowing =
          elemType:
          let
            split =
              _loc: defs:
              map (k: {
                step = [ k ];
                loc = [ k ];
                defs = builtins.concatMap (
                  d:
                  nixpkgsLib.optional (d.value ? ${k}) {
                    inherit (d) file;
                    value = d.value.${k};
                  }
                ) defs;
                type = elemType;
              }) (builtins.attrNames (builtins.foldl' (acc: d: acc // d.value) { } defs));
            foldWith =
              foldElement: loc: defs:
              builtins.listToAttrs (
                map (e: {
                  name = builtins.head e.step;
                  value = foldElement e;
                }) (split loc defs)
              );
          in
          t.defineType {
            name = "narrowing";
            inherit elemType split;
            carries.element = elemType;
            recarry = c: narrowing c.element;
            substructure = {
              declares = prefix: elemType.getSubOptions (prefix ++ [ "<name>" ]);
              modules = elemType.getSubModules or null;
              rebuild =
                m: narrowing (if elemType ? substSubModules then elemType.substSubModules m else elemType);
            };
            mergeDefs = {
              __functor = _: foldWith (e: gm.mergeDefs e.loc e.type e.defs);
              threaded =
                ev:
                foldWith (
                  e:
                  gm.mergeDefs e.loc (
                    e.type
                    // {
                      mergeDefs = e.type.mergeDefs.threaded (
                        ev
                        // {
                          position = ev.position ++ e.step;
                          child = site: ev.child { inherit (site) position; };
                        }
                      );
                    }
                  ) e.defs
                );
            };
          };
      in
      {
        expr =
          force
            (gm.evalModuleTree { } [
              {
                options.o = gm.mkOption {
                  type = narrowing (t.attrsOf (t.submodule { options.x = gm.mkOption { type = t.int; }; }));
                };
              }
              { config.o.foo.k.x = 1; }
            ]).config.o.foo.k.x;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree': option `foo': its type `attrsOf' folds as a container, but the evaluation accessor its fold was handed does not state what the key walk minted here: a container's threaded fold above it rebuilt or narrowed the site its accessor's `child' receives[.] Extend the accessor it was handed [(]`ev // [{] position = …; [}]`[)] and pass `child' its site whole$";
        };
      };
    # The guard arm: the child of an undefined, default-less union with a nesting
    # member refuses as a candidate, never with the merge record's "used but not defined", which
    # reading the fold's `typeDefs` off that record unguarded raises.
    test-an-undefined-union-childs-read-refuses-as-a-candidate = {
      expr =
        let
          r = genMergeCore.evalModuleTreeExposed {
            modules = [
              {
                options.o = gm.mkOption {
                  type = t.either (t.submodule { options.x = gm.mkOption { type = t.int; }; }) t.str;
                };
              }
            ];
          };
        in
        force
          (r._evaluation.get (genScope.mintNtaId {
            host = "module-tree";
            name = "nested";
            group = "[\"o\"]";
            key = "[]";
          }) "result").config;
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: `evalModuleTree': option `o': the fold of the tree holding it did not select a nested tree at this position [(]it folds as `string'[)], so this nested tree is a candidate and is never evaluated$";
      };
    };
  };
  # A foreign chain keyed by its stated step (a lazy `attrsWith` under `uniq`)
  # whose merge was overridden so that a key read holds no element of its own is refused by name
  # at the key read, naming the stated step and the override.
  flake.testsError.nesting-keys-foreign-chain =
    let
      np = nixpkgsLib.types;
      sub = t.submodule { options.x = gm.mkOption { type = t.int; }; };
      reshaped =
        g:
        let
          a = np.attrsWith {
            elemType = t.attrsOf sub;
            lazy = true;
            placeholder = "p";
          };
        in
        np.uniq (
          a
          // {
            merge = loc: defs: g (a.merge loc defs);
            substSubModules =
              m:
              let
                r = a.substSubModules m;
              in
              r // { merge = loc: defs: g (r.merge loc defs); };
          }
        );
      cfgOf =
        g:
        (gm.evalModuleTree { } [
          { options.o = gm.mkOption { type = reshaped g; }; }
          {
            config.o = {
              foo.k.x = 1;
              bar.k.x = 2;
            };
          }
        ]).config.o;
      refusal = at: {
        type = "ThrownError";
        msg = "^gen-merge: `evalModuleTree' at option `o[.]${at}': the option type `unique' states [(]its functors[)] that its gen element sits one key below it, under a lazy `attrsWith', and its merge did not fold that key's own element there: the merge was overridden, so the functor misstates it, and this tree cannot be keyed where it is read[.] Declare the element under a container whose merge is its constructor's, or state `declaresNesting = false' on the type and take the stated price: a nested tree it forwards to is then evaluated standalone$";
      };
    in
    {
      test-a-merge-folding-one-key-deeper-is-refused-at-the-key-read = {
        expr =
          force
            (cfgOf (r: {
              wrap = r;
            })).wrap.foo.k.x;
        expectedError = refusal "wrap";
      };
    };
  # A foreign chain with a second step below its lazy `attrsWith` refuses by the
  # level that holds the element. A `functionTo` below the lazy step folds its gen element inside
  # a function body that no level's split exposes, so it is refused as unexposed, as at the
  # option's own level. A merge that folds another key's tree at a node's key serves nixpkgs' value
  # (`tests.nesting-keys-foreign-chain-nested`).
  flake.testsError.nesting-keys-foreign-chain-nested =
    let
      np = nixpkgsLib.types;
      sub = t.submodule {
        options.a = gm.mkOption {
          type = t.int;
          default = 0;
        };
      };
      cfgOf =
        type: m:
        (gm.evalModuleTree { } [
          { options.s = gm.mkOption { inherit type; }; }
          m
        ]).config.s;
    in
    {
      test-a-functionTo-below-a-lazy-step-is-refused-as-unexposed = {
        expr =
          force
            (
              ((cfgOf (np.uniq (np.lazyAttrsOf (np.functionTo (t.attrsOf sub))))) {
                s.foo = _: { k.a = 1; };
              }).foo
                null
            ).k.a;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `s[.]foo[.]<function body>': the option type `unique' folds its gen nesting element at a position its own merge does not expose when the option is merged [(]inside a value it returns, such as a function body[)], so that nested tree cannot be threaded into this evaluation[.] Declare the tree at a position the merge returns as a value, or state `declaresNesting = false' on the type and take the stated price: a nested tree it forwards to is then evaluated standalone$";
        };
      };
      # Below `nullOr`, the lazy step is a level, and a `functionTo` below it with a
      # key-dependent sibling is refused as unexposed, as with no `nullOr` between them
      test-a-functionTo-below-a-lazy-step-under-nullOr-is-refused-as-unexposed = {
        expr =
          force
            (
              ((cfgOf (np.uniq (np.nullOr (np.lazyAttrsOf (np.functionTo (t.attrsOf sub)))))) (
                { config, ... }:
                {
                  s.foo = _: { k.a = 1; };
                  s.bar = if (config.s.foo null).k.a == 1 then (_: { k.a = 2; }) else (_: { });
                }
              )).foo
                null
            ).k.a;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: `evalModuleTree' at option `s[.]foo[.]<function body>': the option type `unique' folds its gen nesting element at a position its own merge does not expose when the option is merged [(]inside a value it returns, such as a function body[)], so that nested tree cannot be threaded into this evaluation[.] Declare the tree at a position the merge returns as a value, or state `declaresNesting = false' on the type and take the stated price: a nested tree it forwards to is then evaluated standalone$";
        };
      };
    };
  # The reads of a foreign chain below a node whose merge reshapes what each key
  # holds (`tests/_fixtures/foreign-chain-reshaped.nix`) that do not serve. A merge that decides
  # placement on its elements' values, read where the capture fold placed another element at the
  # key read, refuses the element its real fold reached, at that element's own loc (`vals`);
  # below a node holding a list, the element it read, whose own position the
  # capture gave another key's element, at that position (`own`). The rest do not serve, each an
  # open defect where nixpkgs serves (parity-defect rule 1): the
  # one-step level's refusals; a list the listOf level does not reach, which aborts
  # (`listLazyMkX`); a merge reading a field of an element's value that the capture fold's site
  # records lack, which aborts uncatchably (`mapVal*`, `filtVal*`); and the same merge reading the
  # field with a default, whose capture drops the element: not a moved read, so its refusal
  # (`other`) names an unexposed position.
  flake.testsError.nesting-keys-foreign-chain-reshaped =
    let
      fx = import ../tests/_fixtures/foreign-chain-reshaped.nix { inherit gm nixpkgsLib; };
      head = at: "^gen-merge: `evalModuleTree' at option `${at}': the option type `unique' ";
      one = at: {
        type = "ThrownError";
        msg = "${head at}states [(]its functors[)] that its gen element sits one key below it, under a lazy `attrsWith', and its merge did not fold that key's own element there";
      };
      other = at: {
        type = "ThrownError";
        msg = "${head at}folds its gen nesting element at a position its own merge does not expose";
      };
      vals = at: {
        type = "ThrownError";
        msg = "${head at}reads its elements' values in its merge, and over this evaluation's values it reached this element, placed at the key read or read while deciding placement, where the same merge over the definitions' sites holds another element at the key read, so no nested tree of this evaluation is this element's[.] Declare a merge whose placement does not read its elements' values";
      };
      own = at: {
        type = "ThrownError";
        msg = "${head at}reads its elements' values in its merge, and the same merge over the definitions' sites put another element at this element's own position, so no nested tree of this evaluation is this element's there[.] Declare a merge whose placement does not read its elements' values";
      };
      evalError = msg: {
        type = "EvalError";
        inherit msg;
      };
    in
    nixpkgsLib.mapAttrs'
      (
        n: expectedError:
        nixpkgsLib.nameValuePair "test-${n}" {
          expr = force (fx.readOf fx.cells.${n});
          inherit expectedError;
        }
      )
      {
        listLazyMkX = evalError "infinite recursion encountered";
        filtValTop = evalError "attribute 'k' missing";
        filtValNames = evalError "attribute 'k' missing";
        filtValLeaf = evalError "attribute 'k' missing";
        filtValOrTop = one "s[.]bar[.]j";
        filtValOrNames = one "s[.]bar[.]j";
        filtValOrLeaf = one "s[.]bar[.]j";
        mapValNames = evalError "attribute 'k' missing";
        mapValHas = evalError "attribute 'k' missing";
        mapValLeaf = evalError "attribute 'k' missing";
        mapValOrNames = other "s[.]foo[.]j";
        mapValOrLeaf = other "s[.]foo[.]j";
        mapValLLen = evalError "attribute 'k' missing";
        mapValLBarLen = evalError "attribute 'k' missing";
        mapValL0 = evalError "attribute 'k' missing";
        mapValNNull = evalError "attribute 'k' missing";
        mapValNNames = evalError "attribute 'k' missing";
        mapValNLeaf = evalError "attribute 'k' missing";
        valSwapLeaf = vals "s[.]foo[.]j";
        valSwapBar = vals "s[.]bar[.]j";
        # the element read to decide the placement is refused where it is read, at its own loc
        valOrSwapLeaf = vals "s[.]foo[.]j";
        valOrSwapBar = vals "s[.]bar[.]j";
        valOrBazBar = vals "s[.]baz[.]j";
        valOrBazFoo = vals "s[.]baz[.]j";
        valOrRotBar = vals "s[.]foo[.]j";
        # a node holding a list: the element read to decide is refused at its own position
        valHasLBar = own "s[.]bar[.]\"\\[definition 1-entry 1\\]\"";
        valHasLFoo = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"";
        valOrLBar = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"";
        valOrLFoo = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"";
        valOrLjBar = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"[.]j";
        valOrLjFoo = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"[.]j";
        valOrLLBar = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"[.]\"\\[definition 1-entry 1\\]\"";
        valOrLLFoo = own "s[.]foo[.]\"\\[definition 1-entry 1\\]\"[.]\"\\[definition 1-entry 1\\]\"";
        filtLLen = other "s[.]foo[.]\"\\[definition 1-entry 1\\]\"";
        filtL0 = other "s[.]foo[.]\"\\[definition 1-entry 1\\]\"";
        filtLBarLen = other "s[.]bar[.]\"\\[definition 1-entry 1\\]\"";
        stockLmkX = evalError "infinite recursion encountered";
      };
  # THE RESERVATION SCOPE (`__reservedKeys`): a name the marker reserves, written
  # at the top level of any module the marked one imports, is refused with the supplier's own text
  # and the module's attribution, through every route the collector follows. These are MESSAGE
  # cells on purpose: before the scope existed the marker itself was undeclared config, so every
  # scoped fixture already refused (`option `__reservedKeys' does not exist`) and a `tryEval` cell
  # could not tell the door from its absence. Each cell first forces its LIVE CONTROL, the same
  # route writing the unreserved `j`, which must read 1. The compose half, with the marked
  # module's own level and the first-occurrence rule, is `ci/tests/reserved-keys.nix`.
  flake.testsError.reserved-keys =
    let
      int0 = gm.mkOption {
        type = t.int;
        default = 0;
      };
      decl.options = {
        k = int0;
        j = int0;
      };
      res.names.k = "RESERVED-k";
      scopedBy = r: child: {
        _file = "/fx/entry.nix";
        __reservedKeys = r;
        imports = [ child ];
      };
      read =
        r: child:
        cfg {
          modules = [
            decl
            (scopedBy r child)
          ];
        };
      # route: (name -> module writing that name at its top level)
      refuses =
        route: withControl (read res (route "j")).j 1 (builtins.deepSeq (read res (route "k")).k null);
      owner = file: {
        type = "ThrownError";
        msg = "^RESERVED-k \\(module `${file}'\\)$";
      };
      malformedMsg = what: {
        type = "ThrownError";
        msg = "^gen-merge: module `/fx/entry\\.nix' is imported under a malformed `__reservedKeys': ${what}\\. The key is .*$";
      };
      malformed = r: builtins.deepSeq (read r { j = 1; }).j null;
    in
    {
      test-imports-route-refused-with-owner-text = {
        expr = refuses (n: {
          ${n} = 1;
        });
        expectedError = owner "/fx/entry\\.nix";
      };
      test-nested-imports-route-refused = {
        expr = refuses (n: {
          imports = [ { ${n} = 1; } ];
        });
        expectedError = owner "/fx/entry\\.nix";
      };
      # The marker on a functor module's RECORD scopes the same closure.
      test-functor-record-carrier-refused-with-owner-text = {
        expr =
          let
            readRecord =
              r: child:
              cfg {
                modules = [
                  decl
                  {
                    _file = "/fx/entry.nix";
                    __reservedKeys = r;
                    __functor = _: _: { imports = [ child ]; };
                  }
                ];
              };
          in
          withControl (readRecord res { j = 1; }).j 1 (builtins.deepSeq (readRecord res { k = 1; }).k null);
        expectedError = owner "/fx/entry\\.nix";
      };
      test-function-module-route-refused-after-application = {
        expr = refuses (n: { ... }: { ${n} = 1; });
        expectedError = owner "/fx/entry\\.nix";
      };
      test-functor-module-route-refused-after-application = {
        expr = refuses (n: {
          __functor = _: _: { ${n} = 1; };
        });
        expectedError = owner "/fx/entry\\.nix";
      };
      test-let-built-imports-list-refused = {
        expr = refuses (
          n:
          let
            xs = [ { ${n} = 1; } ];
          in
          {
            imports = xs;
          }
        );
        expectedError = owner "/fx/entry\\.nix";
      };
      test-whole-module-mkif-refused-after-push-down = {
        expr = refuses (n: gm.mkIf true { ${n} = 1; });
        expectedError = owner "/fx/entry\\.nix";
      };
      test-whole-module-mkmerge-refused-after-push-down = {
        expr = refuses (n: gm.mkMerge [ { ${n} = 1; } ]);
        expectedError = owner "/fx/entry\\.nix";
      };
      test-require-route-refused = {
        expr = refuses (n: {
          require = [ { ${n} = 1; } ];
        });
        expectedError = owner "/fx/entry\\.nix";
      };
      # A path module is named by its path. Its control is an inline `j` write through the same
      # scope (a second fixture file would carry nothing the inline one does not).
      test-path-module-route-refused-naming-the-file = {
        expr = withControl (read res { j = 1; }).j 1 (
          builtins.deepSeq (read res ../tests/_fixtures/reserved-k.nix).k null
        );
        expectedError = owner "/[^']*/_fixtures/reserved-k\\.nix";
      };
      # The clause sits BEFORE the structured-surplus clause: a structured module carrying a
      # reserved name gets the owner's text, not the generic "move it into `config'" remedy. Its
      # control writes `j` through the structured module's own `config`, since a top-level `j`
      # beside `options` is the surplus refusal itself.
      test-structured-module-gets-owner-text-not-surplus-remedy = {
        expr =
          withControl
            (read res {
              options.other = int0;
              config.j = 1;
            }).j
            1
            (
              builtins.deepSeq
                (read res {
                  options.other = int0;
                  k = 1;
                }).k
                null
            );
        expectedError = owner "/fx/entry\\.nix";
      };
      # A scoped module function whose result is not an attribute set keeps the reader's own
      # named refusal: the scope reads an attrset's keys only, so it never turns that refusal into
      # an uncatchable `attrNames` abort.
      test-scoped-function-result-not-a-module-keeps-its-refusal = {
        expr =
          withControl
            (read res (_: {
              j = 1;
            })).j
            1
            (builtins.deepSeq (read res (_: readerSelfFn)).k null);
        expectedError = {
          type = "ThrownError";
          msg = fnResultMsg "/fx/entry\\.nix" "lambda";
        };
      };
      # A MALFORMED MARKER IS REFUSED BY NAME, one cell per shape. Each once aborted uncatchably
      # (a string marker; a non-string text) or read as an empty reservation (`names` a list).
      test-malformed-marker-string-refused-by-name = {
        expr = malformed "k";
        expectedError = malformedMsg "it is a string";
      };
      test-malformed-marker-non-string-text-refused-by-name = {
        expr = malformed { names.k = 5; };
        expectedError = malformedMsg "its `names\\.k' is not a refusal text";
      };
      test-malformed-marker-names-list-refused-by-name = {
        expr = malformed { names = [ "k" ]; };
        expectedError = malformedMsg "its `names' is a list";
      };
    };
  # THE KEY MEETING: a meeting's refusal names the REFERENCE key the pair shares
  # (`<meeting>#<refinement>`), as one key's refusal named it. Each cell first forces its LIVE
  # CONTROL, two refinements of one meeting, which must read both. The compose half is
  # `ci/tests/key-meeting.nix`.
  flake.testsError.key-meeting =
    let
      decl.options.l = gm.mkOption {
        type = t.listOf t.str;
        default = [ ];
      };
      record = file: tag: node: mark: {
        _file = file;
        __moduleKey = node;
        __keyEq = {
          subject = { inherit mark tag; };
          decide = a: b: a == b;
          refine = s: s.mark;
          meeting = "rk";
        };
        __functor = _: _: {
          key = "rk#" + mark;
          config.l = [ tag ];
        };
      };
      l = mods: (cfg { modules = [ decl ] ++ mods; }).l;
      controlled =
        mods:
        withControl (l [
          (record "/fx/a.nix" "a" "n1" "m1")
          (record "/fx/b.nix" "b" "n2" "m2")
        ]) [ "b" "a" ] (builtins.deepSeq (l mods) null);
    in
    {
      test-two-nodes-sharing-a-reference-key-refused-by-name = {
        expr = controlled [
          (record "/fx/a.nix" "a" "n1" "m1")
          (record "/fx/b.nix" "b" "n2" "m1")
        ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: modules `/fx/a\\.nix' and `/fx/b\\.nix' share the key 'rk#m1' and are not equal under its key comparison \\(`__keyEq'\\)\\. .*$";
        };
      };
      test-a-plain-key-stating-a-records-reference-key-refused-by-name = {
        expr = controlled [
          (record "/fx/a.nix" "a" "n1" "m1")
          {
            _file = "/fx/b.nix";
            key = "rk#m1";
            l = [ "f" ];
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: modules `/fx/a\\.nix' and `/fx/b\\.nix' share the key 'rk#m1', and only `/fx/a\\.nix' publishes a key comparison \\(`__keyEq'\\)\\. .*$";
        };
      };
    };
  # THE KEY COMPARISON (`__keyEq`): each refusal by name.
  # Each cell first forces its LIVE CONTROL, an equal pair under the same key, which must read one
  # module. The compose half and the catchability of every arm is `ci/tests/key-eq.nix`.
  flake.testsError.key-eq =
    let
      decl.options.l = gm.mkOption {
        type = t.listOf t.str;
        default = [ ];
      };
      withEq = decide: file: v: {
        _file = file;
        key = "K";
        __keyEq = {
          subject = v;
          inherit decide;
        };
        l = [ v ];
      };
      eq = withEq (a: b: a == b);
      plain = file: v: {
        _file = file;
        key = "K";
        l = [ v ];
      };
      l = mods: (cfg { modules = [ decl ] ++ mods; }).l;
      controlled =
        mods:
        withControl (l [
          (eq "/fx/a.nix" "x")
          (eq "/fx/b.nix" "x")
        ]) [ "x" ] (builtins.deepSeq (l mods) null);
      unequal = {
        type = "ThrownError";
        msg = "^gen-merge: modules `/fx/a\\.nix' and `/fx/b\\.nix' share the key 'K' and are not equal under its key comparison \\(`__keyEq'\\)\\. One key is one declaration: .*$";
      };
      onlyOne = file: {
        type = "ThrownError";
        msg = "^gen-merge: modules `/fx/a\\.nix' and `/fx/b\\.nix' share the key 'K', and only `${file}' publishes a key comparison \\(`__keyEq'\\)\\. .*$";
      };
    in
    {
      test-unequal-pair-refused-by-name = {
        expr = controlled [
          (eq "/fx/a.nix" "x")
          (eq "/fx/b.nix" "y")
        ];
        expectedError = unequal;
      };
      test-unequal-pair-other-order-refused-by-name = {
        expr = controlled [
          (eq "/fx/a.nix" "y")
          (eq "/fx/b.nix" "x")
        ];
        expectedError = unequal;
      };
      # Only one publishing refuses in both orders (ADR-0022), naming the one that publishes.
      test-kept-publishes-dropped-does-not-refused-by-name = {
        expr = controlled [
          (eq "/fx/a.nix" "x")
          (plain "/fx/b.nix" "y")
        ];
        expectedError = onlyOne "/fx/a\\.nix";
      };
      test-dropped-publishes-kept-does-not-refused-by-name = {
        expr = controlled [
          (plain "/fx/a.nix" "y")
          (eq "/fx/b.nix" "x")
        ];
        expectedError = onlyOne "/fx/b\\.nix";
      };
      # A non-boolean answer is refused by name, catchably, where it once aborted on `if`.
      test-non-boolean-decide-refused-by-name = {
        expr = controlled [
          (withEq (_: _: "yes") "/fx/a.nix" "x")
          (withEq (_: _: "yes") "/fx/b.nix" "x")
        ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the key comparison \\(`__keyEq\\.decide'\\) of key 'K' returned string, not a boolean\\. .*$";
        };
      };
      # `decide`'s own refusal propagates unchanged: the publisher names its own difference.
      test-decide-own-refusal-propagates = {
        expr = controlled [
          (withEq (_: _: throw "DECIDE-OWN") "/fx/a.nix" "x")
          (withEq (_: _: throw "DECIDE-OWN") "/fx/b.nix" "x")
        ];
        expectedError = {
          type = "ThrownError";
          msg = "^DECIDE-OWN$";
        };
      };
      # `__keyEq` on a module with no `key` has nothing to decide: refused by name, where it would
      # otherwise be stripped as a module key and silently ignored.
      test-keyless-publisher-refused-by-name = {
        expr = controlled [
          {
            _file = "/fx/c.nix";
            __keyEq = {
              subject = 1;
              decide = _: _: true;
            };
            l = [ "z" ];
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: module `/fx/c\\.nix' publishes a key comparison \\(`__keyEq'\\) but no `key'\\. .*$";
        };
      };
      # `onDistinct' admits one value; any other is refused by name at load, where it would otherwise
      # fall silently to the meeting path (the control states the value and loads).
      test-an-unknown-on-distinct-refused-by-name = {
        expr =
          let
            rec' = od: {
              _file = "/fx/d.nix";
              __moduleKey = "n";
              __keyEq = {
                meeting = "rk";
                key = "rk#m";
                subject = 1;
                decide = _: _: true;
                onDistinct = od;
                conflicts = _: _: false;
              };
              __functor = _: _: { l = [ "d" ]; };
            };
          in
          assert l [ (rec' "refuse-on-conflict") ] == [ "d" ];
          builtins.deepSeq (l [ (rec' "refuse-on-conflit") ]) null;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: module `/fx/d\\.nix' publishes the key comparison's `onDistinct' as \"refuse-on-conflit\"\\. The one value this engine reads is \"refuse-on-conflict\": .*$";
        };
      };
    };
  # THE SHARED CLOSURE DECISION (lib/modules.nix, `removal.closure` over a record): a later walk of one collection
  # environment re-applies along the guard's decision, and decides every dropped occurrence against its own holder
  # (`keyedDrop`'s first arm, the same path), else walks in full. A module that CATCHES the guard's refused read
  # moves its own collection between environments; each shape below aborts as base does, on the infinite-recursion
  # channel, because the value stratum's read of it recurses (ADR-0008 §3). RED: a re-walk that keeps a different
  # file under a held key (no holder path at a dropped-whole level) serves `catchDropWhole` and
  # `catchDropWholeStaged`; one that skips the key-list check serves `catchKeyStaged`. The two cycle cells are the
  # depth control: a staged declaration reading its own type refuses by name, through the passes as base does.
  flake.testsError.closure-decision =
    let
      fx = ../tests/_fixtures/closure-decision;
      int = t.int;
      a0 = gm.mkOption {
        type = int;
        default = 0;
      };
      plain = {
        key = "plain";
        options.a = a0;
        config.b = 2;
        options.c = a0;
      };
      plainA = {
        key = "plain";
        options.a = a0;
      };
      leaf = {
        key = "leaf";
        options.b = gm.mkOption { type = int; };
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
            gm.mkOption { default = 5; }
            // (if options.a.type != null then { type = options.a.type; } else { });
        };
      caught = options: (builtins.tryEval (options ? a)).value;
      catcher =
        { options, ... }:
        {
          disabledModules = if caught options then [ { key = "leaf"; } ] else [ ];
        };
      catchImp =
        { options, ... }:
        {
          imports =
            if caught options then
              [
                {
                  key = "extra";
                  config.c = 7;
                }
              ]
            else
              [ ];
        };
      catchKey =
        { options, ... }:
        {
          key = if caught options then "k1" else "k0";
        };
      shiftImp =
        { options, ... }:
        {
          imports =
            if caught options then
              [
                (fx + "/y.nix")
                (fx + "/w.nix")
              ]
            else
              [
                (fx + "/x.nix")
                (fx + "/w.nix")
              ];
        };
      spy =
        { ... }:
        {
          key = "spy";
          config.c = 3;
        };
      disShift =
        { options, ... }: if caught options then { disabledModules = [ { key = "spy"; } ]; } else { };
      cyc =
        { options, ... }:
        {
          options.d = builtins.seq options.d.type (
            gm.mkOption {
              default = 5;
              type = int;
            }
          );
        };
      tree = c: ms: builtins.deepSeq (gm.evalModuleTree c ms).config null;
      # The uncatchable abort, on either channel: which one a cycle reaches is the evaluator's frame accounting,
      # not gen's (ADR-0033 L31-32, ledger OQ7); Determinate 3.24.3 counts selections towards max-call-depth.
      recurses = expr: {
        inherit expr;
        expectedError = {
          type = "EvalError";
          msg = "infinite recursion encountered|max-call-depth exceeded";
        };
      };
      refusesByName = expr: {
        inherit expr;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a module read `options' while its own declarations were being folded";
        };
      };
    in
    {
      test-a-catching-removal-recurses = recurses (
        tree { } [
          plain
          imp
          catcher
        ]
      );
      test-a-catching-removal-under-the-passes-recurses = recurses (
        tree { } [
          plain
          imp
          staged
          catcher
        ]
      );
      test-a-catching-key-under-the-passes-recurses = recurses (
        tree { } [
          plain
          imp
          staged
          catchKey
        ]
      );
      test-a-catching-import-under-the-passes-recurses = recurses (
        tree { } [
          plain
          imp
          staged
          catchImp
        ]
      );
      test-a-catching-import-recurses = recurses (
        tree { } [
          plain
          imp
          catchImp
        ]
      );
      test-a-different-file-at-a-level-dropped-whole-recurses = recurses (
        tree { } [
          plainA
          (fx + "/dx.nix")
          (fx + "/da.nix")
        ]
      );
      test-a-different-file-at-a-level-dropped-whole-under-the-passes-recurses = recurses (
        tree { } [
          plainA
          staged
          (fx + "/dx.nix")
          (fx + "/da.nix")
        ]
      );
      test-an-import-shifting-files-under-one-key-recurses = recurses (
        tree { class = "nixos"; } [
          plain
          imp
          staged
          shiftImp
        ]
      );
      test-a-removal-shifting-between-passes-recurses = recurses (
        tree { } [
          plain
          imp
          staged
          spy
          disShift
        ]
      );
      test-a-staged-declaration-reading-its-own-type-refuses-by-name = refusesByName (
        tree { } [
          {
            options.e = a0;
          }
          cyc
        ]
      );
      test-a-staged-declaration-reading-its-own-type-beside-a-recorded-level-refuses-by-name =
        refusesByName
          (
            tree { } [
              {
                options.e = a0;
              }
              cyc
              {
                key = "k1";
                config.e = 1;
              }
              { key = "k2"; }
            ]
          );
    };
}
