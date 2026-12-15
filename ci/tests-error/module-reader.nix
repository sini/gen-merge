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
    gm
    moduleArgsDupMsg
    moduleArgsReader
    readerC0
    readerDecl
    readerSelfFn
    realize
    surplusKeyMsg
    t
    viaLint
    withControl
    ;
  readerBad = {
    bogus = 1;
    config.a = 2;
  };
  viaTop =
    m:
    cfg {
      modules = [
        readerDecl
        {
          _file = "/real/M.nix";
          imports = [ m ];
        }
      ];
    };
  viaTopLax =
    m:
    map (u: u.path)
      (gm.evalModuleTree { check = false; } [
        readerDecl
        m
      ]).undeclared;
  viaSubmodule =
    m:
    (cfg {
      modules = [
        { options.s = gm.mkOption { type = t.submodule readerDecl; }; }
        {
          _file = "/real/S.nix";
          config.s = m;
        }
      ];
    }).s;
  viaDeferred =
    m:
    cfg {
      modules = [
        readerDecl
        (cfg {
          modules = [
            { options.d = gm.mkOption { type = t.deferredModule; }; }
            {
              _file = "/real/D.nix";
              config.d = m;
            }
          ];
        }).d
      ];
    };
  surplusMsg = file: surplusKeyMsg file "bogus";
  readerInt0 = gm.mkOption {
    type = t.int;
    default = 0;
  };
  # The typo `option.c` (for `options.c`), and its spelled-right twin, for the declaration-only reads.
  readerTypo = {
    _file = "/real/T.nix";
    options.b = readerInt0;
    option.c = readerInt0;
  };
  readerRight = {
    _file = "/real/R.nix";
    options.b = readerInt0;
    options.c = readerInt0;
  };
  readerDeclares = m: builtins.attrNames ((t.submodule m).substructure.declares [ "s" ]);
  # Module B declares `x`, keyed so a `disabledModules` item can name it.
  readerKeyed = {
    key = "B";
    options.x = readerInt0;
  };
  readerOptionNames =
    m:
    builtins.attrNames
      (gm.evalModuleTree { } [
        readerDecl
        m
      ]).options;
  readerDeclaredNames =
    m:
    builtins.attrNames (
      gm.declaredOptions { } [
        readerDecl
        m
      ]
    );
  readerPathA =
    p:
    (cfg {
      modules = [
        readerDecl
        p
      ];
    }).a;
in
{
  # File threading (ci/tests/file-thread.nix): the refusal TEXT names the file a wrapped
  # declaration came from, at top level and inside a `submodule` def (`lib/types.nix`
  # `defToModule` wraps each def with `setDefaultModuleLocation`). Each wrapped arm has a
  # direct-`_file` control carrying the same message.
  flake.testsError.file-thread =
    let
      F = "/real/F.nix";
      sdml = file: m: {
        _file = file;
        imports = [ m ];
      };
      declA = {
        _file = "/real/A.nix";
        options.a = gm.mkOption { type = t.int; };
      };
      redeclare =
        m:
        (gm.evalModuleTree { } [
          declA
          m
        ]).options.a.type.name;
      strA = {
        options.a = gm.mkOption { type = t.str; };
      };
      freeformA = {
        _file = "/real/A.nix";
        freeformType = t.int;
      };
      freeform =
        m:
        builtins.deepSeq (cfg {
          modules = [
            freeformA
            m
          ];
        }) null;
      declaredMsg = "^gen-merge: option `a' is declared with types that do not merge \\(`int' and `string'\\); declared in /real/A\\.nix, /real/F\\.nix$";
      freeformMsg = "^gen-merge: the freeform type is defined with types that do not merge \\(`int' and `string'\\); defined in /real/A\\.nix, /real/F\\.nix$";
    in
    {
      test-declared-in-names-wrapped-file = {
        expr = redeclare (sdml F strA);
        expectedError = {
          type = "ThrownError";
          msg = declaredMsg;
        };
      };
      test-declared-in-direct-file-control = {
        expr = redeclare (strA // { _file = F; });
        expectedError = {
          type = "ThrownError";
          msg = declaredMsg;
        };
      };
      test-declared-in-inside-submodule-names-def-file = {
        expr =
          (gm.evalModuleTree { } [
            {
              options.s = gm.mkOption {
                type = t.submodule {
                  _file = "/real/SUB.nix";
                  options.a = gm.mkOption { type = t.int; };
                };
              };
            }
            # A FUNCTION def: a submodule reads an attrset def as config, and only a module
            # can declare an option.
            {
              _file = F;
              config.s = _: strA;
            }
          ]).config.s.a;
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: option `s\\.a' is declared with types that do not merge \\(`int' and `string'\\); declared in /real/SUB\\.nix, /real/F\\.nix$";
        };
      };
      test-freeform-defined-in-names-wrapped-file = {
        expr = freeform (sdml F { freeformType = t.str; });
        expectedError = {
          type = "ThrownError";
          msg = freeformMsg;
        };
      };
      test-freeform-defined-in-direct-file-control = {
        expr = freeform {
          _file = F;
          freeformType = t.str;
        };
        expectedError = {
          type = "ThrownError";
          msg = freeformMsg;
        };
      };
    };
  # THE MODULE READER IS THE REFERENCE'S `unifyModuleSyntax`. A structured module (one carrying
  # `config` or `options`) with any other key outside the module keys is refused BY NAME, naming
  # the key and the file, on each door's first read of a module — every config read, every
  # declaration-only read, and every reader that treats a value as a module: top level,
  # `check = false`, `types.submodule`, `types.deferredModule` and `lint`. `disabledModules` is a
  # module key in both module forms, read by the collection (the `disabled-modules` group, and
  # `./tests/disabled-modules.nix`). The reference's third
  # arm, a module FUNCTION whose result is not an attribute set, is refused at the same reads
  # EXCEPT `lint`: lint never applies a function module (it is function-opaque by design), so no
  # function result reaches it.
  flake.testsError.module-reader = {
    # The third arm, at an `imports` element: `readerSelfFn` returns itself, so the result is a
    # function.
    test-function-result-not-a-module-refused-top-level = {
      expr =
        withControl
          (viaTop (_: {
            a = 5;
          })).a
          5
          (builtins.deepSeq (viaTop (_: readerSelfFn)) null);
      expectedError = {
        type = "ThrownError";
        msg = fnResultMsg "/real/M\\.nix" "lambda";
      };
    };
    # The declaration-only reads refuse it too, where they once answered silently (`[ "a" "foo" ]`).
    test-function-result-not-a-module-refused-on-the-options-read = {
      expr = withControl (readerOptionNames (_: {
        a = 5;
      })) [ "_module" "a" "foo" ] (readerOptionNames (_: readerSelfFn));
      expectedError = {
        type = "ThrownError";
        msg = fnResultMsg "<unknown-file>" "lambda";
      };
    };
    test-function-result-not-a-module-refused-by-declared-options = {
      expr = withControl (readerDeclaredNames (_: {
        a = 5;
      })) [ "_module" "a" "foo" ] (readerDeclaredNames (_: readerSelfFn));
      expectedError = {
        type = "ThrownError";
        msg = fnResultMsg "<unknown-file>" "lambda";
      };
    };
    # A path module is attributed to its own file. Control: a path module that is an attrset.
    test-function-result-not-a-module-names-its-file = {
      expr = withControl (readerPathA ../tests/_fixtures/def-reading-a5.nix) 5 (
        builtins.deepSeq (readerPathA ../tests/_fixtures/fn-returns-fn.nix) null
      );
      expectedError = {
        type = "ThrownError";
        msg = fnResultMsg "/[^']*/_fixtures/fn-returns-fn\\.nix" "lambda";
      };
    };
    test-surplus-key-refused-top-level = {
      expr = withControl (viaTop readerC0).a 2 (builtins.deepSeq (viaTop readerBad) null);
      expectedError = {
        type = "ThrownError";
        msg = surplusMsg "/real/M\\.nix";
      };
    };
    # Not gated by `check`: a lax eval does not report the key on `.undeclared`, it refuses.
    test-surplus-key-refused-with-check-false = {
      expr = withControl (viaTopLax readerC0) [ ] (viaTopLax (readerBad // { _file = "/real/X.nix"; }));
      expectedError = {
        type = "ThrownError";
        msg = surplusMsg "/real/X\\.nix";
      };
    };
    # A FUNCTION def, because a submodule reads an attrset def as config (`types.submodule`), so
    # the module reader applies to its function and path defs.
    test-surplus-key-refused-in-a-submodule-def = {
      expr = withControl (viaSubmodule (_: readerC0)).a 2 (
        builtins.deepSeq (viaSubmodule (_: readerBad)) null
      );
      expectedError = {
        type = "ThrownError";
        msg = surplusMsg "/real/S\\.nix";
      };
    };
    test-surplus-key-refused-in-a-deferred-module-def = {
      expr = withControl (viaDeferred readerC0).a 2 (builtins.deepSeq (viaDeferred readerBad) null);
      expectedError = {
        type = "ThrownError";
        msg = surplusMsg "/real/D\\.nix, via option d";
      };
    };
    # `lint` reads through the same reader: without it, lint called a module the engine refuses
    # "portable" (`[ ]`).
    test-surplus-key-refused-by-lint = {
      expr = withControl (viaLint readerC0) [ ] (viaLint {
        bogus = gm.mkAfter [ 1 ];
        config.a = 2;
      });
      expectedError = {
        type = "ThrownError";
        msg = "^gen-merge: module `/real/L\\.nix' has an unsupported attribute `bogus'\\. .*";
      };
    };
    # S5, shorthand: `foo = 1` beside `disabledModules` was once read as structured and `foo`
    # dropped. It stays config, and the module's removal applies beside it: `R`'s `a` is gone.
    test-disabled-modules-on-a-shorthand-module-is-a-module-key = {
      expr = cfg {
        modules = [
          readerDecl
          {
            key = "R";
            config.a = 5;
          }
          {
            _file = "/real/DM.nix";
            foo = 1;
            disabledModules = [ { key = "R"; } ];
          }
        ];
      };
      expected = {
        a = 0;
        foo = 1;
      };
    };
    # S5b, structured: the key was once admitted and ignored on the cold path. Its config and its
    # removal both apply.
    test-disabled-modules-on-a-structured-module-is-a-module-key = {
      expr = cfg {
        modules = [
          readerDecl
          {
            key = "R";
            config.a = 5;
          }
          {
            _file = "/real/DS.nix";
            config.foo = 2;
            disabledModules = [ { key = "R"; } ];
          }
        ];
      };
      expected = {
        a = 0;
        foo = 2;
      };
    };
    # ORDER: `disabledModules` is a structured module's key, as in the reference, so a module
    # carrying it beside a surplus key gets the surplus refusal, naming that key.
    test-disabled-modules-beside-a-surplus-key-gets-the-surplus-refusal = {
      expr = withControl (viaTop readerC0).a 2 (
        builtins.deepSeq (viaTop {
          _file = "/real/DO.nix";
          config.a = 2;
          bogus = 1;
          disabledModules = [ ];
        }) null
      );
      expectedError = {
        type = "ThrownError";
        msg = surplusMsg "/real/DO\\.nix";
      };
    };
    # `lint` reads `disabledModules` as the module key it is, the empty list included: the module
    # is portable (`[ ]`), as its control is.
    test-disabled-modules-is-a-module-key-to-lint = {
      expr = {
        control = viaLint readerC0;
        stated = viaLint {
          config.a = 2;
          disabledModules = [ ];
        };
      };
      expected = {
        control = [ ];
        stated = [ ];
      };
    };

    # THE DECLARATION-ONLY READS. The refusals fire on each door's first read of a module, which is
    # the declaration stratum's, so a read that forces no config refuses as a config read does.
    # Before, the typo's declaration `c` vanished from these answers without a word (`[ "b" ]`),
    # where the reference refuses the module.
    test-declaration-only-read-of-a-typo-key-refused-by-name = {
      expr = withControl (builtins.attrNames (gm.declaredOptions { } [ readerRight ])) [
        "_module"
        "b"
        "c"
      ] (builtins.attrNames (gm.declaredOptions { } [ readerTypo ]));
      expectedError = {
        type = "ThrownError";
        msg = surplusKeyMsg "/real/T\\.nix" "option";
      };
    };
    test-declaration-only-options-read-of-a-typo-key-refused-by-name = {
      expr =
        builtins.attrNames
          (gm.evalModuleTree { } [
            readerDecl
            readerTypo
          ]).options;
      expectedError = {
        type = "ThrownError";
        msg = surplusKeyMsg "/real/T\\.nix" "option";
      };
    };
    test-substructure-declares-of-a-typo-key-refused-by-name = {
      expr = withControl (readerDeclares readerRight) [
        "_module"
        "b"
        "c"
      ] (readerDeclares readerTypo);
      expectedError = {
        type = "ThrownError";
        msg = surplusKeyMsg "/real/T\\.nix" "option";
      };
    };
    # The declaration read once answered `[ "x" ]` where the reference REMOVES `x`. It omits the
    # removed module's declarations, as the config read does and the reference does.
    test-declaration-only-read-omits-a-removed-module = {
      expr = {
        control = builtins.attrNames (gm.declaredOptions { } [ readerKeyed ]);
        removed = builtins.attrNames (
          gm.declaredOptions { } [
            readerKeyed
            {
              _file = "/real/DK.nix";
              disabledModules = [ { key = "B"; } ];
            }
          ]
        );
      };
      expected = {
        control = [
          "_module"
          "x"
        ];
        removed = [ "_module" ];
      };
    };
  };
  # MODULE REMOVAL'S REFUSALS (`disabledModules`, `lib/modules.nix` `removal`). The
  # three item refusals carry the reference's sentences after `gen-merge: `; a removed module, and
  # a module that loses its key to another, are loaded as the reference loads them, so their
  # surplus-key and class refusals fire though nothing reads them. The reference refuses every
  # shape here too (`./tests/disabled-modules.nix`,
  # `test-the-reference-refuses-the-error-plane-shapes`), except `readsconfig`, where it recurses
  # infinitely, and `notlist`, whose list type error is no `throw` to catch.
  #
  # RED, evaluated at gen-merge e3e1305: the item cells refuse with the presence refusal;
  # `dedup-surplus` and `dedup-class` serve `[ "k1" ]`. `removed-surplus` and `removed-class`
  # serve `[ ]` against a removal that skips the load checks.
  flake.testsError.disabled-modules =
    let
      fx = ../tests/_fixtures/disabled-modules;
      b = fx + "/b.nix";
      decl = {
        options.x = gm.mkOption {
          type = t.listOf t.str;
          default = [ ];
        };
      };
      x =
        args: ms:
        (gm.evalModuleTree (
          {
            specialArgs.modulesPath = fx;
          }
          // args
        ) ([ decl ] ++ ms)).config.x;
      itemMsg = "^gen-merge: Module `<unknown-file>` contains a disabledModules item that is ";
      classMsg =
        file:
        "^gen-merge: The module `${file}` \\(class: \"darwin\"\\) cannot be imported into a module evaluation that expects class \"nixos\"\\.$";
    in
    {
      test-a-removed-module-is-loaded-so-its-surplus-key-refuses = {
        expr = x { } [
          (fx + "/bad.nix")
          { disabledModules = [ (fx + "/bad.nix") ]; }
        ];
        expectedError = {
          type = "ThrownError";
          msg = surplusKeyMsg ".*/bad\\.nix" "foo";
        };
      };
      test-a-removed-module-is-loaded-so-its-class-refuses = {
        expr = x { class = "nixos"; } [
          (fx + "/cls.nix")
          { disabledModules = [ (fx + "/cls.nix") ]; }
        ];
        expectedError = {
          type = "ThrownError";
          msg = classMsg ".*/cls\\.nix";
        };
      };
      # a caller's `specialArgs._class` is the `_class` argument, never the class a removed or
      # losing module is held to: the reference's `checkModule` reads the evaluation's `class` alone.
      # RED, evaluated at gen-merge eb5a2b5: both serve `[ ]` / `[ "k1" ]`.
      test-a-removed-module-is-held-to-the-evaluations-class-not-the-callers = {
        expr =
          x
            {
              class = "nixos";
              specialArgs = {
                modulesPath = fx;
                _class = "darwin";
              };
            }
            [
              (fx + "/cls.nix")
              { disabledModules = [ (fx + "/cls.nix") ]; }
            ];
        expectedError = {
          type = "ThrownError";
          msg = classMsg ".*/cls\\.nix";
        };
      };
      test-a-module-losing-its-key-is-held-to-the-evaluations-class-not-the-callers = {
        expr =
          x
            {
              class = "nixos";
              specialArgs = {
                modulesPath = fx;
                _class = "darwin";
              };
            }
            [
              {
                key = "K";
                x = [ "k1" ];
              }
              {
                key = "K";
                _class = "darwin";
                x = [ "k2" ];
              }
            ];
        expectedError = {
          type = "ThrownError";
          msg = classMsg "<unknown-file>";
        };
      };
      # a caller's `_class = null` turns no check off. RED, evaluated at gen-merge eb5a2b5: both
      # serve `[ ]` / `[ "k1" ]`.
      test-a-callers-null-class-checks-a-removed-module-still = {
        expr =
          x
            {
              class = "nixos";
              specialArgs = {
                modulesPath = fx;
                _class = null;
              };
            }
            [
              (fx + "/cls.nix")
              { disabledModules = [ (fx + "/cls.nix") ]; }
            ];
        expectedError = {
          type = "ThrownError";
          msg = classMsg ".*/cls\\.nix";
        };
      };
      test-a-callers-null-class-checks-a-module-losing-its-key-still = {
        expr =
          x
            {
              class = "nixos";
              specialArgs = {
                modulesPath = fx;
                _class = null;
              };
            }
            [
              {
                key = "K";
                x = [ "k1" ];
              }
              {
                key = "K";
                _class = "darwin";
                x = [ "k2" ];
              }
            ];
        expectedError = {
          type = "ThrownError";
          msg = classMsg "<unknown-file>";
        };
      };
      # the control: the same module kept
      test-a-kept-module-of-another-class-refuses = {
        expr = x { class = "nixos"; } [ (fx + "/cls.nix") ];
        expectedError = {
          type = "ThrownError";
          msg = classMsg ".*/cls\\.nix";
        };
      };
      test-a-module-losing-its-key-is-loaded-so-its-surplus-key-refuses = {
        expr = x { } [
          {
            key = "K";
            x = [ "k1" ];
          }
          {
            key = "K";
            config = { };
            foo = 1;
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = surplusKeyMsg "<unknown-file>" "foo";
        };
      };
      test-a-module-losing-its-key-is-loaded-so-its-class-refuses = {
        expr = x { class = "nixos"; } [
          {
            key = "K";
            x = [ "k1" ];
          }
          {
            key = "K";
            _class = "darwin";
            x = [ "k2" ];
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = classMsg "<unknown-file>";
        };
      };
      # the control: the same module under its own key
      test-a-module-under-its-own-key-with-a-surplus-key-refuses = {
        expr = x { } [
          {
            key = "K";
            x = [ "k1" ];
          }
          {
            key = "K2";
            config = { };
            foo = 1;
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = surplusKeyMsg "<unknown-file>" "foo";
        };
      };
      test-an-item-of-an-unsupported-type-refuses = {
        expr = x { } [
          b
          { disabledModules = [ (v: v) ]; }
        ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: Each disabledModules item must be a path, string, or a attribute set with a key attribute, or a value supported by toString\\. However, one of the disabledModules items in `<unknown-file>` is none of that, but is of type lambda\\.$";
        };
      };
      test-a-convertible-item-whose-key-differs-refuses = {
        expr = x { } [
          b
          {
            disabledModules = [
              {
                outPath = b;
                key = "other";
              }
            ];
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg =
            itemMsg
            + "an attribute set that can be converted to a string \\(.*/b\\.nix\\) but also has a `\\.key` attribute \\(other\\) with a different value\\. This makes it ambiguous which module should be disabled\\.$";
        };
      };
      test-an-unkeyed-set-item-refuses = {
        expr = x { } [
          b
          { disabledModules = [ { y = 1; } ]; }
        ];
        expectedError = {
          type = "ThrownError";
          msg = itemMsg + "an attribute set, presumably a module, that does not have a `key` attribute\\. .*";
        };
      };
      test-a-list-that-is-not-a-list-refuses = {
        expr = x { } [
          b
          { disabledModules = b; }
        ];
        expectedError = {
          type = "TypeError";
          msg = "expected a list but found a path";
        };
      };
      # The list is read where `imports` is expanded, so reading `config` refuses as an `imports`
      # that reads it does (the reference recurses infinitely).
      test-a-list-reading-config-refuses-by-name = {
        expr = x { } [
          b
          ({ config, ... }: { disabledModules = if config.x == [ ] then [ ] else [ b ]; })
        ];
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: a module read `config' while its own declarations were being folded.*";
        };
      };
    };
  # EACH NESTING TYPE READS A DEFINITION AS ITS REFERENCE DOES (`defsAsModules`, nixpkgs'
  # `allModules` flag for flag), and a value that is not a module is refused by name. The values
  # these readings produce are `./tests/def-reading.nix`; these are the refusals. The tree type
  # reads every def as a module, so a mixed def meets the module reader; `types.submodule` reads an
  # attrset def as config, so a module key in one is an undeclared option.
  flake.testsError.def-reading =
    let
      tree = (gm.evalModuleTree { } [ { options.a = int0; } ]).type;
      sub = t.submodule { options.a = int0; };
      int0 = gm.mkOption {
        type = t.int;
        default = 0;
      };
      valueAt =
        type: def:
        (cfg {
          modules = [
            { options.t = gm.mkOption { inherit type; }; }
            {
              _file = "/real/F.nix";
              config.t = def;
            }
          ];
        }).t;
      notModuleMsg = "^gen-merge: a module must be a path, a function or an attribute set, and this one is string \\(an `imports' element, or a nesting type's definition read as a module\\)$";
      undeclaredMsg =
        key: rest:
        "^The option `t\\.${key}' does not exist\\. Definition values:\n- In `/real/F.nix'${nixpkgsLib.escapeRegex rest}$";
      # An option named `imports', so the def `{ imports = [ "x" ]; }` is a value at `submodule`
      # and a module whose import is not a module at the tree type.
      importsTree =
        (gm.evalModuleTree { } [ { options.imports = gm.mkOption { type = t.listOf t.str; }; } ]).type;
    in
    {
      # Uncatchable at the tree type before the landing: the def was read as config.
      test-tree-function-def-with-surplus-key-refused = {
        expr = builtins.deepSeq (valueAt tree (
          { ... }:
          {
            bogus = 1;
            config.a = 2;
          }
        )) null;
        expectedError = {
          type = "ThrownError";
          msg = surplusMsg "/real/F\\.nix";
        };
      };
      test-tree-mixed-def-refused-by-the-module-reader = {
        expr = builtins.deepSeq (valueAt tree {
          bogus = 1;
          config.a = 2;
        }) null;
        expectedError = {
          type = "ThrownError";
          msg = surplusMsg "/real/F\\.nix";
        };
      };
      # `lint` refuses a value that is not a module as the engine does, where it answered "no
      # findings" (`[ ]`) for a module set the engine refuses. The path-literal control is collected.
      test-lint-module-that-is-not-a-module-refused = {
        expr = withControl (builtins.length (gm.lint [ ../tests/_fixtures/lint-options-arg.nix ])) 1 (
          builtins.deepSeq (gm.lint [ "m.nix" ]) null
        );
        expectedError = {
          type = "ThrownError";
          msg = notModuleMsg;
        };
      };
      test-tree-import-that-is-not-a-module-refused = {
        expr = builtins.deepSeq (valueAt importsTree { imports = [ "x" ]; }) null;
        expectedError = {
          type = "ThrownError";
          msg = notModuleMsg;
        };
      };
      test-submodule-config-key-is-an-undeclared-option = {
        expr = builtins.deepSeq (valueAt sub { config.a = 2; }) null;
        expectedError = {
          type = "ThrownError";
          msg = undeclaredMsg "config" ":\n    {\n      a = 2;\n    }\n\nDid you mean `t.a'?";
        };
      };
      test-submodule-imports-key-is-an-undeclared-option = {
        expr = builtins.deepSeq (valueAt sub { imports = [ { a = 4; } ]; }) null;
        expectedError = {
          type = "ThrownError";
          msg = undeclaredMsg "imports" ":\n    [\n      {\n        a = 4;\n      }\n    ]\n\nDid you mean `t.a'?";
        };
      };
      test-submodule-functor-key-is-an-undeclared-option = {
        expr = builtins.deepSeq (valueAt sub { __functor = _: { ... }: { a = 6; }; }) null;
        expectedError = {
          type = "ThrownError";
          msg = undeclaredMsg "__functor" ": <function>\n\nDid you mean `t.a'?";
        };
      };
      # The top level: nixpkgs aborts on `import "x"`; this refuses by name.
      test-top-level-import-that-is-not-a-module-refused = {
        expr = builtins.deepSeq (cfg {
          modules = [
            { options.imports = gm.mkOption { type = t.listOf t.str; }; }
            { imports = [ "x" ]; }
          ];
        }) null;
        expectedError = {
          type = "ThrownError";
          msg = notModuleMsg;
        };
      };
    };
  # A PATH module is named by the `_file` its own content sets, else by its path (ci/tests/
  # path-module-own-file.nix): the refusal TEXT of each reader that names a file.
  # The module under test is a fixture file under `tests/_fixtures`, and each cell reads the
  # fixture's in-file `_file`, never its path. Controls pair each refusal with the same eval minus
  # the offending definition.
  flake.testsError.path-module-own-file =
    let
      pConflict = ../tests/_fixtures/own-file-conflict.nix;
      pArgs = ../tests/_fixtures/own-file-args.nix;
      pArgsRo = ../tests/_fixtures/own-file-args-ro.nix;
      oDecl = {
        options.o = gm.mkOption { type = t.str; };
      };
      other = {
        _file = "/real/B.nix";
        config.o = "y";
      };
      pkgsAt = file: {
        _file = file;
        config._module.args.pkgs = "Q";
      };
    in
    {
      test-conflicting-definitions-name-the-path-modules-own-file = {
        expr =
          withControl
            (realize {
              modules = [
                oDecl
                pConflict
              ];
            })
            null
            (realize {
              modules = [
                oDecl
                pConflict
                other
              ];
            });
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `o' has conflicting definitions:\n- In `/real/B\\.nix': \"y\"\n- In `/real/PF\\.nix': \"x\"$";
        };
      };
      test-multiply-defined-module-argument-names-the-path-modules-own-file = {
        expr = withControl (realize { modules = moduleArgsReader ++ [ pArgs ]; }) null (realize {
          modules = moduleArgsReader ++ [
            pArgs
            (pkgsAt "/other.nix")
          ];
        });
        expectedError = {
          type = "ThrownError";
          msg = moduleArgsDupMsg "/other\\.nix, /real/AR\\.nix";
        };
      };
      test-read-only-module-args-refusal-names-the-path-modules-own-file = {
        expr =
          withControl
            (realize { modules = [ { options._module.args = gm.mkOption { readOnly = true; }; } ]; })
            null
            (realize {
              modules = [ pArgsRo ];
              specialArgs.mkOption = gm.mkOption;
            });
        expectedError = {
          type = "ThrownError";
          msg = "^gen-merge: the option `_module\\.args' is read-only, but it is defined more than once \\(the engine defines it too\\); defined in /real/AR\\.nix$";
        };
      };
    };
  # nixpkgs' `definition` record (ci/tests/definition-record.nix): a refusal names the RECORD's file,
  # not the enclosing module's, on an option and on a module argument (nixpkgs names `/r/B.nix` and
  # `/r/A.nix` in both). Each has a plain-definition control carrying the same message.
  flake.testsError.definition-record =
    let
      d = file: value: nixpkgsLib.mkDefinition { inherit file value; };
      conflictMsg = "^gen-merge: the option `x' has conflicting definitions:\n- In `/r/B\\.nix': false\n- In `/r/A\\.nix': true$";
      argMsg = "^gen-merge: module argument `foo' \\(`_module\\.args\\.foo'\\) is defined multiple times, and a module argument must be unique; defined in /r/B\\.nix, /r/A\\.nix$";
      conflict =
        a: b:
        builtins.deepSeq
          (gm.evalModuleTree { } [
            { options.x = gm.mkOption { type = t.bool; }; }
            a
            b
          ]).config.x
          null;
      freeformMsg = "^gen-merge: the freeform type is defined with types that do not merge \\(`attrsOf' over `int' and `attrsOf' over `string', whose element types do not merge: `int' and `string'\\); defined in /r/A\\.nix, /r/B\\.nix$";
      freeform =
        a: b:
        builtins.deepSeq
          (gm.evalModuleTree { } [
            a
            b
            { config.k = "v"; }
          ]).config
          null;
      argTwice =
        a: b:
        builtins.deepSeq
          (gm.evalModuleTree { } [
            { options.x = gm.mkOption { }; }
            a
            b
            (
              { foo, ... }:
              {
                config.x = foo;
              }
            )
          ]).config.x
          null;
    in
    {
      test-a-conflict-names-the-records-files = {
        expr =
          conflict
            {
              _file = "/m/1.nix";
              config.x = d "/r/A.nix" true;
            }
            {
              _file = "/m/2.nix";
              config.x = d "/r/B.nix" false;
            };
        expectedError = {
          type = "ThrownError";
          msg = conflictMsg;
        };
      };
      test-a-conflict-names-the-module-files-control = {
        expr =
          conflict
            {
              _file = "/r/A.nix";
              config.x = true;
            }
            {
              _file = "/r/B.nix";
              config.x = false;
            };
        expectedError = {
          type = "ThrownError";
          msg = conflictMsg;
        };
      };
      test-a-module-argument-twice-names-the-records-files = {
        expr =
          argTwice
            {
              _file = "/m/1.nix";
              config._module.args.foo = d "/r/A.nix" 1;
            }
            {
              _file = "/m/2.nix";
              config._module.args.foo = d "/r/B.nix" 2;
            };
        expectedError = {
          type = "ThrownError";
          msg = argMsg;
        };
      };
      # The freeform type's selection (`resolvedFreeform`) discharges too.
      test-two-freeform-types-name-the-records-files = {
        expr =
          freeform
            {
              _file = "/m/1.nix";
              config._module.freeformType = d "/r/A.nix" (t.attrsOf t.int);
            }
            {
              _file = "/m/2.nix";
              config._module.freeformType = d "/r/B.nix" (t.attrsOf t.str);
            };
        expectedError = {
          type = "ThrownError";
          msg = freeformMsg;
        };
      };
      test-two-freeform-types-name-the-module-files-control = {
        expr =
          freeform
            {
              _file = "/r/A.nix";
              config._module.freeformType = t.attrsOf t.int;
            }
            {
              _file = "/r/B.nix";
              config._module.freeformType = t.attrsOf t.str;
            };
        expectedError = {
          type = "ThrownError";
          msg = freeformMsg;
        };
      };
      test-a-module-argument-twice-names-the-module-files-control = {
        expr =
          argTwice
            {
              _file = "/r/A.nix";
              config._module.args.foo = 1;
            }
            {
              _file = "/r/B.nix";
              config._module.args.foo = 2;
            };
        expectedError = {
          type = "ThrownError";
          msg = argMsg;
        };
      };
    };
}
