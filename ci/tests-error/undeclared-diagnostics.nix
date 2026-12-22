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
  modulesShLib,
  ...
}:
let
  H = import ./_helpers.nix { inherit evalRequest genMerge; };
  inherit (H)
    cfg
    gm
    realize
    t
    withControl
    ;
in
{
  # The undeclared-option refusal's text beyond its defs block is nixpkgs': the `Did you mean`
  # suggestion, the two hint paragraphs, and the pretty-printed definition value.
  # Every fixture is evaluated by this engine AND by nixpkgs' `lib.evalModules`
  # against the one expected text, except where the value is a set or a list: this engine prints
  # that as `<a set>` or `<a list>` (den-hoag-3o8ak, `expectEngine`), the rest of the text unchanged.
  flake.testsError.undeclared-diagnostic =
    let
      # The fixtures are engine-neutral: `L` is the engine's own library (`mkOption`, `types`,
      # `mkIf`, `mkDefault`, `mkMerge`, `mkForce`).
      fixtures =
        L:
        let
          int = L.types.int;
          mkOption = L.mkOption;
          decl = {
            _file = "/virtual/decl.nix";
            options.x = mkOption {
              type = int;
              default = 0;
            };
          };
          declSub = {
            _file = "/virtual/decl.nix";
            options.s = mkOption {
              type = L.types.submodule {
                options.k = mkOption {
                  type = int;
                  default = 0;
                };
              };
              default = { };
            };
          };
          declGrp = {
            _file = "/virtual/decl.nix";
            options.a.k = mkOption {
              type = int;
              default = 0;
            };
            options.x = mkOption {
              type = int;
              default = 0;
            };
          };
          d = v: {
            _file = "/virtual/d.nix";
            config = v;
          };
          e = v: {
            _file = "/virtual/e.nix";
            config = v;
          };
          f = v: {
            _file = "/virtual/f.nix";
            config = v;
          };
          declN = names: {
            _file = "/virtual/decl.nix";
            options = builtins.listToAttrs (
              map (n: {
                name = n;
                value = mkOption {
                  type = int;
                  default = 0;
                };
              }) names
            );
          };
        in
        {
          a = [
            decl
            (d { y = 1; })
          ];
          near = [
            decl
            (d { xx = 1; })
          ];
          noopts = [ (d { y = 1; }) ];
          noopts_modonly = [
            {
              _file = "/virtual/decl.nix";
              options._module.extra = mkOption {
                type = int;
                default = 0;
              };
            }
            (d { y = 1; })
          ];
          emptysub = [
            {
              _file = "/virtual/decl.nix";
              options.s = mkOption {
                type = L.types.submodule { };
                default = { };
              };
            }
            (d { s.bogus = 1; })
          ];
          emptysub2 = [
            {
              _file = "/virtual/decl.nix";
              options.s = mkOption {
                type = L.types.submodule {
                  options.t = mkOption {
                    type = L.types.submodule { };
                    default = { };
                  };
                };
                default = { };
              };
            }
            (d { s.t.bogus = 1; })
          ];
          noopts_deep = [ (d { y.q = 1; }) ];
          sg_far = [
            (declN [ "x" ])
            (d { qqqqqqqq = 1; })
          ];
          sg_two = [
            (declN [
              "alpha"
              "alphb"
            ])
            (d { alphc = 1; })
          ];
          sg_three = [
            (declN [
              "alpha"
              "alphb"
              "alphd"
            ])
            (d { alphc = 1; })
          ];
          sg_four = [
            (declN [
              "alpha"
              "alphb"
              "alphd"
              "alphe"
              "zzzzz"
            ])
            (d { alphc = 1; })
          ];
          sg_tie = [
            (declN [
              "ba"
              "ab"
              "aa"
              "bb"
            ])
            (d { cc = 1; })
          ];
          sg_99 = [
            (declN ((builtins.genList (i: "opt${toString i}") 98) ++ [ "target" ]))
            (d { targat = 1; })
          ];
          sg_100 = [
            (declN ((builtins.genList (i: "opt${toString i}") 99) ++ [ "target" ]))
            (d { targat = 1; })
          ];
          sg_100far = [
            (declN ((builtins.genList (i: "opt${toString i}") 99) ++ [ "target" ]))
            (d { zzzzzzzzzz = 1; })
          ];
          # `levenshteinAtMost 2 "abaa" "aabaa"` is false although their distance is 1 (the common
          # prefix and suffix overlap): nixpkgs suggests nothing, and so must the port
          sg_100lv = [
            (declN ((builtins.genList (i: "opt${toString i}") 99) ++ [ "aabaa" ]))
            (d { abaa = 1; })
          ];
          sg_100three = [
            (declN ((builtins.genList (i: "optionname${toString i}") 100)))
            (d { optionnam1 = 1; })
          ];
          sg_quote = [
            {
              _file = "/virtual/decl.nix";
              options."a.b" = mkOption {
                type = int;
                default = 0;
              };
              options."if" = mkOption {
                type = int;
                default = 0;
              };
            }
            (d { "a.c" = 1; })
          ];
          sg_grp = [
            declGrp
            (d { a.kk = 1; })
          ];
          sg_grproot = [
            declGrp
            (d { xa = 1; })
          ];
          sg_modroot = [
            decl
            (d { _modul = 1; })
          ];
          sg_modsub = [
            declSub
            (d { s._modul = 1; })
          ];
          sg_subnear = [
            declSub
            (d { s.kk = 1; })
          ];
          mod_arg = [
            decl
            {
              _file = "/virtual/d.nix";
              config._module.arg = {
                pkgs = 1;
              };
            }
          ];
          mod_bogus = [
            decl
            {
              _file = "/virtual/d.nix";
              config._module.bogus = 1;
            }
          ];
          mod_far = [
            decl
            {
              _file = "/virtual/d.nix";
              config._module.qqqqqq = 1;
            }
          ];
          mod_sub = [
            declSub
            {
              _file = "/virtual/d.nix";
              config.s._module.bogus = 1;
            }
          ];
          mod_user = [
            decl
            {
              _file = "/virtual/u.nix";
              options._module.extra = mkOption {
                type = int;
                default = 0;
              };
            }
            {
              _file = "/virtual/d.nix";
              config._module.extr = 1;
            }
          ];
          attrv = [
            decl
            (d {
              y = {
                a = 1;
                b = 2;
                c = [
                  1
                  2
                  3
                ];
              };
            })
          ];
          deep = [
            decl
            (d { y.q.r = 1; })
          ];
          mkif = [
            decl
            (d (L.mkIf false { y = 1; }))
          ];
          mkdef = [
            decl
            (d { y = L.mkDefault 1; })
          ];
          mkmerge = [
            decl
            (d (
              L.mkMerge [
                { y = 1; }
                { z = 2; }
              ]
            ))
          ];
          mkover = [
            decl
            (d { y = L.mkForce 1; })
            (e { y = 2; })
          ];
          v_str = [
            decl
            (d { y = "a\nb"; })
          ];
          v_strq = [
            decl
            (d { y = "he said \"hi\" \\ \${x}"; })
          ];
          v_strml = [
            decl
            (d { y = "line1\nline'' two\${z}\n"; })
          ];
          v_strmlnt = [
            decl
            (d { y = "line1\nline2"; })
          ];
          v_emptyset = [
            decl
            (d { y = { }; })
          ];
          v_emptylist = [
            decl
            (d { y = [ ]; })
          ];
          v_fn = [
            decl
            (d { y = x: x; })
          ];
          v_fnargs = [
            decl
            (d {
              y =
                {
                  a,
                  b ? 1,
                  ...
                }:
                a;
            })
          ];
          v_functor = [
            decl
            (d {
              y = {
                __functor = self: x: x;
              };
            })
          ];
          v_functorargs = [
            decl
            (d {
              y = {
                __functor = self: { a }: a;
              };
            })
          ];
          v_drv = [
            decl
            (d {
              y = {
                type = "derivation";
                name = "hello-1.0";
                outPath = "/x";
              };
            })
          ];
          v_float = [
            decl
            (d { y = 1.5; })
          ];
          v_int = [
            decl
            (d { y = 7; })
          ];
          v_null = [
            decl
            (d { y = null; })
          ];
          v_bool = [
            decl
            (d { y = true; })
          ];
          v_long = [
            decl
            (d {
              y = {
                a = 1;
                b = 2;
                c = 3;
                d = 4;
                e = 5;
                f = 6;
                g = 7;
              };
            })
          ];
          v_five = [
            decl
            (d {
              y = {
                a = 1;
                b = 2;
                c = 3;
              };
            })
          ];
          v_six = [
            decl
            (d {
              y = {
                a = 1;
                b = 2;
                c = 3;
                d = 4;
              };
            })
          ];
          v_deep11 = [
            decl
            (d {
              y = {
                a.b.c.d.e.f.g.h.i.j.k.l.m = 1;
              };
            })
          ];
          v_deeplist = [
            decl
            (d { y = builtins.foldl' (acc: _: [ acc ]) 1 (builtins.genList (x: x) 12); })
          ];
          v_cyc = [
            decl
            (d {
              y =
                let
                  a = {
                    self = a;
                  };
                in
                a;
            })
          ];
          v_names = [
            decl
            (d {
              y = {
                "a.b" = 1;
                "if" = 2;
                "9x" = 3;
                ok_1 = 4;
                "x'y" = 5;
                "$z" = 6;
              };
            })
          ];
          v_listsets = [
            decl
            (d {
              y = [
                { a = 1; }
                "s"
                [
                  1
                  2
                ]
              ];
            })
          ];
          v_throwin = [
            decl
            (d {
              y = {
                a = 1;
                b = throw "INNER";
              };
            })
          ];
          v_listthrowin = [
            decl
            (d {
              y = [
                1
                (throw "ELEM2")
              ];
            })
          ];
          v_special = [
            decl
            (d {
              y = {
                __toString = self: "s";
                v = 1;
              };
            })
          ];
          v_nestdeep = [
            declSub
            (d {
              s.bogus = {
                p = {
                  q = [
                    1
                    2
                  ];
                };
              };
            })
          ];
          v_dthrow10 = [
            decl
            (d {
              y = {
                a.b.c.d.e.f.g.h.i.j = throw "DEEP10";
              };
            })
          ];
          v_dthrow11 = [
            decl
            (d {
              y = {
                a.b.c.d.e.f.g.h.i.j.k = throw "DEEP11";
              };
            })
          ];
          v_dthrowlist = [
            decl
            (d { y = builtins.foldl' (acc: _: [ acc ]) (throw "DEEPL") (builtins.genList (x: x) 11); })
          ];
          vthrow = [
            decl
            (d { y = throw "VALUEBOOM"; })
          ];
          vlist = [
            decl
            (d { y = [ (throw "ELEM") ]; })
          ];
        };
      expect = {
        a = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `x'?";
        near = "The option `xx' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `x'?";
        noopts = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nIt seems as if you're trying to declare an option by placing it into `config' rather than `options'!\n";
        noopts_modonly = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nIt seems as if you're trying to declare an option by placing it into `config' rather than `options'!\n";
        emptysub = "The option `s.bogus' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nHowever there are no options defined in `s'. Are you sure you've\ndeclared your options properly? This can happen if you e.g. declared your options in `types.submodule'\nunder `config' rather than `options'.\n";
        emptysub2 = "The option `s.t.bogus' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nHowever there are no options defined in `s.t'. Are you sure you've\ndeclared your options properly? This can happen if you e.g. declared your options in `types.submodule'\nunder `config' rather than `options'.\n";
        noopts_deep = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      q = 1;\n    }\n\nIt seems as if you're trying to declare an option by placing it into `config' rather than `options'!\n";
        sg_far = "The option `qqqqqqqq' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `x'?";
        sg_two = "The option `alphc' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `alpha' or `alphb'?";
        sg_three = "The option `alphc' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `alpha', `alphb' or `alphd'?";
        sg_four = "The option `alphc' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `alpha', `alphb' or `alphd'?";
        sg_tie = "The option `cc' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `aa', `ab' or `ba'?";
        sg_99 = "The option `targat' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `target', `opt0' or `opt1'?";
        sg_100 = "The option `targat' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `target'?";
        sg_100far = "The option `zzzzzzzzzz' does not exist. Definition values:\n- In `/virtual/d.nix': 1";
        sg_100lv = "The option `abaa' does not exist. Definition values:\n- In `/virtual/d.nix': 1";
        sg_100three = "The option `optionnam1' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `optionname1', `optionname0' or `optionname10'?";
        sg_quote = "The option `\"a.c\"' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `\"a.b\"' or `\"if\"'?";
        sg_grp = "The option `a.kk' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `a.k'?";
        sg_grproot = "The option `xa' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `a' or `x'?";
        sg_modroot = "The option `_modul' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `x'?";
        sg_modsub = "The option `s._modul' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `s.k'?";
        sg_subnear = "The option `s.kk' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `s.k'?";
        mod_arg = "The option `_module.arg' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      pkgs = 1;\n    }\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
        mod_bogus = "The option `_module.bogus' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
        mod_far = "The option `_module.qqqqqq' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
        mod_sub = "The option `s._module.bogus' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `s._module.args', `s._module.check' or `s._module.specialArgs'?";
        mod_user = "The option `_module.extr' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `_module.extra', `_module.args' or `_module.check'?";
        attrv = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      a = 1;\n      b = 2;\n      c = [\n        1\n    ...\n\nDid you mean `x'?";
        deep = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      q = {\n        r = 1;\n      };\n    }\n\nDid you mean `x'?";
        mkif = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      _type = \"if\";\n      condition = false;\n      content = 1;\n    }\n\nDid you mean `x'?";
        mkdef = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      _type = \"override\";\n      content = 1;\n      priority = 1000;\n    }\n\nDid you mean `x'?";
        mkmerge = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': 1\n\nDid you mean `x'?";
        mkover = "The option `y' does not exist. Definition values:\n- In `/virtual/e.nix': 2\n\nDid you mean `x'?";
        v_str = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    ''\n      a\n      b''\n\nDid you mean `x'?";
        v_strq = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': \"he said \\\"hi\\\" \\\\ \\\${x}\"\n\nDid you mean `x'?";
        v_strml = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    ''\n      line1\n      line''' two''\${z}\n    ''\n\nDid you mean `x'?";
        v_strmlnt = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    ''\n      line1\n      line2''\n\nDid you mean `x'?";
        v_emptyset = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': { }\n\nDid you mean `x'?";
        v_emptylist = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': [ ]\n\nDid you mean `x'?";
        v_fn = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': <function>\n\nDid you mean `x'?";
        v_fnargs = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': <function, args: {a, b?}>\n\nDid you mean `x'?";
        v_functor = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': <function>\n\nDid you mean `x'?";
        v_functorargs = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': <function, args: {a}>\n\nDid you mean `x'?";
        v_drv = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': <derivation hello-1.0>\n\nDid you mean `x'?";
        v_float = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': 1.5\n\nDid you mean `x'?";
        v_int = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': 7\n\nDid you mean `x'?";
        v_null = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': null\n\nDid you mean `x'?";
        v_bool = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': true\n\nDid you mean `x'?";
        v_long = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      a = 1;\n      b = 2;\n      c = 3;\n      d = 4;\n    ...\n\nDid you mean `x'?";
        v_five = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      a = 1;\n      b = 2;\n      c = 3;\n    }\n\nDid you mean `x'?";
        v_six = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      a = 1;\n      b = 2;\n      c = 3;\n      d = 4;\n    ...\n\nDid you mean `x'?";
        v_deep11 = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      a = {\n        b = {\n          c = {\n            d = {\n    ...\n\nDid you mean `x'?";
        v_deeplist = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    [\n      [\n        [\n          [\n            [\n    ...\n\nDid you mean `x'?";
        v_cyc = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      self = {\n        self = {\n          self = {\n            self = {\n    ...\n\nDid you mean `x'?";
        v_names = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      \"\\$z\" = 6;\n      \"9x\" = 3;\n      \"a.b\" = 1;\n      \"if\" = 2;\n    ...\n\nDid you mean `x'?";
        v_listsets = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    [\n      {\n        a = 1;\n      }\n      \"s\"\n    ...\n\nDid you mean `x'?";
        v_throwin = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix'\n\nDid you mean `x'?";
        v_listthrowin = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix'\n\nDid you mean `x'?";
        v_special = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      __toString = <function>;\n      v = 1;\n    }\n\nDid you mean `x'?";
        v_nestdeep = "The option `s.bogus' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      p = {\n        q = [\n          1\n          2\n    ...\n\nDid you mean `s.k'?";
        v_dthrow10 = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix'\n\nDid you mean `x'?";
        v_dthrow11 = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    {\n      a = {\n        b = {\n          c = {\n            d = {\n    ...\n\nDid you mean `x'?";
        v_dthrowlist = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix':\n    [\n      [\n        [\n          [\n            [\n    ...\n\nDid you mean `x'?";
        vthrow = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix'\n\nDid you mean `x'?";
        vlist = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix'\n\nDid you mean `x'?";
      };
      # den-hoag-3o8ak's stated shortfall: a set or a list prints its kind, since printing its members
      # could force one that aborts. Every other line of the text is nixpkgs'.
      kindY =
        k:
        "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': <a ${k}>\n\nDid you mean `x'?";
      expectEngine = expect // {
        attrv = kindY "set";
        deep = kindY "set";
        mkif = kindY "set";
        mkdef = kindY "set";
        mod_arg = "The option `_module.arg' does not exist. Definition values:\n- In `/virtual/d.nix': <a set>\n\nDid you mean `_module.args', `_module.check' or `_module.specialArgs'?";
        noopts_deep = "The option `y' does not exist. Definition values:\n- In `/virtual/d.nix': <a set>\n\nIt seems as if you're trying to declare an option by placing it into `config' rather than `options'!\n";
        v_emptyset = kindY "set";
        v_emptylist = kindY "list";
        v_functor = kindY "set";
        v_functorargs = kindY "set";
        v_drv = kindY "set";
        v_long = kindY "set";
        v_five = kindY "set";
        v_six = kindY "set";
        v_deep11 = kindY "set";
        v_deeplist = kindY "list";
        v_cyc = kindY "set";
        v_names = kindY "set";
        v_listsets = kindY "list";
        v_throwin = kindY "set";
        v_listthrowin = kindY "list";
        v_special = kindY "set";
        v_nestdeep = "The option `s.bogus' does not exist. Definition values:\n- In `/virtual/d.nix': <a set>\n\nDid you mean `s.k'?";
        v_dthrow10 = kindY "set";
        v_dthrow11 = kindY "set";
        v_dthrowlist = kindY "list";
        vlist = kindY "list";
      };
      # The whole message, anchored. A hint paragraph ends in a newline, which nix-unit reads in the
      # thrown message and `ci --tests-error` cannot (it reads stderr, trailing whitespace stripped),
      # so that one newline is optional; the differential sweep holds it byte for byte.
      anchored =
        text:
        if nixpkgsLib.hasSuffix "\n" text then
          "^${nixpkgsLib.escapeRegex (nixpkgsLib.removeSuffix "\n" text)}\n?$"
        else
          "^${nixpkgsLib.escapeRegex text}$";
      # One cell per engine per fixture: the SAME anchored text is expected of this engine and of
      # nixpkgs' `lib.evalModules`, so the parity is asserted by the pair and a nixpkgs bump that
      # moves its text turns the second red. Each is paired with its own live arm: the fixture with
      # `check` off must evaluate.
      genCell = n: {
        expr =
          withControl
            (realize {
              modules = (fixtures gm).${n};
              check = false;
            })
            null
            (realize {
              modules = (fixtures gm).${n};
            });
        expectedError = {
          type = "ThrownError";
          msg = anchored expectEngine.${n};
        };
      };
      # The stock surface (the replacement bar's bridge) runs this engine's refusal too, so it prints
      # the same text: a value whose top level throws is omitted as nixpkgs omits it, a set prints
      # its kind, a scalar keeps nixpkgs' bytes.
      seamCell = n: {
        expr =
          withControl
            (builtins.deepSeq
              (modulesShLib.evalModules {
                modules = (fixtures modulesShLib).${n} ++ [ { _module.check = false; } ];
              }).config
              null
            )
            null
            (
              builtins.deepSeq (modulesShLib.evalModules { modules = (fixtures modulesShLib).${n}; }).config null
            );
        expectedError = {
          type = "ThrownError";
          msg = anchored expectEngine.${n};
        };
      };
      npCell = n: {
        expr =
          withControl
            (builtins.deepSeq
              (nixpkgsLib.evalModules {
                modules = (fixtures nixpkgsLib).${n} ++ [ { _module.check = false; } ];
              }).config
              null
            )
            null
            (builtins.deepSeq (nixpkgsLib.evalModules { modules = (fixtures nixpkgsLib).${n}; }).config null);
        expectedError = {
          type = "ThrownError";
          msg = anchored expect.${n};
        };
      };
    in
    builtins.listToAttrs (
      builtins.concatMap (n: [
        {
          name = "test-${n}-engine";
          value = genCell n;
        }
        {
          name = "test-${n}-nixpkgs";
          value = npCell n;
        }
      ]) (builtins.attrNames expect)
      ++
        map
          (n: {
            name = "test-${n}-seam";
            value = seamCell n;
          })
          [
            "vthrow"
            "v_throwin"
            "v_int"
          ]
    );
  # The undeclared-option refusal names ONE definition's file, as nixpkgs' `showDefs [ firstDef ]`
  # does: the root's LAST module definition of a name, a submodule's FIRST, and
  # among several names the first by NAME across a level's own keys and declared groups. Every
  # cell pairs its refusal with the same evaluation minus the offending definition (a live arm).
  flake.testsError.undeclared-file =
    let
      declX = {
        _file = "/virtual/decl.nix";
        options.x = gm.mkOption {
          type = t.int;
          default = 0;
        };
      };
      declSub = {
        _file = "/virtual/decl.nix";
        options.s = gm.mkOption {
          type = t.submodule {
            options.k = gm.mkOption {
              type = t.int;
              default = 0;
            };
          };
          default = { };
        };
      };
      declGrp = {
        _file = "/virtual/decl.nix";
        options.a.k = gm.mkOption {
          type = t.int;
          default = 0;
        };
        options.x = gm.mkOption {
          type = t.int;
          default = 0;
        };
      };
      declDeep = {
        _file = "/virtual/decl.nix";
        options.a.b.k = gm.mkOption {
          type = t.int;
          default = 0;
        };
      };
      at = file: config: {
        _file = "/virtual/${file}.nix";
        inherit config;
      };
      refuse =
        base: mods:
        withControl (realize { modules = base; }) null (realize {
          modules = base ++ mods;
        });
      msg =
        opt: file: tail:
        "^The option `${opt}' does not exist\\. Definition values:\n- In `/virtual/${file}\\.nix'${tail}$";
    in
    {
      test-one-definition-names-its-file = {
        expr = refuse [ declX ] [ (at "d" { y = 1; }) ];
        expectedError = {
          type = "ThrownError";
          msg = msg "y" "d" ": 1\n\nDid you mean `x'\\?";
        };
      };
      # At the root nixpkgs names the LAST module's definition.
      test-root-two-files-names-the-last-module = {
        expr =
          refuse
            [ declX ]
            [
              (at "d" { y = 1; })
              (at "e" { y = 2; })
            ];
        expectedError = {
          type = "ThrownError";
          msg = msg "y" "e" ": 2\n\nDid you mean `x'\\?";
        };
      };
      test-root-three-files-names-the-last-module = {
        expr =
          refuse
            [ declX ]
            [
              (at "f" { y = 3; })
              (at "e" { y = 2; })
              (at "d" { y = 1; })
            ];
        expectedError = {
          type = "ThrownError";
          msg = msg "y" "d" ": 1\n\nDid you mean `x'\\?";
        };
      };
      test-submodule-key-names-its-file = {
        expr = refuse [ declSub ] [ (at "d" { s.bogus = 1; }) ];
        expectedError = {
          type = "ThrownError";
          msg = msg "s\\.bogus" "d" ": 1\n\nDid you mean `s.k'\\?";
        };
      };
      # In a submodule nixpkgs names the FIRST definition, the reverse of the root.
      test-submodule-two-files-names-the-first-module = {
        expr =
          refuse
            [ declSub ]
            [
              (at "d" { s.bogus = 1; })
              (at "e" { s.bogus = 2; })
            ];
        expectedError = {
          type = "ThrownError";
          msg = msg "s\\.bogus" "d" ": 1\n\nDid you mean `s.k'\\?";
        };
      };
      # A path module is named by the `_file` its own content sets.
      test-path-module-is-named-by-its-own-file = {
        expr = refuse [ declX ] [ ../tests/_fixtures/own-file-bogus.nix ];
        expectedError = {
          type = "ThrownError";
          msg = "^The option `bogus' does not exist\\. Definition values:\n- In `/real/PF\\.nix': 1\n\nDid you mean `x'\\?$";
        };
      };
      # The head is the first by NAME across a level's own keys and declared groups, as nixpkgs'
      # `head merged.unmatchedDefns`: group `a` sorts before the root key `z`, so `a.bogus` is named
      # (file d), where the own-keys-first order named `z` (file e).
      test-group-sorting-before-an-own-key-is-named-first = {
        expr =
          refuse
            [ declGrp ]
            [
              (at "d" { a.bogus = 1; })
              (at "e" { z = 2; })
            ];
        expectedError = {
          type = "ThrownError";
          msg = msg "a\\.bogus" "d" ": 1\n\nDid you mean `a.k'\\?";
        };
      };
      test-own-key-sorting-before-a-group-is-named-first = {
        expr =
          refuse
            [ declGrp ]
            [
              (at "d" { a.bogus = 1; })
              (at "e" { "0" = 2; })
            ];
        expectedError = {
          type = "ThrownError";
          msg = msg "\"0\"" "e" ": 2\n\nDid you mean `a' or `x'\\?";
        };
      };
      # The same order one level down: group `b` sorts before the own key `m` inside `a`.
      test-nested-group-sorting-before-an-own-key-is-named-first = {
        expr =
          refuse
            [ declDeep ]
            [
              (at "d" {
                a.m = 1;
                a.b.q = 2;
              })
            ];
        expectedError = {
          type = "ThrownError";
          msg = msg "a\\.b\\.q" "d" ": 2\n\nDid you mean `a.b.k'\\?";
        };
      };
      # nixpkgs renders the value under `tryEval` and omits it when that throws, so a `throw` in
      # the misplaced key's value never replaces the refusal that names the key (ADR-0025 item 1).
      test-a-throwing-value-is-omitted-and-the-key-is-still-named = {
        expr = refuse [ declX ] [ (at "d" { y = throw "VALUEBOOM"; }) ];
        expectedError = {
          type = "ThrownError";
          msg = msg "y" "d" "\n\nDid you mean `x'\\?";
        };
      };
    };
}
