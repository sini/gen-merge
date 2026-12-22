# A STAGED DECLARATION VIEW SERVES THE WHOLE LEAF-AND-GROUP REDECLARATION. A group declared at a loc another module
# declares as a `submodule` leaf is one more declaration of that option (`nestedGroupDecls`), and a later staged pass
# that reads the loc's type at declaration time must see every declaring module, as nixpkgs' `evalModules` does: the
# staged view fold's mixed handler (`onRedeclare.nested`, the staged `optionsView` with-args branch of
# `lib/modules.nix`) types the loc by the value plane's own `redeclareDecl` join over every operand. Each cell reads
# the loc through a declaration-time reader whose own declaration is gen's (the branch the staged view serves) and
# compares the answer with nixpkgs' `evalModules` on the same modules.
# Seeds that red the cells here (each measured, with the cells it reds):
#   last-only     the handler answers the last operand alone (`nested = _: prelude.last`, the fold before this
#                 handler): group-last, leaf-last, both four-operand orders, specialargs-group-last and the unread
#                 sibling's cell, which reads one operand's keys
#   one-leaf-type a single leaf's loc typed over its sites by `fixupModuleSets` with `upTo.merged` the last operand's
#                 type (a group rebuilt with empty `specialArgs` in group-last order), the join skipped:
#                 specialargs-group-last alone
#   force-subs    the handler forces every sub-option's type of its join: the unread sibling's cell alone
#   own-all       every node counts as gen-owned (`own`'s `&&` turned `||`, on the fold before this handler): the
#                 foreign-reader twins of group-last and leaf-last red too
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  N = nixpkgsLib;
  field = N.mkOption { type = N.types.str; };
  leaf = {
    options.den = N.mkOption { type = N.types.submodule { options.sentinel = field; }; };
  };
  group = {
    options.den.lib = field;
  };
  single = {
    options.den = N.mkOption {
      type = N.types.submodule {
        options = {
          lib = field;
          sentinel = field;
        };
      };
    };
  };
  # a nixpkgs `submoduleWith` whose stated `specialArgs` a declaration-time reader reads back off the published type
  leafWith = {
    options.den = N.mkOption {
      type = N.types.submoduleWith {
        specialArgs.tag = "T";
        modules = [ { options.sentinel = field; } ];
      };
    };
  };
  # a sibling whose type is a throw nobody reads: the view's keys must not force it
  poisoned = {
    options.den.lazy = N.mkOption {
      type = throw "staged-sibling-content: an unread sibling type was forced";
    };
  };
  # the loc's sub-option keys at declaration time, each value a throw: a reader may test presence only
  project =
    { options, ... }:
    {
      _module.args.den = builtins.mapAttrs (
        _: _: throw "staged-sibling-content: a probe value was forced"
      ) (builtins.removeAttrs (options.den.type.getSubOptions [ "den" ]) [ "_module" ]);
    };
  # `want` over the keys; `mk` is the reading declaration's constructor (gen's, or nixpkgs' for the foreign twins)
  reader =
    mk: want:
    { den, ... }:
    {
      options.racks =
        if want den then
          mk.mkOption {
            type = mk.types.int;
            default = 1;
          }
        else
          throw "staged-sibling-content: keys seen ${builtins.toJSON (builtins.attrNames den)}";
    };
  run =
    modules:
    let
      result = ev: builtins.tryEval ev.config.racks;
    in
    {
      stock = result (N.evalModules { inherit modules; });
      gen = result (genMerge.evalModuleTree { specialArgs.lib = N; } modules);
    };
  served = {
    stock = {
      success = true;
      value = 1;
    };
    gen = {
      success = true;
      value = 1;
    };
  };
  cell = parts: mk: want: {
    expr = run (
      parts
      ++ [
        project
        (reader mk want)
      ]
    );
    expected = served;
  };
  both = d: d ? lib && d ? sentinel;
  four =
    let
      str = field;
      leafA.options.den = N.mkOption { type = N.types.submodule { options.a = str; }; };
      leafB.options.den = N.mkOption { type = N.types.submodule { options.b = str; }; };
      groupC.options.den.c = str;
      groupD.options.den.d = str;
    in
    {
      forward = [
        leafA
        groupC
        leafB
        groupD
      ];
      reverse = [
        groupD
        leafB
        groupC
        leafA
      ];
      want =
        d:
        builtins.attrNames d == [
          "a"
          "b"
          "c"
          "d"
        ];
    };
  # the published type's `specialArgs` names, read at declaration time
  specialArgsCell = parts: {
    expr = run (
      parts
      ++ [
        (
          { options, ... }:
          {
            _module.args.sa = builtins.attrNames (options.den.type.functor.payload.specialArgs or { });
          }
        )
        (
          { sa, ... }:
          {
            options.racks =
              if sa == [ "tag" ] then
                genMerge.mkOption {
                  type = genMerge.types.int;
                  default = 1;
                }
              else
                throw "staged-sibling-content: specialArgs seen ${builtins.toJSON sa}";
          }
        )
      ]
    );
    expected = served;
  };
in
{
  flake.tests.staged-sibling-content = {
    # the leaf before the group, the group before the leaf, and the one-declaration floor
    test-group-last = cell [ leaf group ] genMerge both;
    test-leaf-last = cell [ group leaf ] genMerge both;
    test-single-declaration = cell [ single ] genMerge both;
    # two leaves and two groups, in both orders: every operand's key, not the last one's
    test-four-operands-forward = cell four.forward genMerge four.want;
    test-four-operands-reverse = cell four.reverse genMerge four.want;
    # the published type keeps the leaf's own `specialArgs` in either order (a rebuilt group states none)
    test-specialargs-group-last = specialArgsCell [
      leafWith
      group
    ];
    test-specialargs-leaf-last = specialArgsCell [
      group
      leafWith
    ];
    # the same reads through a reader whose declaration is nixpkgs': the served branch, which this handler does not
    # reach, stays complete
    test-foreign-reader-group-last = cell [ leaf group ] N both;
    test-foreign-reader-leaf-last = cell [ group leaf ] N both;
    test-foreign-reader-single-declaration = cell [ single ] N both;
    # an unread sibling's throwing type stays unread under the handler's join, and the same throw fires once read
    test-an-unread-sibling-type-stays-unforced = cell [ leaf group poisoned ] genMerge (
      d: d ? lib && d ? lazy && d ? sentinel
    );
    test-the-unread-sibling-type-is-live-when-read = {
      expr = builtins.mapAttrs (_: r: r.success) (run [
        leaf
        group
        poisoned
        (
          { options, ... }:
          {
            _module.args.lazyType = (options.den.type.getSubOptions [ "den" ]).lazy.type;
          }
        )
        (
          { lazyType, ... }:
          {
            options.racks = builtins.seq lazyType (
              genMerge.mkOption {
                type = genMerge.types.int;
                default = 1;
              }
            );
          }
        )
      ]);
      expected = {
        stock = false;
        gen = false;
      };
    };
  };
}
