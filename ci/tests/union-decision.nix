# One rehomed union nested in another. Its decision belongs to this application.
{
  modulesShLib,
  interface,
  genMergeVocab,
  ...
}:
let
  lib = modulesShLib;
  t = lib.types;
  tree =
    (t.oneOf [
      t.int
      t.str
      t.bool
      t.float
      t.path
      (t.attrsOf tree)
      (t.listOf tree)
    ])
    // {
      description = "TOML";
    };
  reuse = t.oneOf [
    t.int
    t.str
    (t.attrsOf tree)
    (t.str // { check = _: throw "LOSER-CHECK"; })
  ];
  decl = t.addCheck tree builtins.isAttrs;
  evaluate =
    type: values:
    lib.evalModules {
      modules = [ { options.p = lib.mkOption { inherit type; }; } ] ++ map (v: { config.p = v; }) values;
    };
  read = type: values: (evaluate type values).config.p;
  caught = x: !(builtins.tryEval (builtins.deepSeq x true)).success;
  child = interface.homedAt "evalModuleTree" [ "p" ] (
    t.oneOf [
      t.int
      t.str
      t.bool
      t.float
      t.path
      (t.attrsOf tree)
    ]
  );
  fold =
    x:
    (genMergeVocab.either x t.str).mergeDefs.threaded { }
      [ "p" ]
      [
        {
          file = "def";
          value = 7;
        }
      ];
  patch = changes: fold (child // { mergeDefs = child.mergeDefs // changes; });
  obs = t.listOf (t.either (t.int // { verify = v: if v == 7 then null else "bad"; }) t.str);
  probe =
    bad:
    obs
    // {
      functor = obs.functor // {
        name = "observer";
        type =
          payload:
          if
            builtins.attrNames payload.elemType.homedTypeAnswers != [
              "canNest"
              "containerAt"
              "isNesting"
            ]
          then
            throw "unexpected rehome fields"
          else if bad then
            throw "observer reached"
          else
            obs.functor.type payload;
      };
    };
  poisoned = t.str // {
    check = _: throw "losing check";
  };
  e = evaluate decl [ { x = 7; } ];
  free = lib.evalModules {
    modules = [
      {
        config._module.freeformType = t.attrsOf tree;
        config.x = 7;
      }
    ];
  };
in
{
  flake.tests.union-decision = {
    test-same-name-independent-bindings = {
      expr = [
        e.config.p
        (read decl [ { x = "s"; } ])
        (read decl [
          {
            x = [
              1
              2
            ];
          }
        ])
      ];
      expected = [
        { x = 7; }
        { x = "s"; }
        {
          x = [
            1
            2
          ];
        }
      ];
    };
    test-decision-sees-all-definitions = {
      expr = [
        (caught (
          read decl [
            { x = 7; }
            { x = "s"; }
          ]
        ))
        (caught (
          read decl [
            { x = "s"; }
            { x = 7; }
          ]
        ))
      ];
      expected = [
        true
        true
      ];
    };
    test-reused-int = {
      expr = read reuse [ 7 ];
      expected = 7;
    };
    test-reused-attrs = {
      expr = read reuse [ { x = 7; } ];
      expected = {
        x = 7;
      };
    };
    test-poison-skipped = {
      expr = [
        (read (t.either t.int poisoned) [ 7 ])
        (read decl [
          { x = lib.mkForce 7; }
          { x = lib.mkDefault (throw "losing default"); }
        ])
        ((lib.evalModules {
          modules = [
            {
              options.live = lib.mkOption { default = 7; };
              options.unused = lib.mkOption { type = decl; };
              config.unused = throw "unused";
            }
          ];
        }).config.live
        )
        (interface.homedAt "evalModuleTree" [ "p" ] (tree // { check = throw "unused check"; }))
        .homedTypeAnswers.canNest
      ];
      expected = [
        7
        { x = 7; }
        7
        true
      ];
    };
    test-rewrite-and-copy-are-authoritative = {
      expr = [
        (fold child)
        (caught (patch {
          headJudge = _: _: throw "edited head";
        }))
        (caught (patch {
          threaded =
            _: _: _:
            throw "edited fold";
        }))
        (caught (
          fold (
            child
            // {
              check = child.check // {
                __functor = _: _: throw "edited check";
              };
            }
          )
        ))
        (caught (read (t.addCheck tree (_: false)) [ { x = 7; } ]))
      ];
      expected = [
        7
        true
        true
        true
        true
      ];
    };
    test-copied-roles-are-read-afresh = {
      expr =
        let
          original = t.either t.int t.str;
          count = x: builtins.length (interface.importedWrapped x);
        in
        [
          (count original)
          (count (original // { carries.bad = t.bool; }))
          (caught (count (original // { nestedTypes = throw "demanded roles"; })))
        ];
      expected = [
        2
        1
        true
      ];
    };
    test-public-functor-observes-only-type-answers = {
      expr = [
        (read (probe false) [ [ 7 ] ])
        (caught (read (probe true) [ [ 7 ] ]))
      ];
      expected = [
        [ 7 ]
        true
      ];
    };
    test-no-staging-on-exports = {
      expr =
        let
          pub = e.options.p.type;
        in
        [
          free.config.x
          (builtins.any (x: x ? homedTypeAnswers) [
            pub
            (pub.functor.type pub.functor.payload)
            e.type
            e.warmDecision.options.p.type
            (e.extendModules { modules = [ ]; }).options.p.type
            free.optionDefs.freeform
            free._module.freeformType
          ])
        ];
      expected = [
        7
        false
      ];
    };
  };
}
