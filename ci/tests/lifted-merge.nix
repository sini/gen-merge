{ genMerge, ... }:
let
  m = genMerge;
  lift = m.liftedMerge false [ ] [ "lift" ];
  opt = m.mkOption { type = m.types.listOf m.types.str; };
  read =
    definitions:
    let
      r = m.evalModuleTree { } ([ { options.x = opt; } ] ++ map (x: { inherit x; }) definitions);
    in
    {
      inherit (r.config) x;
      inherit (r.options.x) highestPrio;
    };
  partial =
    defs:
    (m.evalModuleTree { } (
      [
        {
          options.p = m.mkOption {
            type = m.partialSubmodule { options.y = opt; };
            default = { };
          };
        }
      ]
      ++ map (y: { p = { inherit y; }; }) defs
    )).config.p.y;
  weak = m.mkOverride 1501 [ "independent" ];
in
{
  flake.tests.lifted-merge = {
    test-only-authored-definitions-compete = {
      expr = map read [
        [
          lift
          weak
        ]
        [
          (m.liftedMerge true (m.mkDefault [ "lost" ]) [ "lift" ])
          (m.mkForce [ "win" ])
        ]
      ];
      expected = [
        {
          x = [
            "independent"
            "lift"
          ];
          highestPrio = 1501;
        }
        {
          x = [
            "win"
            "lift"
          ];
          highestPrio = 50;
        }
      ];
    };
    test-partial-without-default = {
      expr = [
        (partial [ lift ])
        (partial [
          lift
          weak
        ])
      ];
      expected = [
        (m.mkMerge [
          (m.mkIf false { })
          lift
        ])
        (m.mkMerge [
          weak
          lift
        ])
      ];
    };
    test-imported-role-cannot-set-argument-priority = {
      expr =
        (m.evalModuleTree { } [ { imports = [ { _module.args = m.liftedMerge false [ ] [ ]; } ]; } ])
        .options._module.args.highestPrio;
      expected = 100;
    };
  };
}
