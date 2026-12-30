gm:
let
  t = gm.types;
  # An element type whose `entry` records what it was handed: the attribute names of the seed record
  # (`handed`) and its `declAt` (`seen`). `own` is extra modules of the type itself.
  elemWith =
    flag: own:
    let
      sub = t.submodule (
        [
          {
            options.tag = gm.mkOption {
              type = t.str;
              default = "";
            };
            options.seen = gm.mkOption {
              type = t.listOf t.anything;
              default = [ ];
            };
            options.handed = gm.mkOption {
              type = t.listOf t.anything;
              default = [ ];
            };
            options.inner = gm.mkOption {
              type = t.listOf (elemWith true [ ]);
              default = [ ];
            };
          }
        ]
        ++ own
      );
      n = sub.nests;
    in
    t.defineType (
      sub
      // {
        nests =
          n
          // {
            entry = d: {
              imports = [ (n.entry { inherit (d) file value; }) ];
              config.seen = [ (d.declAt or null) ];
              config.handed = [ (builtins.attrNames d) ];
            };
          }
          // (if flag then { declAt = true; } else { });
      }
    );
in
elemWith
