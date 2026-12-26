let
  makeFamily = route: root: [
    "indexed-groups/1"
    route
    root
  ];
in
let
  flat =
    n:
    (
      if n.g == null then
        [ ]
      else
        [
          {
            inherit (n.g) name;
            value = n.g.positions;
          }
        ]
    )
    ++ builtins.concatMap flat (builtins.attrValues n.u);
  project = f: n: {
    g =
      if n.g == null then
        null
      else
        {
          inherit (n.g) name;
          positions = f n.g.name n.g.positions;
        };
    u = builtins.mapAttrs (_: project f) n.u;
  };
  build = route: root: [
    route
    root
  ];
  step = n: k: n.u.${k} or null;
  apply = f: v: if builtins.isList v then f (builtins.head v) (builtins.elemAt v 1) else v;
in
{
  inherit build;
  at =
    fam: key:
    if builtins.isList fam then
      apply (
        route: root:
        let
          steps = route key;
          n = if steps == null then null else builtins.foldl' step root steps;
        in
        if n == null || n.g == null || n.g.name != key then null else n.g.positions
      ) fam
    else
      fam.${key} or null;
  map =
    f: fam:
    if builtins.isList fam then
      apply (route: root: build route (project f root)) fam
    else
      builtins.mapAttrs f fam;
  all = apply (_: root: builtins.listToAttrs (flat root));
  send = apply makeFamily;
}
