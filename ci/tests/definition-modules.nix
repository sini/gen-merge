# A DECLARATION THAT STATES `modIndex` IS SERVED EACH DEFINITION'S DECLARING-MODULE ORDINAL (den-hoag-0f82s,
# M8/T12). Only such a declaration: every other option record is nixpkgs' names exactly, and its merge pays
# nothing for the field (the runner's `definition-modules-cost`, ci/tests-process.nix).
# `definitionModules` is aligned with `definitionsWithLocations`: entry i is the ordinal of the module
# that declared definition i (the `modIndex` gen-merge's declaration anchor reads, `declAnchorOf`), and
# `null` for an option's default. The ordinals rise in the order the definitions are served, which is
# the merge's own definition order: module order inside a submodule, its reverse at an evaluation's
# root and one nesting further down, as nixpkgs orders definitions. A reader orders definitions of one
# tree by it (gen-aspects' `includes` reader, which places a lifted definition as a definition of its
# own module). It is a field nixpkgs' record lacks (ADR-0039): an asking record's names are nixpkgs' plus
# exactly this one and the declaration's own `modIndex`, and `definitionsWithLocations` keeps nixpkgs'
# `{ file; value; }` shape. RED at gen-merge 82428d47: the field is absent (`"absent"` in every cell
# reading it).
{
  genMerge,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  nl = nixpkgsLib;
  T = gm.types;
  ls = T.listOf T.str;
  # a declaration that asks for the ordinals
  asks = d: gm.mkOption (d // { modIndex = true; });
  # a submodule that reads its own option's served ordinals back through its `options` argument
  sub = T.submodule (
    { options, ... }:
    {
      options.x = asks {
        type = ls;
        default = [ ];
      };
      options.m = gm.mkOption {
        type = T.raw;
        default = null;
      };
      options.w = gm.mkOption {
        type = T.raw;
        default = null;
      };
      config.m = options.x.definitionModules or "absent";
      config.w = map (d: d.value) options.x.definitionsWithLocations;
    }
  );
  nsub = T.submodule {
    options.s = gm.mkOption {
      type = sub;
      default = { };
    };
  };
  ev = ms: gm.evalModuleTree { } ms;
  three =
    f:
    map (v: { config = f [ v ]; }) [
      "a"
      "b"
      "c"
    ];
  root = ev (
    [ { options.x = asks { type = ls; }; } ]
    ++ three (v: {
      x = v;
    })
  );
  subE = ev (
    [ { options.s = gm.mkOption { type = sub; }; } ]
    ++ three (v: {
      s.x = v;
    })
  );
  attrE = ev (
    [ { options.s = gm.mkOption { type = T.attrsOf sub; }; } ]
    ++ three (v: {
      s.k.x = v;
    })
  );
  nestE = ev (
    [ { options.n = gm.mkOption { type = nsub; }; } ]
    ++ three (v: {
      n.s.x = v;
    })
  );
  at = {
    root = {
      m = root.options.x.definitionModules or "absent";
      w = map (d: d.value) root.options.x.definitionsWithLocations;
    };
    sub = { inherit (subE.config.s) m w; };
    attr = { inherit (attrE.config.s.k) m w; };
    nest = { inherit (nestE.config.n.s) m w; };
  };
  rising =
    l:
    builtins.isList l
    && builtins.all (i: builtins.elemAt l i < builtins.elemAt l (i + 1)) (
      builtins.genList (i: i) (builtins.length l - 1)
    );
  # priorities and an order marker beside a default, through both engines
  prio = M: mk: [
    {
      options.x = mk {
        type = M.types.listOf M.types.str;
        default = [ "d" ];
      };
      options.y = mk {
        type = M.types.listOf M.types.str;
        default = [ "d" ];
      };
      options.z = mk {
        type = M.types.listOf M.types.str;
      };
    }
    { config.x = [ "a" ]; }
    { config.x = M.mkBefore [ "b" ]; }
    { config.z = M.mkDefault [ "lost" ]; }
    { config.z = [ "won" ]; }
  ];
  gp = (ev (prio gm asks)).options;
  np = (nl.evalModules { modules = prio nl nl.mkOption; }).options;
  plain = M: mk: [
    { options.p = mk { type = M.types.listOf M.types.str; }; }
    { config.p = [ "a" ]; }
    { config.p = [ "b" ]; }
  ];
  gpl = (ev (plain gm asks)).options.p;
  # the same declaration not asking
  gpn = (ev (plain gm gm.mkOption)).options.p;
  npl = (nl.evalModules { modules = plain nl nl.mkOption; }).options.p;
in
{
  flake.tests.definition-modules = {
    # entry i names definition i's module, at every depth and under priorities and an order marker
    test-aligned-with-definitionsWithLocations = {
      expr =
        builtins.mapAttrs (_: r: builtins.isList r.m && builtins.length r.m == builtins.length r.w) at
        // builtins.mapAttrs (
          _: o:
          builtins.isList (o.definitionModules or null)
          && builtins.length o.definitionModules == builtins.length o.definitionsWithLocations
        ) { inherit (gp) x y z; };
      expected = {
        root = true;
        sub = true;
        attr = true;
        nest = true;
        x = true;
        y = true;
        z = true;
      };
    };

    # the ordinals rise in served definition order, whichever way that order runs against the module list
    test-ordinals-rise-in-definition-order = {
      expr = builtins.mapAttrs (_: r: {
        rises = rising r.m;
        inherit (r) w;
      }) at;
      expected = {
        root = {
          rises = true;
          w = [
            [ "c" ]
            [ "b" ]
            [ "a" ]
          ];
        };
        sub = {
          rises = true;
          w = [
            [ "a" ]
            [ "b" ]
            [ "c" ]
          ];
        };
        attr = {
          rises = true;
          w = [
            [ "a" ]
            [ "b" ]
            [ "c" ]
          ];
        };
        nest = {
          rises = true;
          w = [
            [ "c" ]
            [ "b" ]
            [ "a" ]
          ];
        };
      };
    };

    # a default is `null`; a definition that loses its priority is not served, so it has no entry
    test-default-is-null-and-losers-are-absent = {
      expr = {
        y = gp.y.definitionModules or "absent";
        z = builtins.length (gp.z.definitionModules or [ ]);
        zValues = map (d: d.value) gp.z.definitionsWithLocations;
      };
      expected = {
        y = [ null ];
        z = 1;
        zValues = [ [ "won" ] ];
      };
    };

    # a declaration that does not ask is served nixpkgs' names exactly, with no `definitionModules`, and the
    # same values as the asking one
    test-a-declaration-that-does-not-ask-is-served-nixpkgs-names = {
      expr = {
        genOnly = builtins.filter (k: !(npl ? ${k})) (builtins.attrNames gpn);
        nixpkgsOnly = builtins.filter (k: !(gpn ? ${k})) (builtins.attrNames npl);
        dwl = gpn.definitionsWithLocations == gpl.definitionsWithLocations;
        value = gpn.value == gpl.value;
      };
      expected = {
        genOnly = [ ];
        nixpkgsOnly = [ ];
        dwl = true;
        value = true;
      };
    };

    # an asking declaration's `definitionsWithLocations` keeps nixpkgs' shape and values; its record's names
    # are nixpkgs' plus exactly `definitionModules`, the declared difference, and its own stated `modIndex`
    test-the-record-is-nixpkgs-plus-definitionModules = {
      expr = {
        dwlKeys = map builtins.attrNames gpl.definitionsWithLocations;
        dwlParity =
          map (d: d.value) gpl.definitionsWithLocations == map (d: d.value) npl.definitionsWithLocations;
        genOnly = builtins.filter (k: !(npl ? ${k})) (builtins.attrNames gpl);
        nixpkgsOnly = builtins.filter (k: !(gpl ? ${k})) (builtins.attrNames npl);
      };
      expected = {
        dwlKeys = [
          [
            "file"
            "value"
          ]
          [
            "file"
            "value"
          ]
        ];
        dwlParity = true;
        genOnly = [
          "definitionModules"
          "modIndex"
        ];
        nixpkgsOnly = [ ];
      };
    };
  };
}
