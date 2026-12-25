# THE RECURSIVE UNION'S FOLD COST — Home Manager's `programs.helix.languages` shape (nixpkgs' `pkgs.formats.toml`
# value type under `addCheck … isAttrs`), folded by this engine through nixpkgs' `lib.evalModules` on the seam instance
# (`modules-sh-lib.nix`, the stock surface) and by nixpkgs' own `lib.evalModules`, its stock twin, over one value of `n`
# languages and 10 servers. Read by `tests-process.nix`'s `union-fold` block, which counts each arm in its own process.
#
# A file of its own, never an arm of `tests-process-cells.nix`: every arm there is one attribute of one record that
# every counted cell's process builds, so an arm added there moves every counted cell's thunks.
#
# Arms:
#   - `uf-<gen|stk>-w<w>-n<n>`: the value at `n`, with `w` duplicate `bool` members LEADING the union (the members a
#     container node's choice passes below), forced whole; the value is "ok-<n>".
#   - `uf-leaf-gen`: one leaf of the `n = 60` value read alone, without forcing the rest; the value is 3.
#   - `uf-cyc-toml` and `uf-cyc-nullor`: two self-referential types folded and read whole, against the black-hole class
#     a held answer computed from its element's would open (`den-hoag-5a9t4`); the value is "ok".
{ seamSrc }:
{
  arm,
  libSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genTypesSrc,
  genAlgebraSrc,
  genMemoSrc,
  genScopeSrc,
  nixpkgsSrc,
  ...
}:
let
  N = import "${nixpkgsSrc}/lib";
  L = import seamSrc {
    orig = N;
    inherit
      libSrc
      genPreludeSrc
      genIdentitySrc
      genGraphSrc
      genTypesSrc
      genAlgebraSrc
      genMemoSrc
      genScopeSrc
      ;
  };
  engines = {
    gen = L;
    stk = N;
  };
  np = N.types;
  # the toml value type, `w` duplicate `bool` members leading its `oneOf`, under `addCheck … isAttrs`
  toml =
    w:
    let
      v =
        np.oneOf (
          builtins.genList (_: np.bool) w
          ++ [
            np.bool
            np.int
            np.float
            np.str
            np.path
            (np.attrsOf v)
            (np.listOf v)
          ]
        )
        // {
          description = "TOML value";
        };
    in
    np.addCheck v builtins.isAttrs;
  server = n: {
    command = "ls-${n}";
    args = [ "--stdio" ];
    config = {
      a.b.c.d = {
        enable = true;
        level = 3;
        list = [
          "x"
          { y.z = "deep"; }
        ];
      };
      flag = false;
    };
  };
  language = i: {
    name = "lang${toString i}";
    auto-format = true;
    scope = "source.l${toString i}";
    file-types = [
      "l${toString i}"
      { glob = "*.l${toString i}x"; }
    ];
    indent = {
      tab-width = 2;
      unit = "  ";
    };
    formatter = {
      command = "fmt";
      args = [
        "--stdin"
        "-"
      ];
    };
    language-servers = [
      "srv${toString (i - i / 10 * 10)}"
      {
        name = "extra";
        except-features = [ "format" ];
      }
    ];
  };
  value = n: {
    language = builtins.genList language n;
    language-server = builtins.listToAttrs (
      builtins.genList (i: {
        name = "srv${toString i}";
        value = server (toString i);
      }) 10
    );
  };
  config =
    eng: type: v:
    (engines.${eng}.evalModules {
      modules = [
        {
          options.x = engines.${eng}.mkOption { inherit type; };
          config.x = v;
        }
      ];
    }).config.x;
  whole =
    eng: w: n:
    let
      x = config eng (toml w) (value n);
    in
    builtins.deepSeq x "ok-${toString (builtins.length x.language)}";
  # every arm of the two sweeps, by name
  sweeps = builtins.listToAttrs (
    builtins.concatMap
      (
        eng:
        map
          (p: {
            name = "uf-${eng}-w${toString p.w}-n${toString p.n}";
            value = whole eng p.w p.n;
          })
          (
            map
              (n: {
                w = 0;
                inherit n;
              })
              [
                15
                30
                60
                120
              ]
            ++
              map
                (w: {
                  inherit w;
                  n = 60;
                })
                [
                  1
                  2
                  4
                  8
                ]
          )
      )
      [
        "gen"
        "stk"
      ]
  );
  cyc = type: v: builtins.deepSeq (config "gen" type v) "ok";
  cells = sweeps // {
    uf-leaf-gen = (config "gen" (toml 0) (value 60)).language-server.srv3.config.a.b.c.d.level;
    uf-cyc-toml = cyc (toml 0) {
      a = [
        1
        { b = [ { c = "x"; } ]; }
      ];
    };
    uf-cyc-nullor =
      let
        v = np.nullOr (np.either np.int (np.listOf v));
      in
      cyc v [
        1
        [
          2
          null
          [ 3 ]
        ]
        null
      ];
  };
in
cells.${arm} or (throw "tests-process-fold-cells: no arm `${arm}'")
