{ evalRequest, genMerge }:
let
  gm = genMerge;
  t = gm.types;
  cfg = args: (evalRequest args).config;
  # `deepSeq` is the forcing idiom the ./tests suites use: the refusals below fire while the
  # config tree is realized, so a shallow force would not reach them.
  realize = args: builtins.deepSeq (cfg args) null;
  # `lint` and `mkCoreValue` carry no unrelated eagerly-computed sibling field the way the module
  # tree's `.type.description` does (door-checks.nix), so a plain `deepSeq` of their result reads
  # the door-check refusal directly.
  force = v: builtins.deepSeq v null;
  # ── the refusal pair and its control share one skeleton ────────────────────────────────────
  # `rack.slot` is declared; `rack.stray` is not. The three fixtures differ in exactly one module,
  # so what separates refusal from absorption is that module and nothing else.
  skeleton = {
    options.rack.slot = gm.mkOption {
      type = t.str;
      default = "s";
    };
  };
  # ── the declaration-merge refusal and its control share one skeleton ────────────────────────
  # One option, declared in two named files, each declaration carrying a type and nothing else.
  # The three fixtures below differ in exactly which types those are, so what separates refusal
  # from merge is the type algebra's answer about the pair and nothing else.
  declaredTwice =
    aType: bType:
    (gm.evalModuleTree { } [
      {
        _file = "a.nix";
        options.x = gm.mkOption { type = aType; };
      }
      {
        _file = "b.nix";
        options.x = gm.mkOption { type = bType; };
      }
    ]).options.x.type.name;
  # ── the module reader: module syntax refused by name, through every reader path ─────────────
  # `readerDecl` declares `a` and `foo`; `readerBad` is a structured module carrying a surplus key.
  # Each refusal cell first forces its LIVE CONTROL through the same path — C0 `{ config.a = 2; }`
  # must read 2 — and throws a different message when it does not, so a reader that refused
  # everything fails the match.
  readerDecl = {
    options.a = gm.mkOption {
      type = t.int;
      default = 0;
    };
    options.foo = gm.mkOption {
      type = t.int;
      default = 0;
    };
  };
  readerC0 = {
    config.a = 2;
  };
  withControl =
    ctl: want: v:
    if ctl == want then v else throw "reader control failed: ${builtins.toJSON ctl}";
  viaLint =
    m:
    gm.lint [
      readerDecl
      ({ _file = "/real/L.nix"; } // m)
    ];
  surplusKeyMsg =
    file: key:
    "^gen-merge: module `${file}' has an unsupported attribute `${key}'\\. A module carrying a top-level `config' or `options' reads only the module keys; move ${key} into its explicit `config', or drop `config'/`options' and write every configuration key at the top level\\.$";
  # A module function whose result is itself: the reference's `does not look like a module` shape.
  readerSelfFn = { lib, ... }: readerSelfFn;
  fnResultMsg =
    file: type:
    "^gen-merge: module `${file}' is a function whose result is ${type}, not an attribute set\\. A module function is applied once, to the module arguments, and must return the module itself; .* is not a module\\.$";
  # A module reading the `pkgs` argument into `x`, and a module defining it from `file`.
  moduleArgsReader = [
    (
      { pkgs, ... }:
      {
        options.x = gm.mkOption { type = t.str; };
        config.x = pkgs;
      }
    )
  ];
  moduleArgsDupMsg =
    files:
    "^gen-merge: module argument `pkgs' \\(`_module\\.args\\.pkgs'\\) is defined multiple times, and a module argument must be unique; defined in ${files}$";
in
{
  inherit
    cfg
    declaredTwice
    fnResultMsg
    force
    gm
    moduleArgsDupMsg
    moduleArgsReader
    readerC0
    readerDecl
    readerSelfFn
    realize
    skeleton
    surplusKeyMsg
    t
    viaLint
    withControl
    ;
}
