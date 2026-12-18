# LANE6 SCRATCH (not for landing): the guard-gated-knot A/B seam. Same construction as
# `modules-sh-lib.nix`, with `evalModules` routed by the declaration guard's own verdict
# (`guardedEval.kind`):
#   mode "ge"  : every evaluation is gen's, through `guardedEval.result` (control: must equal current)
#   mode "gk"  : "staged" -> gen (guard shared); "open"/"closed" -> nixpkgs' own evalModules, after the
#                guard has run (the two-world floor: one guard world plus one stock knot)
#   mode "gks" : the guard runs and its verdict is ignored; every evaluation is nixpkgs' (UNLAWFUL bound:
#                the guard's own cost over stock; cycle refusals become stock's recursion)
#   mode "gkv" : as "gk", but a staged set's guard decision (the staged passes) is forced and then nixpkgs'
#                knot serves it (UNLAWFUL value side: sizes current's decision folds without gen's body)
# A stock result's `extendModules` is re-pointed at this seam, so every nested instance a nixpkgs
# `submoduleWith` makes (`base.extendModules`) is guarded and routed too.
{
  orig,
  libSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genTypesSrc,
  genAlgebraSrc,
  genMemoSrc,
  genScopeSrc,
  mode ? "gk",
}:
let
  prelude = import "${genPreludeSrc}/lib";
  identity = import "${genIdentitySrc}/lib";
  algebra = import "${genAlgebraSrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
in
orig.extend (
  self: super:
  let
    gen = import libSrc {
      inherit prelude;
      lib = self;
      types = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
      memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
      scope = import "${genScopeSrc}/lib" {
        inherit
          algebra
          graph
          identity
          prelude
          ;
      };
    };
    stock =
      r:
      let
        mods = r.modules or [ ];
        # `super.evalModules` is `self.modules.evalModules` (nixpkgs lib/default.nix inherits it from `self`), i.e. this seam
        res = super.modules.evalModules r;
      in
      res
      // {
        extendModules =
          e@{
            modules ? [ ],
            specialArgs ? { },
            prefix ? [ ],
          }:
          evalModules (
            r
            // {
              modules = mods ++ modules;
              specialArgs = (r.specialArgs or { }) // specialArgs;
              prefix = e.prefix or r.prefix or [ ];
            }
          );
      };
    evalModules =
      r:
      let
        ge = gen.guardedEval (removeAttrs r [ "modules" ]) (r.modules or [ ]);
      in
      if mode == "ge" then
        ge.result
      else if mode == "gks" then
        builtins.seq ge.kind (stock r)
      # sizing (UNLAWFUL value side): the staged passes run as current runs them, then stock's knot serves
      else if mode == "gkv" then
        (if ge.kind == "staged" then builtins.seq ge.decision (stock r) else stock r)
      else if ge.kind == "staged" then
        ge.result
      else
        stock r;
  in
  {
    inherit evalModules;
    modules = super.modules // {
      inherit evalModules;
    };
  }
)
