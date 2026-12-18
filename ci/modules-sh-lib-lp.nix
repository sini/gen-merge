# LANE6 SCRATCH (not for landing): the lazy-probe (LP) seam. The engine is lane5's `gs` (guard off on
# open sets: one world; module syntax kept). The declaration guard runs once (`guardedEval`, s0). Where
# its spine resolves, the evaluation is the single world and nothing else runs. Where it does not, the
# refusal machinery engages ON DEMAND, for the pending nodes only:
#   round k, undecided set U:
#     A = the module set with every node in U masked to a catchable sentinel throw (a full knot whose
#         values are this masked world's own, so no real value reaches a pending declaration);
#     B = the module set with each node in U replaced by the declaring module's node applied to A's
#         `config`, `options` and served arguments (its probed copy: it cannot read B);
#     decided = the nodes of U whose WHNF in B evaluates.
#   No progress with U non-empty: those nodes are refused. The final evaluation is the single world with
#   each refused node replaced by its own probed error (forced outside `tryEval`, so the first throw on
#   its own path is raised, as X1), then the refusal text. All decided: the plain single world.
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
    inherit (builtins)
      isAttrs
      isFunction
      isPath
      isString
      tryEval
      attrNames
      concatMap
      foldl'
      filter
      length
      elem
      functionArgs
      ;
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
    showPath = p: builtins.concatStringsSep "." p;
    sentinel = p: throw "lane6-lp: a declaration read the pending declaration `${showPath p}'";
    isLeaf = v: !(isAttrs v) || (v._type or null) == "option";
    # the s0 spine's unresolved nodes, as `stagedDeclarations`' `pendingIn`
    pendingIn =
      p: t:
      concatMap (
        n:
        let
          w = tryEval (isLeaf t.${n});
        in
        if !w.success then
          [ (p ++ [ n ]) ]
        else if w.value then
          [ ]
        else
          pendingIn (p ++ [ n ]) t.${n}
      ) (attrNames t);
    # replace the node at `path` in `t` by `v`, where `t` holds it; forces only the groups above it
    setAt =
      t: path: v:
      let
        k = builtins.head path;
        rest = builtins.tail path;
      in
      if isAttrs t && t ? ${k} then
        t // { ${k} = if rest == [ ] then v else setAt t.${k} rest v; }
      else
        t;
    # every module, through imports, with its result passed to `f m args result`
    wrapMod =
      f: m:
      if isPath m || isString m then
        {
          _file = toString m;
          key = toString m;
          imports = [ (wrapMod f (import m)) ];
        }
      else if isAttrs m && m ? __functor then
        wrapMod f (
          self.setFunctionArgs (args: m.__functor m args) (m.__functionArgs or (functionArgs (m.__functor m)))
        )
      else if isFunction m then
        self.setFunctionArgs (args: wrapRes f m args (m args)) (functionArgs m)
      else if isAttrs m then
        wrapRes f m null m
      else
        m;
    wrapRes =
      f: m: args: r:
      let
        r' = if isAttrs r && r ? imports then r // { imports = map (wrapMod f) r.imports; } else r;
      in
      if args == null || !(isAttrs r') || !(r' ? options) then r' else f m args r';
    maskWith =
      U: g: mods:
      map (wrapMod (
        m: args: r:
        r // { options = foldl' (t: p: setAt t p (g m args p)) r.options U; }
      )) mods;
    lp =
      r:
      let
        o = removeAttrs r [ "modules" ];
        mods = r.modules or [ ];
        run = ms: gen.evalModuleTree o ms;
        ge = gen.guardedEval o mods;
        specialNames = attrNames (r.specialArgs or { });
        keep = [
          "lib"
          "_class"
          "_prefix"
          "specialArgs"
          "modulesPath"
        ];
        round =
          U:
          let
            A = run (maskWith U (_: _: sentinel) mods);
            ai = A._lane6Inner;
            argsA =
              args:
              builtins.mapAttrs (
                n: v:
                if n == "config" then
                  ai.config
                else if n == "options" then
                  ai.options
                else if elem n keep || elem n specialNames then
                  v
                else
                  ai.config._module.args.${n} or v
              ) args;
            B = run (
              maskWith U (
                m: args: p:
                self.attrByPath p (throw "lane6-lp: `${showPath p}' is not declared in its probe")
                  (m (argsA args)).options
              ) mods
            );
            node = p: self.getAttrFromPath p B._lane6Inner.options;
            dec = filter (p: (tryEval (isLeaf (node p))).success) U;
            left = filter (p: !(elem p dec)) U;
          in
          if left == [ ] then
            {
              left = [ ];
            }
          else if length left == length U then
            {
              inherit left node;
            }
          else
            round left;
      in
      if ge.kind != "staged" then
        run mods
      else
        let
          v = round (pendingIn [ ] ge.s0.options);
        in
        if v.left == [ ] then
          run mods
        else
          run (
            maskWith v.left (
              _: _: p:
              builtins.seq (isLeaf (v.node p)) (
                throw "lane6-lp: the declaration of `${showPath p}' resolved in no round"
              )
            ) mods
          );
  in
  {
    evalModules = lp;
    modules = super.modules // {
      evalModules = lp;
    };
  }
)
