# A gen-merge instance over a spying `scope`, the published entry's injectable formal (ADR-0037: a
# witness an oracle needs is built in `ci/` over the published API). Every `scope.eval` the engine
# makes goes through `eval` below, so a cell can read the gen-scope evaluation behind an
# `evalModuleTree` and can wrap one of its rules, with no binding of `lib/` read but the published ones.
#
# Readout: an evaluation whose module list starts with the sentinel module publishes, as its
# `config`, the gen-scope evaluation itself. Only the record `lib/` returns is touched, after
# `scope.eval` has returned, and only its `config`, which no rule reads (each rule reads gen-scope's
# own `self`), so the evaluation read is the one an unprobed door builds.
#
# Injection: `wrap` maps the rule record the engine hands `scope.eval` to the one evaluated, so a
# planted fault meets a guard at its real call site.
{ genScope, genMergeWithScope }:
let
  sentinel = "<probe>";
  marked =
    v: builtins.isAttrs v && v ? _flat && v._flat != [ ] && (builtins.head v._flat)._file == sentinel;
  probeWith =
    wrap:
    genMergeWithScope (
      genScope
      // {
        eval =
          o: attributes: s:
          let
            ev = genScope.eval o (wrap attributes) s;
          in
          ev
          // {
            get =
              id: a:
              let
                v = ev.get id a;
              in
              if a == "result" && marked v then v // { config = ev; } else v;
          };
      }
    );
  evaluationWith =
    wrap: args: modules:
    ((probeWith wrap).evalModuleTree args ([ { _file = sentinel; } ] ++ modules)).config;
in
{
  inherit sentinel probeWith;
  # The gen-scope evaluation behind `evalModuleTree args modules`.
  evaluationOf = evaluationWith (a: a);
  # The same, with the engine's rule record mapped by `wrap` first.
  inherit evaluationWith;
}
