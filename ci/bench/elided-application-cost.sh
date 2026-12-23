#!/usr/bin/env bash
# AN ELIDED FUNCTION-MODULE APPLICATION'S COST PER ENTRY, as a THUNK-COUNT instrument with a bound.
#
#   nix develop ./ci --command ./ci/bench/elided-application-cost.sh   -> per-arm readings, then WITHIN BOUND | OVER BOUND | INVALID
#
# Two arms of one construction (`elided-application-cost.nix`) at two sizes each. What each must read:
#
#   agreement           the two arms resolve to the SAME config      — else the cheap arm did less work
#   attrs marginal      > 0                                          — the engine really collected them
#   fn - attrs          > 0                                          — the applications really ran
#   fn - attrs          <= BOUND                                     — the elided application's cost property
#
# BOUND is the reading at the landing, alike on Nix 2.36.0, Determinate 3.24.3 and Lix 2.96.0: 4 thunks
# per function entry. An application whose every formal the evaluation holds binds no slot for the set
# it would otherwise serve, in either stratum. Of the 4, one is `callM`'s argument thunk: its one
# application chooses `baseArgs` or the served set inside the argument (3 where the bare variable is passed).
# `nrThunks` only; no cpu row is read.
# Exit status is read UNPIPED.
set -u
cd "$(dirname "$0")/../.." || exit 99
# The counted evaluations are serial (gen-harness `lib.serialEval`, which the ci devshell exports): a thunk
# count is defined only for a serial run. Outside the devshell this refuses, rather than read unpinned.
[ -n "${GEN_SERIAL_EVAL:-}" ] || {
  echo "elided-application-cost: CONTROL FAILED: GEN_SERIAL_EVAL is unset; run under nix develop ./ci" >&2
  exit 2
}
# shellcheck disable=SC1090
source "$GEN_SERIAL_EVAL"
serialEvalOptions "$(command -v nix-instantiate)" || exit 2
echo "elided-application-cost: serial options: ${SERIAL_EVAL[*]:-(none)}"

STATS_DIR=$(mktemp -d)
trap 'rm -rf "$STATS_DIR"' EXIT
BOUND=4

value() {
  nix-instantiate --eval --strict --json \
    --argstr arm "$1" --argstr n "$2" ./ci/bench/elided-application-cost.nix
}

thunks() {
  local sp="$STATS_DIR/$1-$2.json"
  NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$sp" \
    nix-instantiate "${SERIAL_EVAL[@]}" --eval --strict --json \
    --argstr arm "$1" --argstr n "$2" ./ci/bench/elided-application-cost.nix >/dev/null
  local rc=$?
  [ "$rc" -ne 0 ] && { echo "-1"; return; }
  python3 -c "import json,sys; print(json.load(open(sys.argv[1]))['nrThunks'])" "$sp"
}

SMALL=100
BIG=400
STEP=$((BIG - SMALL))

fail=0
note() {
  echo "  $1"
  fail=$((fail + 1))
}

echo "== agreement (the two arms must resolve to the same config) =="
pv=$(value attrs "$SMALL")
sv=$(value fn "$SMALL")
if [ -z "$pv" ] || [ -z "$sv" ]; then
  note "INVALID: an arm produced no value at all"
elif [ "$pv" != "$sv" ]; then
  note "INVALID: the arms disagree, so a counter difference is not a cost reading"
else
  echo "  the attrs and fn arms resolve identically at n=$SMALL"
fi

echo
echo "== nrThunks (the named row; no cpu row is read) =="
ps=$(thunks attrs "$SMALL")
pb=$(thunks attrs "$BIG")
ss=$(thunks fn "$SMALL")
sb=$(thunks fn "$BIG")
printf '  %-8s n=%-4s %10s   n=%-4s %10s\n' attrs "$SMALL" "$ps" "$BIG" "$pb"
printf '  %-8s n=%-4s %10s   n=%-4s %10s\n' fn "$SMALL" "$ss" "$BIG" "$sb"
for v in "$ps" "$pb" "$ss" "$sb"; do
  [ "$v" = "-1" ] && { note "INVALID: an arm failed to evaluate under stats collection"; break; }
done

if [ "$fail" -eq 0 ]; then
  pm=$(((pb - ps) / STEP))
  sm=$(((sb - ss) / STEP))
  d=$((sm - pm))
  echo
  echo "== marginal thunks per module entry =="
  printf '  %-14s %d\n' attrs "$pm" fn "$sm" "application" "$d"
  [ "$pm" -gt 0 ] || note "INVALID: the attrs arm has no per-entry cost, so it collected nothing"
  [ "$d" -gt 0 ] || note "INVALID: the fn arm costs nothing more, so the applications did not run"
fi

echo
if [ "$fail" -ne 0 ]; then
  echo "INVALID ($fail readings did not hold)"
  exit 1
elif [ "$d" -gt "$BOUND" ]; then
  echo "OVER BOUND: an elided application costs $d thunks per function entry, bound $BOUND"
  exit 6
else
  echo "WITHIN BOUND: an elided application costs $d thunks per function entry (bound $BOUND)"
fi
