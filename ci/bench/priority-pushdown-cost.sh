#!/usr/bin/env bash
# DISTRIBUTING A CONFIG-LEVEL PROPERTY ONTO EACH BRANCH, PRICED ON THREE AXES: a thunk- and byte-count instrument
# with bounds.
#
#   nix develop ./ci --command ./ci/bench/priority-pushdown-cost.sh   -> per-axis readings, then WITHIN BOUND | OVER BOUND | INVALID
#
# Arms of `priority-pushdown-cost.nix`, at sizes 1, 4, 16 and 64 on each axis, every step read between adjacent
# sizes (1 -> 4, 4 -> 16, 16 -> 64), for nrThunks and for bytes (values + envs + sets + list):
#
#   (i)   keys      keys in a property-free config. The step on this tree is AT OR UNDER the base's.
#   (ii)  branches  branches of an unwrapped config-level `mkMerge`. The step on this tree is AT OR UNDER the base's.
#   (iii) depth     wrapper layers over a merge of 4 branches (`mkIf true` n-1 deep around `mkForce`). The step of
#                   `wrapped` is AT OR UNDER the step of `distributed` (the same definitions written already
#                   distributed) PLUS the step of the allowance, `mapped − identity`: one map over each branch record
#                   per wrapper layer.
#
# And what each must read for the bound to mean anything (INVALID otherwise):
#
#   agreement   on (i) and (ii) the base and this tree serve the same config at every size; on (iii) `wrapped` and
#               `distributed` both serve [ "b0" "b1" "b2" "b3" ] at every depth
#   live        every base step on (i) and (ii), and every `distributed` step on (iii), is > 0 thunks
#   allowance   `mapped − identity` is > 0 at every depth, and its step is >= 0
#
# The base is this tree's `lib/` with `pushDownProperties` put back to joining the branches first and wrapping the
# join (the construction that served the merge marker), or the `lib/` PRIORITY_BASE_LIB names. A cut that does not
# match exactly once refuses. On (iii) the base is never read: it refuses the forced list, and a refusal is not a
# cost. The fixed difference between the two trees at each size on (i) and (ii) is printed beside the steps,
# reported, not bounded. Exit status is read UNPIPED.
set -u
cd "$(dirname "$0")/../.." || exit 99
# The counted evaluations are serial (gen-harness `lib.serialEval`, which the ci devshell exports): a thunk
# count is defined only for a serial run. Outside the devshell this refuses, rather than read unpinned.
[ -n "${GEN_SERIAL_EVAL:-}" ] || {
  echo "priority-pushdown-cost: CONTROL FAILED: GEN_SERIAL_EVAL is unset; run under nix develop ./ci" >&2
  exit 2
}
# shellcheck disable=SC1090
source "$GEN_SERIAL_EVAL"
serialEvalOptions "$(command -v nix-instantiate)" || exit 2
echo "priority-pushdown-cost: serial options: ${SERIAL_EVAL[*]:-(none)}"

STATS_DIR=$(mktemp -d)
trap 'rm -rf "$STATS_DIR"' EXIT
CAND_LIB="$PWD/lib"

if [ -n "${PRIORITY_BASE_LIB:-}" ]; then
  BASE_LIB=$PRIORITY_BASE_LIB
else
  BASE_LIB="$STATS_DIR/base/lib"
  mkdir -p "$STATS_DIR/base" && cp -r lib "$BASE_LIB" && chmod -R u+w "$BASE_LIB" || {
    echo "priority-pushdown-cost: CONTROL FAILED: could not copy lib/ for the base" >&2
    exit 2
  }
  python3 - "$BASE_LIB/priority.nix" <<'PY' || {
import re, sys

p = sys.argv[1]
s = open(p).read()
arm = re.compile(r"\n  pushDownProperties =\n    v:\n    if v \? _type then\n.*?\n        go \(mkOverride v\.priority\) v\.content\n      else\n        v\n    else\n      v;\n", re.S)
base = """
  pushDownProperties =
    v:
    if v ? _type then
      if v._type == "merge" then
        foldl' mergeConfigAttrs { } (map pushDownProperties v.contents)
      else if v._type == "if" || v._type == "override" then
        let
          c = pushDownProperties v.content;
        in
        if !(isAttrs c) then
          c
        else if v._type == "if" then
          mapAttrs (_: val: mkIf v.condition val) c
        else
          mapAttrs (_: val: mkOverride v.priority val) c
      else
        v
    else
      v;
"""
s, n = arm.subn(lambda m: base, s)
if n != 1:
    sys.exit("pushDownProperties matched %d times, want 1" % n)
open(p, "w").write(s)
PY
    echo "priority-pushdown-cost: CONTROL FAILED: the base cut did not match pushDownProperties exactly once" >&2
    exit 2
  }
fi

fail=0
note() {
  echo "  $1"
  fail=$((fail + 1))
}

# run <lib> <arm> <n>: evaluates once with statistics on; leaves the value in $val and "thunks bytes" in $row,
# or notes INVALID and leaves $row empty
run() {
  local sp="$STATS_DIR/$2-$3-$RANDOM.json" rc
  val=$(NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$sp" \
    nix-instantiate "${SERIAL_EVAL[@]}" --eval --strict --json \
    --argstr libDir "$1" --argstr arm "$2" --argstr n "$3" ./ci/bench/priority-pushdown-cost.nix)
  rc=$?
  row=""
  if [ "$rc" -ne 0 ]; then
    note "INVALID: $2 n=$3 over $1 exited $rc"
    return
  fi
  row=$(python3 -c "import json,sys; s=json.load(open(sys.argv[1])); print(s['nrThunks'], s['values']['bytes']+s['envs']['bytes']+s['sets']['bytes']+s['list']['bytes'])" "$sp") ||
    note "INVALID: $2 n=$3 wrote no readable statistics to $sp"
}

field() { echo "$1" | cut -d' ' -f"$2"; }

SIZES="1 4 16 64"
over=""
declare -A R V

# collect <tag> <lib> <arm>: R[tag-n] and V[tag-n] at every size
collect() {
  local n
  for n in $SIZES; do
    run "$2" "$3" "$n"
    R[$1-$n]=$row
    V[$1-$n]=$val
  done
}

# baseAxis <arm>: (i) or (ii), this tree's step against the base's
baseAxis() {
  local a=$1 prev="" n
  collect "$a-base" "$BASE_LIB" "$a"
  collect "$a-cand" "$CAND_LIB" "$a"
  [ "$fail" -eq 0 ] || return
  for n in $SIZES; do
    [ "${V[$a-base-$n]}" = "${V[$a-cand-$n]}" ] || note "INVALID: $a n=$n: the base and this tree serve different configs"
    printf '  %-9s n=%-3s base %8d t %10d B   tree %8d t %10d B   fixed %+d t %+d B\n' "$a" "$n" \
      "$(field "${R[$a-base-$n]}" 1)" "$(field "${R[$a-base-$n]}" 2)" "$(field "${R[$a-cand-$n]}" 1)" "$(field "${R[$a-cand-$n]}" 2)" \
      "$(($(field "${R[$a-cand-$n]}" 1) - $(field "${R[$a-base-$n]}" 1)))" "$(($(field "${R[$a-cand-$n]}" 2) - $(field "${R[$a-base-$n]}" 2)))"
    if [ -n "$prev" ]; then
      local bt=$(($(field "${R[$a-base-$n]}" 1) - $(field "${R[$a-base-$prev]}" 1)))
      local bb=$(($(field "${R[$a-base-$n]}" 2) - $(field "${R[$a-base-$prev]}" 2)))
      local ct=$(($(field "${R[$a-cand-$n]}" 1) - $(field "${R[$a-cand-$prev]}" 1)))
      local cb=$(($(field "${R[$a-cand-$n]}" 2) - $(field "${R[$a-cand-$prev]}" 2)))
      printf '  %-9s %s -> %-3s step: base %8d t %10d B   tree %8d t %10d B\n' "$a" "$prev" "$n" "$bt" "$bb" "$ct" "$cb"
      [ "$bt" -gt 0 ] || note "INVALID: $a $prev -> $n: the base step reads no thunk, so it collected nothing"
      [ "$ct" -le "$bt" ] || over="$over $a:$prev->$n:thunks(+$((ct - bt)))"
      [ "$cb" -le "$bb" ] || over="$over $a:$prev->$n:bytes(+$((cb - bb)))"
    fi
    prev=$n
  done
}

echo "== (i) keys in a property-free config: the step at or under the base's =="
baseAxis keys
echo
echo "== (ii) branches of an unwrapped config-level mkMerge: the step at or under the base's =="
baseAxis branches
echo
echo "== (iii) wrapper depth over 4 branches: wrapped's step at or under distributed's plus the allowance's =="
collect wrapped "$CAND_LIB" wrapped
collect distributed "$CAND_LIB" distributed
collect mapped "$CAND_LIB" mapped
collect identity "$CAND_LIB" identity
want='["b0","b1","b2","b3"]'
if [ "$fail" -eq 0 ]; then
  prev=""
  for n in $SIZES; do
    [ "${V[wrapped-$n]}" = "$want" ] || note "INVALID: wrapped n=$n served '${V[wrapped-$n]}', want $want"
    [ "${V[distributed-$n]}" = "$want" ] || note "INVALID: distributed n=$n served '${V[distributed-$n]}', want $want"
    at=$(($(field "${R[mapped-$n]}" 1) - $(field "${R[identity-$n]}" 1)))
    ab=$(($(field "${R[mapped-$n]}" 2) - $(field "${R[identity-$n]}" 2)))
    printf '  depth n=%-3s wrapped %8d t %10d B   distributed %8d t %10d B   allowance %6d t %8d B\n' "$n" \
      "$(field "${R[wrapped-$n]}" 1)" "$(field "${R[wrapped-$n]}" 2)" "$(field "${R[distributed-$n]}" 1)" "$(field "${R[distributed-$n]}" 2)" "$at" "$ab"
    [ "$at" -gt 0 ] || note "INVALID: depth n=$n: the allowance reads $at thunks, so the map priced nothing"
    if [ -n "$prev" ]; then
      wt=$(($(field "${R[wrapped-$n]}" 1) - $(field "${R[wrapped-$prev]}" 1)))
      wb=$(($(field "${R[wrapped-$n]}" 2) - $(field "${R[wrapped-$prev]}" 2)))
      dt=$(($(field "${R[distributed-$n]}" 1) - $(field "${R[distributed-$prev]}" 1)))
      db=$(($(field "${R[distributed-$n]}" 2) - $(field "${R[distributed-$prev]}" 2)))
      lt=$((at - pat))
      lb=$((ab - pab))
      printf '  depth %s -> %-3s step: wrapped %8d t %10d B   distributed %8d t %10d B   allowance %6d t %8d B\n' "$prev" "$n" "$wt" "$wb" "$dt" "$db" "$lt" "$lb"
      [ "$dt" -gt 0 ] || note "INVALID: depth $prev -> $n: distributed's step reads no thunk"
      [ "$lt" -ge 0 ] && [ "$lb" -ge 0 ] || note "INVALID: depth $prev -> $n: the allowance's step is negative ($lt t, $lb B)"
      [ "$wt" -le $((dt + lt)) ] || over="$over depth:$prev->$n:thunks(+$((wt - dt - lt)))"
      [ "$wb" -le $((db + lb)) ] || over="$over depth:$prev->$n:bytes(+$((wb - db - lb)))"
    fi
    prev=$n pat=$at pab=$ab
  done
fi

echo
if [ "$fail" -ne 0 ]; then
  echo "INVALID ($fail readings did not hold)"
  exit 1
elif [ -n "$over" ]; then
  echo "OVER BOUND:$over"
  exit 6
else
  echo "WITHIN BOUND: on keys and branches no step over the base's; on depth no step over distributed's plus one map per layer"
fi
