#!/usr/bin/env bash
# A REDECLARATION'S COST PER DECLARING MODULE, as a THUNK-COUNT instrument with a bound.
#
#   nix develop ./ci --command ./ci/bench/redeclaration-cost.sh   -> per-arm readings, then WITHIN BOUND | OVER BOUND | INVALID
#
# Two arms of `redeclaration-cost.nix` at two sizes each. What each must read:
#
#   agreement           both arms evaluate                      — else a counter is not a reading
#   leafN marginal      > 0                                     — the engine really collected them
#   sameN - leafN       <= BOUND                                — the redeclaration fold's cost
#
# BOUND is the reading at the landing (Nix 2.34.8): 2 thunks per declaring module. The declaration
# guard forces the key set per declaring module and never the merged record (ADR-0033), so one
# option declared in n modules costs what n options declared once cost, plus the fold's own step.
# The guard re-running the redeclaration fold reads 45 here. `nrThunks` only; no cpu row is read.
# The guard deleted outright ALSO reads within bound, so this row never stands alone: the
# `one-evaluator` stratification cell in `./ci#tests` is its pair.
#
# A second row reads BYTES, which a thunk count cannot see: the published `overridden` list
# (`sameOv`) and the `provenance` of undeclared keys (`provSame`, `provDist`), forced. Bytes are B,
# the five-field attributed bytes of `../stats-bytes.bash`, the reader the process plane's runner
# sources too (den-hoag-trbso); gc.totalBytes is printed as context. Each arm's two readings are
# pinned exactly and two-sided per evaluator family (above the pin a regression, below it a fall
# that forces a re-pin), and `log2(B(BIG) / B(SMALL)) <= XBOUND = 1.1` is checked exactly, as
# `B(BIG)^10 <= 2^11 * B(SMALL)^10` in Python integers; the two-decimal exponent is printed, never
# compared. A `++` per step in `overridden` reads far above it. Exit status is read UNPIPED.
set -u
cd "$(dirname "$0")/../.." || exit 99
# The counted evaluations are serial (gen-harness `lib.serialEval`, which the ci devshell exports): a thunk
# count is defined only for a serial run. Outside the devshell this refuses, rather than read unpinned.
[ -n "${GEN_SERIAL_EVAL:-}" ] || {
  echo "redeclaration-cost: CONTROL FAILED: GEN_SERIAL_EVAL is unset; run under nix develop ./ci" >&2
  exit 2
}
# shellcheck disable=SC1090
source "$GEN_SERIAL_EVAL"
serialEvalOptions "$(command -v nix-instantiate)" || exit 2
echo "redeclaration-cost: serial options: ${SERIAL_EVAL[*]:-(none)}"
# shellcheck source=../stats-bytes.bash
source ./ci/stats-bytes.bash
FAM=$(statsFamily "$(nix-instantiate --version | sed -n 1p)") || exit 2
echo "redeclaration-cost: evaluator family $FAM"
# The pin judge is armed here, before any reading, so this sweep catches a one-sided judge on its own: a reading
# one under a pin must refuse as a fall, one over it as a rise, and the pin itself must pass.
armPin() {
  if [ "$1" = pass ]; then
    statsPin "arming" "$2" 6 6 6 "$FAM" || {
      echo "redeclaration-cost: CONTROL FAILED: the pin judge refused a reading equal to its pin: $statsErr" >&2
      exit 2
    }
  elif statsPin "arming" "$2" 6 6 6 "$FAM"; then
    echo "redeclaration-cost: CONTROL FAILED: the pin judge passed $2 against the pin 6 (want a $1)" >&2
    exit 2
  else
    case "$statsErr" in
      *"$1 to $2 B"*) ;;
      *)
        echo "redeclaration-cost: CONTROL FAILED: the pin judge's refusal of $2 against 6 is not a $1: $statsErr" >&2
        exit 2
        ;;
    esac
  fi
}
armPin pass 6
armPin rose 7
armPin fell 5
echo "redeclaration-cost: pin judge armed (6 passes, 7 rises, 5 falls)"

STATS_DIR=$(mktemp -d)
trap 'rm -rf "$STATS_DIR"' EXIT
BOUND=2
XBOUND=1.1

# stat <arm> <n> <field>: the field of NIX_SHOW_STATS (`bytes`: B, through the shared reader; `total`:
# gc.totalBytes, context only), -1 when the arm failed to evaluate, -2 when its statistics could not be read
stat() {
  local sp="$STATS_DIR/$1-$2.json"
  if [ ! -s "$sp" ]; then
    NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$sp" \
      nix-instantiate "${SERIAL_EVAL[@]}" --eval --strict --json \
      --argstr arm "$1" --argstr n "$2" ./ci/bench/redeclaration-cost.nix >/dev/null
    local rc=$?
    [ "$rc" -ne 0 ] && {
      rm -f "$sp"
      echo "-1"
      return
    }
  fi
  case "$3" in
    bytes)
      python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); print("B25BENCH",sys.argv[2],sys.argv[3],d["nrThunks"],d["nrFunctionCalls"],d["nrPrimOpCalls"],sum(d[k]["bytes"] for k in ("values","envs","list","sets")),d["symbols"]["bytes"],d["gc"]["totalBytes"])' "$sp" "$1" "$2" >&2
      if statsBytes "$sp" "$FAM"; then echo "$statsB"; else
        echo "redeclaration-cost: $1 n=$2: $statsErr" >&2
        echo "-2"
      fi
      ;;
    total)
      statsBytes "$sp" "$FAM" >/dev/null 2>&1 || true
      echo "${statsTotal:-absent}"
      ;;
    *) python3 -c "import json,sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])" "$sp" "$3" ;;
  esac
}

SMALL=1600
BIG=3200
STEP=$((BIG - SMALL))

fail=0
note() {
  echo "  $1"
  fail=$((fail + 1))
}

echo "== nrThunks (the named row; no cpu row is read) =="
ls_=$(stat leafN "$SMALL" nrThunks)
lb=$(stat leafN "$BIG" nrThunks)
ss=$(stat sameN "$SMALL" nrThunks)
sb=$(stat sameN "$BIG" nrThunks)
printf '  %-8s n=%-4s %10s   n=%-4s %10s\n' leafN "$SMALL" "$ls_" "$BIG" "$lb"
printf '  %-8s n=%-4s %10s   n=%-4s %10s\n' sameN "$SMALL" "$ss" "$BIG" "$sb"
for v in "$ls_" "$lb" "$ss" "$sb"; do
  [ "$v" = "-1" ] && {
    note "INVALID: an arm failed to evaluate under stats collection"
    break
  }
done

if [ "$fail" -eq 0 ]; then
  lm=$(((lb - ls_) / STEP))
  sm=$(((sb - ss) / STEP))
  d=$((sm - lm))
  echo
  echo "== marginal thunks per declaring module =="
  printf '  %-22s %d\n' leafN "$lm" sameN "$sm" "redeclaration's cost" "$d"
  [ "$lm" -gt 0 ] || note "INVALID: the leafN arm has no per-module cost, so it collected nothing"
fi

# The byte pins, B at n = SMALL and n = BIG per arm, per family: Nix, Lix, Determinate.
pinsOf() {
  case "$1" in
    sameOv) echo "6582718 4188855 6678192 12989118 8272055 13084592" ;;
    provSame) echo "3493997 1993286 3588096 6821997 3887686 6916096" ;;
    provDist) echo "5125463 2882832 5263872 10087063 5668432 10268672" ;;
  esac
}

echo
echo "== B growth exponent, log2(B(n=$BIG) / B(n=$SMALL)), bound $XBOUND; B pinned per family ($FAM) =="
over="" pinRise="" pinFall=""
for arm in sameOv provSame provDist; do
  bs=$(stat "$arm" "$SMALL" bytes)
  bb=$(stat "$arm" "$BIG" bytes)
  if [ "$bs" = "-1" ] || [ "$bb" = "-1" ]; then
    note "INVALID: $arm failed to evaluate under stats collection"
    continue
  fi
  if [ "$bs" = "-2" ] || [ "$bb" = "-2" ]; then
    note "INVALID: $arm's statistics could not be measured (above)"
    continue
  fi
  x=$(python3 -c "import math,sys; print('%.2f' % math.log2(int(sys.argv[2]) / int(sys.argv[1])))" "$bs" "$bb")
  printf '  %-8s n=%-4s %12s   n=%-4s %12s   exponent %s   (totalBytes %s / %s)\n' "$arm" "$SMALL" "$bs" "$BIG" "$bb" "$x" \
    "$(stat "$arm" "$SMALL" total)" "$(stat "$arm" "$BIG" total)"
  python3 -c "import sys; s, b = int(sys.argv[1]), int(sys.argv[2]); sys.exit(0 if b ** 10 <= 2 ** 11 * s ** 10 else 1)" "$bs" "$bb" ||
    over="$over $arm=$x"
  read -r sn sl sd bn bl bd <<< "$(pinsOf "$arm")"
  for side in small big; do
    if [ "$side" = small ]; then r=$bs pn=$sn pl=$sl pd=$sd sz=$SMALL; else r=$bb pn=$bn pl=$bl pd=$bd sz=$BIG; fi
    if ! statsPin "$arm B at n=$sz" "$r" "$pn" "$pl" "$pd" "$FAM"; then
      case "$statsErr" in
        "could not measure: "*) note "INVALID: $statsErr" ;;
        *" rose to "*)
          echo "  $statsErr"
          pinRise="$pinRise $arm@$sz"
          ;;
        *" fell to "*)
          echo "  $statsErr"
          pinFall="$pinFall $arm@$sz"
          ;;
        *) note "INVALID: the pin judge's refusal is neither a rise nor a fall: $statsErr" ;;
      esac
    fi
  done
done

echo
if [ "$fail" -ne 0 ]; then
  echo "INVALID ($fail readings did not hold)"
  exit 1
elif [ "$d" -gt "$BOUND" ] || [ -n "$over" ] || [ -n "$pinRise" ]; then
  [ "$d" -gt "$BOUND" ] && echo "OVER BOUND: a redeclaration costs $d thunks per declaring module, bound $BOUND"
  [ -n "$over" ] && echo "OVER BOUND: bytes grow super-linearly:$over (bound $XBOUND)"
  [ -n "$pinRise" ] && echo "OVER PIN: B rose above its pin at:$pinRise"
  [ -n "$pinFall" ] && echo "UNDER PIN: B fell below its pin at:$pinFall; re-pin"
  exit 6
elif [ -n "$pinFall" ]; then
  echo "UNDER PIN: B fell below its pin at:$pinFall; re-pin"
  exit 7
else
  echo "WITHIN BOUND: a redeclaration costs $d thunks per declaring module (bound $BOUND), every B exponent is <= $XBOUND, and every B reading equals its $FAM pin"
fi
