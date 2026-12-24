# shellcheck shell=bash
# THE BYTE INSTRUMENT (den-hoag-trbso), gen-merge's ONE reader: sourced by `tests-process.nix` (`relationCost`
# and the instrument's own cells) and by `bench/redeclaration-cost.sh`, which `benchTree` lays out beside it, so
# the two byte gates cannot drift apart in what they sum.
#
# A process's bytes are B = envs + list + sets + values + symbols, each the `bytes` of its own object in the
# evaluator's statistics file: the five-field attributed bytes the hub's perf-bench gates. B counts what the
# evaluation allocated, so it is exact, repeatable and linear at one element. gc.totalBytes is the allocator's
# figure, which moves in blocks (+0 B for up to 896 B of real allocation; 262144 B blocks on Determinate) and
# read a superset of work as 7712 B less on Determinate: it is reported as context, never compared. (One gate
# keeps it: `leaf-context-cost.sh`'s string-length row, whose subject, string data, no field of B counts.)
#
# B is per evaluator family: Lix counts no Value cells (values.bytes = 0), and Determinate charges 32 B per
# symbol where Nix and Lix charge its characters. So every byte pin is written per family.
#
# Each function returns 0, or returns 1 with the reason in `statsErr` (COULD NOT MEASURE, or a pin's rise or
# fall); the caller decides whether that dies or is noted. None reads a missing field as a zero.

# statsFamily <`nix-instantiate --version` line, or a family name>: prints nix, lix or determinate. Anything naming
# none of the three is refused (exit 1, the reason on stderr), never read as Nix: its pins would be another family's.
statsFamily() {
  case "$1" in
    *Lix*) echo lix ;;
    *Determinate*) echo determinate ;;
    *Nix*) echo nix ;;
    *)
      echo "could not measure: no evaluator family of Nix, Lix and Determinate in '$1'" >&2
      return 1
      ;;
  esac
}

# statsField <file> <field>: leaves `statsFieldBytes`, the single `bytes` of the single object named <field>.
statsField() {
  local flat objs n
  statsFieldBytes=""
  flat=$(tr -d ' \n' < "$1") || {
    statsErr="could not measure: the statistics file $1 was not read"
    return 1
  }
  objs=$(printf '%s\n' "$flat" | grep -o "\"$2\":{[^{}]*}" || true)
  n=$(printf '%s' "$objs" | grep -c '^' || true)
  if [ "$n" != 1 ]; then
    statsErr="could not measure: $n objects \"$2\" in the statistics, not one"
    return 1
  fi
  statsFieldBytes=$(printf '%s\n' "$objs" | grep -o '"bytes":[0-9][0-9]*' || true)
  n=$(printf '%s' "$statsFieldBytes" | grep -c '^' || true)
  if [ "$n" != 1 ]; then
    statsErr="could not measure: $n \"bytes\" in the statistics' \"$2\", not one"
    return 1
  fi
  statsFieldBytes=${statsFieldBytes#*:}
}

# statsBytes <file> <family>: leaves `statsB` = B and `statsTotal`, the allocator's gc.totalBytes, read
# unguarded ("absent" when missing). Lix reports values.bytes = 0, and every Lix pin was calibrated so: a Lix
# file that counts values, or another family's that counts none, is COULD NOT MEASURE.
statsBytes() {
  local f vb=""
  statsB=0
  for f in envs list sets values symbols; do
    statsField "$1" "$f" || return 1
    statsB=$((statsB + statsFieldBytes))
    [ "$f" != values ] || vb=$statsFieldBytes
  done
  if [ "$2" = lix ]; then
    if [ "$vb" != 0 ]; then
      statsErr="could not measure: Lix began counting values ($vb B); every Lix byte bound was calibrated without them"
      return 1
    fi
  elif [ "$vb" = 0 ]; then
    statsErr="could not measure: $2 reports values.bytes = 0, so its Value accounting is absent"
    return 1
  fi
  statsTotal=$(sed -n 's/.*"totalBytes": *\([0-9][0-9]*\).*/\1/p' "$1")
  statsTotal=${statsTotal:-absent}
}

# statsPin <what> <reading> <Nix> <Lix> <Determinate> <family>: an exact, two-sided byte pin, one per family. A
# reading above its family's pin is a regression; one below it is a fall, and the pin moves down to it, so no
# pin keeps slack an improvement left behind.
statsPin() {
  local want
  case "$6" in
    lix) want=$4 ;;
    determinate) want=$5 ;;
    *) want=$3 ;;
  esac
  case "$2$want" in
    "" | *[!0-9]*)
      statsErr="could not measure: $1 compares '$2' with the pin '$want'; both must be integers"
      return 1
      ;;
  esac
  [ -n "$2" ] && [ -n "$want" ] || {
    statsErr="could not measure: $1 compares '$2' with the pin '$want'; both must be integers"
    return 1
  }
  if [ "$2" -gt "$want" ]; then
    statsErr="$1 rose to $2 B on $6, pinned at $want B: a regression"
    return 1
  fi
  if [ "$2" -lt "$want" ]; then
    statsErr="$1 fell to $2 B on $6, pinned at $want B: re-pin it to $2 B"
    return 1
  fi
}
