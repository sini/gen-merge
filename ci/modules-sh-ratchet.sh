#!/usr/bin/env bash
# THE RATCHET GUARD: a replacement-bar register never lowers the bar
# silently. The property is about HISTORY, not a tree — a regression written into a register by
# `--write-baseline` reads green against itself — so this walks every revision of each register on HEAD's
# first-parent history and compares each with its predecessor (`modules-sh-ratchet.jq`). The registers,
# each with its id form and its decrease-trailer key (`registers` below):
#
#   ci/modules-sh-baseline.jsonl   stage 1, `Modules-Sh-Decrease:`, perf rises `Bar-Perf-Rise:`
#   ci/nixos-bar-baseline.jsonl    stage 2, `Nixos-Bar-Decrease:`, perf rises `Bar-Perf-Rise:`
#   ci/hm-bar-baseline.jsonl       stage 3, `Hm-Bar-Decrease:`, perf rises `Bar-Perf-Rise:`
#   ci/fp-bar-baseline.jsonl       stage 4, `Fp-Bar-Decrease:`, perf rises `Bar-Perf-Rise:`
#
# Each row also names its REFERENCE lock nodes (the environment both arms evaluate: `nixpkgs`, for stage 3
# `nixpkgs home-manager`, for stage 4 `nixpkgs flake-parts-src nix-fast-build hercules-ci-effects`) and its ARM INPUTS (the files in ci/ that make the gen arm's evaluation and argv).
#
# Each fallen key must be ADMITTED by its register's decrease trailer, naming the key's hash, on a commit
# after the older revision (up to HEAD, so a later commit can admit a fall that already landed; a trailer
# never admits a later fall):
#
#   <Decrease>: <hash> relock den-hoag-<census row>
#       admitted only if one of the row's reference lock nodes moved between the two revisions: upstream moved the bar,
#       and the key's failure enters the census;
#   <Decrease>: <hash> correction <reason>
#       a register correction (a class row that was wrong-class, say), with its reason.
#
# Any other fall is a regression of a working cell and refuses.
#
# THE PERF CLAUSE (a register with a perf trailer key). A RISE of a committed gen `thunks` or `bytes`
# (ADR-0032's EXACT bound; a lowering needs no admission) must be admitted by `Bar-Perf-Rise: <hash>
# <class>`, the hash being that of `<id>\t<evaluator>`, under one of ADR-0032's authorization classes:
#
#   reanchor             admitted only if the ENVIRONMENT moved and nothing under test did: one of the
#                        row's reference lock nodes moved AND every gen member lock node (owner sini, repo
#                        gen-*), gen-merge's own lib/, and the row's arm inputs are unchanged between the
#                        two revisions (an arm input absent at one revision and present at the other moved).
#                        A revision is a commit that moves the register or a valid stamp (THE STAMP, below).
#                        home-manager, flake-parts-src, nix-fast-build and hercules-ci-effects are reference pins
#                        as nixpkgs is: both arms evaluate them, and none is a gen member. ADR-0032: a bound re-anchors
#                        "only when the environment moves — the evaluator or a REFERENCE pin … and never
#                        on a gen member pin, which is the change under test". An evaluator move needs no
#                        trailer: the perf entry is keyed by the evaluator's `--version` line, so a new
#                        evaluator is a new anchor, never a rise.
#   parity               ADR-0032 as written: "A rise on a gated cost row is authorized, whether constant or
#                        marginal, when it does not move the row across parity with its reference arm. A
#                        row already above its reference at the anchor may rise and stays authorized."
#                        Admitted if the new gen figure is <= the new ref figure on both counters, OR the
#                        row was already above its reference at the anchor (the older revision). The
#                        second arm is the passage's own reading ("orchestrator, defaulted, reversible").
#   floor den-hoag-<row> the correctness floor, its attribution the cited row;
#   owner den-hoag-<row> an owner reading;
#   set                  not a cost class: the row's summed `set` (stage 3's `tests` row) changed between the
#                        two revisions, so the figures are of other work and never a rise (the compare's
#                        SET-MOVED reads no COST line either). Admitted only where the set moved, so it can
#                        never carry a rise on an unchanged set, AND where nothing under test moved
#                        (reanchor's second half: every gen member lock node, lib/ and the row's arm inputs
#                        unchanged between the two revisions), so a cost change riding a set move is never
#                        admitted with it: the set move and the cost each take their own revision, or the
#                        cost a cost class. Named by the row's own hash, never by the arm wildcard.
#
# Every trailer in range naming a key's hash is read, and any valid one admits it, so a later trailer for
# the same key (another change's, of a class that does not hold there) never shadows a valid one. The
# `admitted` line cites the OLDEST valid one, the admitting change's own: the range runs to HEAD, so a newer
# valid trailer can be a later change's, written for a later move of the same key.
#
# An ARM-SCOPED trailer `Bar-Perf-Rise: <arm>:* <class>` (the register's file name before
# `-baseline.jsonl`: `modules-sh`, `nixos-bar`, `hm-bar`, `fp-bar`) names every rise of that arm's register in the
# range at once, and each row's class predicate is still read per row: under `parity`, a row that was at
# or under its reference at the anchor and is above it now is refused even under the wildcard. A change
# that moves per-evaluation cost moves every stage-1 row (259 per evaluator), so it owes one line, not 777.
#
# `nixos-bar --write-baseline` and `--fold` print every hash a change needs. Git reads trailers from a
# message's LAST paragraph only, so all of a commit's trailers go in one paragraph (one `-m`).
#
# THE STAMP. An empty commit S on the first-parent line whose last paragraph carries
# `Bar-Registers-Unmoved: <its first parent P, 40-hex> run <P's CI run id>` records that every register at P is P's
# measured figures (the three evaluator columns of that run read 0 disagreements). A valid stamp is a revision of
# every register present at S, so a landing that moved something under test and left every figure unmoved (a
# member-pin relock) can be closed off before the next `reanchor`: S's tree is P's, so a range starting at S starts
# at the attested state. Checked from git alone: the value is exactly `<40-hex> run <digits>` (several trailers are
# joined and refused), the sha is S^1 in full, and S's tree is S^1's. Any other stamp is REFUSED (exit 1) and is no
# revision. NOT checked: that run <id> was green. That is the stamp writer's read, recorded for review, and S's own
# CI run (tree(S) = tree(P)) re-measures P when S is pushed alone.
#
# A FORCE-PUSH rewrites the history this walks, so on a GitHub push event with `forced: true` two more
# reads run against the history the push replaced (`before`): its own register revisions that HEAD no
# longer carries are walked the same way (a fall a squash erased stays a fall), and its tip's register
# is compared with HEAD's (a squash that lowers the bar is a fall). Off GitHub there is no event file
# and this arm does not run.
#
# WHAT THIS DOES NOT DECIDE, read by the landing's review instead:
# - whether the named census row exists, or a correction's reason is right: the trailer is the record;
# - which change a relock admission covers: it is as wide as the gap between two register revisions,
#   so once a reference node moved anywhere in that gap, a gen-merge regression landed in it with a `relock`
#   trailer is admitted too (a `reanchor` is not that wide: it refuses on any gen pin, lib/ or arm-input move);
# - its own edits: it runs from HEAD's tree, so a commit that weakens this file or
#   `modules-sh-ratchet.jq`, or moves a register and edits `registers` with it, escapes it. Review reads
#   every diff to `ci/modules-sh-ratchet.*`, `ci/ratchet-index.py` and `registers`.
#
# Cost: one trailer index per invocation for the linear tail. Ranges crossing a merge
# and replaced/forced ranges use native Git order. No per-row grep or hash process.
# Ordinary pairs share one jq parse across falls and rises. Forced and displaced pairs stay direct.
# Review ci/ratchet-compare.py alongside the shell and predicate.
# Needs git, jq and Python 3, never an evaluator. Run from the repository root:  bash ci/modules-sh-ratchet.sh
# EXIT: 0 every fall admitted · 1 REFUSED, naming each key · 2 CONTROL FAILED, history not read.
set -euo pipefail
# <register> <id form> <decrease-trailer key> <perf-rise trailer key, or -> <reference lock nodes,> <arm inputs, or ->
registers=(
  "ci/modules-sh-baseline.jsonl legacy Modules-Sh-Decrease Bar-Perf-Rise nixpkgs ci/modules-sh-lib.nix,ci/modules-sh-hook.bash,ci/modules-sh.nix"
  "ci/nixos-bar-baseline.jsonl json Nixos-Bar-Decrease Bar-Perf-Rise nixpkgs ci/modules-sh-lib.nix,ci/nixos-bar-eval.nix,ci/bar-walk.nix,ci/nixos-bar-cells.bash,ci/nixos-bar.bash"
  "ci/hm-bar-baseline.jsonl json Hm-Bar-Decrease Bar-Perf-Rise nixpkgs,home-manager ci/modules-sh-lib.nix,ci/hm-bar-eval.nix,ci/bar-walk.nix,ci/hm-bar.patch,ci/hm-bar.nix,ci/hm-bar-cells.bash,ci/nixos-bar.bash"
  "ci/fp-bar-baseline.jsonl json Fp-Bar-Decrease Bar-Perf-Rise nixpkgs,flake-parts-src,nix-fast-build,hercules-ci-effects ci/modules-sh-lib.nix,ci/fp-bar-eval.nix,ci/fp-bar-cells.bash,ci/fp-bar.nix,ci/nixos-bar.bash"
)
here=$(dirname "$0")
control() {
  echo "modules-sh-ratchet: CONTROL FAILED: $*" >&2
  exit 2
}
# A tracker row id as a trailer cites it: the tracker's ids are slugs (`den-hoag-some-ruling-slug-a1b2c`) as
# well as short ids (`den-hoag-a1b2c`). One pattern for every class that names a row, checked before any history
# is read, so a pattern that stops matching the tracker's ids fails as a control, never as a wall of REFUSED.
row='den-hoag-[a-z0-9.-]+'
for c in den-hoag-a1b2c den-hoag-some-ruling-slug-a1b2c; do
  grep -qE "^relock $row\$" <<<"relock $c" || control "the row pattern does not match the row id $c"
done
for c in 'den-hoag-' 'den-hoag-UPPER' 'den-hoag-a b'; do
  ! grep -qE "^relock $row\$" <<<"relock $c" || control "the row pattern matches the malformed id '$c'"
done
if [ "$(git rev-parse --is-shallow-repository)" = true ]; then
  # CI checks out at depth 1; the property needs the register's whole history.
  git fetch --quiet --unshallow origin || control "could not unshallow"
fi
# refsAt <rev>: the register's reference lock nodes (`refs`) at a revision, one `<node>@<rev>` each. A lock
# whose node is not a node-name string (a follows path, say), or lacks it, is unreadable, never "moved".
refsAt() {
  git show "$1:ci/flake.lock" |
    jq -erc --arg refs "$refs" '. as $l | $refs | split(",") | map(. as $n | "\($n)@\($l.nodes[$l.nodes.root.inputs[$n] | strings].locked | (.rev // .narHash) | strings)")' ||
    control "cannot read the reference lock nodes $refs at ${1:0:9}"
}
# Everything under test at a revision: every gen member lock node's rev, gen-merge's own lib/ tree, and the
# register's arm inputs (`inputs`).
underTestAt() {
  git show "$1:ci/flake.lock" |
    jq -erc '[.nodes[] | .locked // {} | select(.owner == "sini" and (.repo // "" | startswith("gen-"))) | "\(.repo)@\(.rev)"] | unique | if length > 0 then . else error("no gen member node") end' ||
    control "cannot read the gen member lock nodes at ${1:0:9}"
  git rev-parse "$1:lib" || control "cannot read lib/ at ${1:0:9}"
  # The gen arm's own inputs in ci/: the file that wires evalModuleTree in, the evaluation, and the runner
  # whose argv is allocated into every evaluation's bytes. None of them is environment. One absent at a
  # revision reads `absent`, so its arrival is a move.
  local f t
  [ "$inputs" = - ] && return 0
  for f in ${inputs//,/ }; do
    t=$(git ls-tree "$1" -- "$f") || control "cannot read $f at ${1:0:9}"
    echo "$f ${t:-absent}"
  done
}
# One index per invocation, no persisted state. Fail before comparing if a
# register read or index step fails. Process substitution would hide its rc.
tmp=$(mktemp -d) || control "cannot create ratchet scratch"
trap 'rm -rf "$tmp"' EXIT
head=$(git rev-parse --verify HEAD) || control "cannot resolve HEAD"
python3 "$here/ratchet-index.py" build "$tmp/index" "${registers[@]}" || control "cannot index trailers"

# One NUL-framed group per jq row: hash, zero or more ordered candidates, empty terminator.
nextCandidates() {
  (( pos < ${#matches[@]} )) || control "missing admission group"
  h=${matches[pos++]}
  cands=()
  while (( pos < ${#matches[@]} )) && [[ -n ${matches[pos]} ]]; do
    cands+=("${matches[pos++]}")
  done
  (( pos < ${#matches[@]} )) || control "incomplete admission group"
  pos=$((pos + 1))
}
refused=0 checked=0
summary=""
# The stamps (THE STAMP, above), read once. `unfold` joins a folded trailer value, so a TAB-led continuation line in
# one commit's message can never read as another commit's `%H<TAB><value>` line. The key is read beside the value
# (`keyonly`), because a key with an empty value prints the same value as no key; it is a refused stamp.
stampKey=Bar-Registers-Unmoved
stamps=()
stampLog=$(git log --first-parent --format="%H%x09%(trailers:key=$stampKey,keyonly,separator=%x20)%x09%(trailers:key=$stampKey,valueonly,unfold,separator=%x20)" HEAD) ||
  control "cannot read the $stampKey trailers on HEAD's history"
while IFS=$'\t' read -r s k v; do
  [ -n "$k" ] || continue
  p=$(git rev-parse --verify -q "${s}^1") || p=none
  if ! grep -qE '^[0-9a-f]{40} run [0-9]+$' <<<"$v"; then
    why="its $stampKey value '$v' is not '<full sha> run <CI run id>', once"
  elif [ "${v%% *}" != "$p" ]; then
    why="it names ${v:0:9}, but its first parent is ${p:0:9}"
  elif [ "$(git rev-parse "${s}^{tree}")" != "$(git rev-parse "${p}^{tree}")" ]; then
    why="it changes the tree of its first parent ${p:0:9}"
  else
    stamps+=("$s")
    echo "stamp ${s:0:9}: registers unmoved at ${p:0:9} (${v#* })"
    continue
  fi
  echo "REFUSED stamp ${s:0:9} ($why)"
  refused=$((refused + 1))
done <<<"$stampLog"
# A deleted or renamed register has zero rows. Only a resolved commit
# with no entry at that path proves absence. Never hide an unreadable blob.
readRegister() {
  local spec=$1 dest=$2 rev=${1%%:*} entry
  if git show "$spec" >"$dest" 2>"$tmp/read-error"; then
    return 0
  fi
  if git rev-parse --verify -q "${rev}^{commit}" >/dev/null &&
    entry=$(git ls-tree "$rev" -- "$reg") && [[ -z $entry ]]; then
    : >"$dest"
    return 0
  fi
  cat "$tmp/read-error" >&2
  control "cannot read $spec"
}

# judge <label> <old rev> <old register spec> <new rev> <trailer range>…: the falls (and perf rises) from
# the old register to <new rev>'s, each needing an admission among the trailers of the ranges.
judge() {
  local label=$1 old=$2 oldSpec=$3 new=$4 fallen rises matches pos=0 a b ua ub moved same env key was now h adm why c e par above cands
  shift 4
  checked=$((checked + 1))
  if [[ $label != *:* && -n ${frame:-} ]]; then
    fallen=$(<"$frame.fall") || control "cannot read falls for $label"
    rises=$(<"$frame.rise") || control "cannot read rises for $label"
  else
    readRegister "$oldSpec" "$tmp/old"
    readRegister "${new}:$reg" "$tmp/new"
    fallen=$(jq -rn --arg keyform "$form" --slurpfile old "$tmp/old" --slurpfile new "$tmp/new" \
      -f "$here/modules-sh-ratchet.jq") || control "cannot read falls for $label"
    rises=""
    if [ "$rise" != - ]; then
      rises=$(jq -rn --arg keyform "$form" --arg part rise --slurpfile old "$tmp/old" \
        --slurpfile new "$tmp/new" -f "$here/modules-sh-ratchet.jq") || control "cannot read rises for $label"
    fi
  fi
  [ -n "$fallen$rises" ] || return 0
  printf '%s\0%s' "$fallen" "$rises" |
    python3 "$here/ratchet-index.py" emit "$tmp/index" "$row" "$arm" "$decrease" "$rise" "$label" "$old" "$@" \
      >"$tmp/rows" || control "cannot read admissions for $label"
  mapfile -d "" -t matches <"$tmp/rows"
  a=$(refsAt "$old") || exit 2
  b=$(refsAt "$new") || exit 2
  moved=no
  [ "$a" = "$b" ] || moved=yes
  if [ -n "$fallen" ]; then
    while IFS=$'\t' read -r key was now; do
      nextCandidates
      adm="" why="no $decrease: $h trailer in $*"
      for c in "${cands[@]}"; do
        if [[ "$c" == "$h relock "* && "$moved" == no ]]; then
          why="a relock admission, but no reference node ($refs) moved in ${old:0:9}..${new:0:9}"
        else
          adm=$c
          break
        fi
      done
      if [ -z "$adm" ]; then
        echo "REFUSED $label $h $was -> $now $key ($why)"
        refused=$((refused + 1))
      else
        echo "admitted $label $h $was -> $now ($adm)"
      fi
    done <<<"$fallen"
  fi
  if [ -z "$rises" ]; then
    (( pos == ${#matches[@]} )) || control "extra admission group"
    return 0
  fi
  # reanchor's environment test: a reference node moved, and nothing under test did (`same`, which `set` needs too).
  ua=$(underTestAt "$old") || exit 2
  ub=$(underTestAt "$new") || exit 2
  same=no
  [ "$ua" != "$ub" ] || same=yes
  env=no
  if [ "$moved" = yes ] && [ "$same" = yes ]; then env=yes; fi
  while IFS=$'\t' read -r key e was now par above setmv; do
    nextCandidates
    adm="" why="no $rise: $h (or $arm:*) trailer in $*"
    for c in "${cands[@]}"; do
      if [[ "${c#* }" == set && "$setmv" != yes ]]; then
        why="a set admission, but the row's summed set did not move in ${old:0:9}..${new:0:9}"
      elif [[ "${c#* }" == set && "$same" != yes ]]; then
        why="a set admission, but a gen member pin, lib/ or an arm input moved in ${old:0:9}..${new:0:9}, so the figures carry a change under test"
      elif [[ "${c#* }" == reanchor && "$env" == no ]]; then
        why="a reanchor admission, but the environment did not move alone in ${old:0:9}..${new:0:9}: reference ($refs) moved=$moved, and a gen member pin, lib/ or an arm input moved, or no reference node did"
      elif [[ "${c#* }" == parity && "$par" == no && "$above" == no ]]; then
        why="a parity admission, but the rise crosses parity: at parity at the anchor, above it now"
      else
        adm=$c
        break
      fi
    done
    if [ -z "$adm" ]; then
      echo "REFUSED $label $h perf rise $was -> $now $key '$e' ($why)"
      refused=$((refused + 1))
    else
      echo "admitted $label $h perf rise $was -> $now ($adm)"
    fi
  done <<<"$rises"
  (( pos == ${#matches[@]} )) || control "extra admission group"
}
ordinary() {
  local i=0 end kind count pid input output frame new old
  (( ${#revs[@]} > 1 )) || return 0
  coproc COMPARE { python3 "$here/ratchet-compare.py" "$tmp" "$reg" "$form" "$rise"; }
  pid=$COMPARE_PID input=${COMPARE[1]} output=${COMPARE[0]}
  while read -r kind count <&"$output"; do
    case $kind in
      done)
        printf 'next\n' >&"$input" || control "cannot finish comparison"
        wait "$pid" || control "comparison failed for $reg"
        (( i + 1 == ${#revs[@]} )) || control "missing comparisons for $reg"
        return 0 ;;
      failed) control "cannot read $count" ;;
      frames|direct) ;;
      *) control "invalid comparison mode" ;;
    esac
    end=$((i + count))
    (( i < end && end < ${#revs[@]} )) || control "invalid comparison count"
    for ((; i < end; i++)); do
      new=${revs[i]} old=${revs[i + 1]}
      frame=""
      if [[ $kind == frames ]]; then frame="$tmp/chunk/$i"; fi
      judge "${new:0:9}" "$old" "${new}^:$reg" "$new" "${old}..HEAD"
    done
    printf 'next\n' >&"$input" || control "cannot advance comparison"
  done
  control "comparison failed for $reg"
}
for spec in "${registers[@]}"; do
  read -r reg form decrease rise refs inputs <<<"$spec"
  arm=${reg#ci/}
  arm=${arm%-baseline.jsonl}
  # A valid stamp is a revision of every register present at it, merged in first-parent order.
  own=()
  for s in "${stamps[@]}"; do git cat-file -e "${s}:$reg" 2>/dev/null && own+=("$s"); done
  if [ "${#own[@]}" -eq 0 ]; then
    git rev-list --first-parent HEAD -- "$reg" >"$tmp/revisions" || control "cannot list $reg"
    mapfile -t revs <"$tmp/revisions"
  else
    fp=$(git rev-list --first-parent HEAD) && regRevs=$(git rev-list --first-parent HEAD -- "$reg") ||
      control "cannot list HEAD's first-parent revisions of $reg"
    printf '%s\n' "$regRevs" "${own[@]}" >"$tmp/include"
    grep -Fx -f "$tmp/include" <<<"$fp" >"$tmp/revisions" || control "cannot combine stamps for $reg"
    mapfile -t revs <"$tmp/revisions"
  fi
  [ "${#revs[@]}" -gt 0 ] || control "no revision of $reg on HEAD's history"
  # revs is newest first; revs[i+1] is the revision revs[i] replaced.
  ordinary
  if [ -n "${GITHUB_EVENT_PATH:-}" ] && [ -e "$GITHUB_EVENT_PATH" ]; then
    forced=$(jq -r '(.forced // false) | if type == "boolean" then tostring else error("not a boolean") end' \
      "$GITHUB_EVENT_PATH") || control "cannot read .forced from $GITHUB_EVENT_PATH"
    if [ "$forced" = true ]; then
      before=$(jq -er '.before | strings' "$GITHUB_EVENT_PATH") || control "a forced push with no .before in $GITHUB_EVENT_PATH"
      git cat-file -e "${before}^{commit}" 2>/dev/null || git fetch --quiet origin "$before" ||
        control "could not fetch the force-pushed-over ${before:0:9}"
      if mb=$(git merge-base "$before" HEAD); then
        since="${mb}..HEAD"
      else
        [[ $? == 1 ]] || control "cannot read replacement merge base"
        since=HEAD
      fi
      git rev-list --first-parent "$before" -- "$reg" >"$tmp/gone" || control "cannot list displaced $reg"
      mapfile -t gone <"$tmp/gone"
      for ((i = 0; i + 1 < ${#gone[@]}; i++)); do
        new=${gone[i]} old=${gone[i + 1]}
        if git merge-base --is-ancestor "$new" HEAD; then
          continue
        else
          [[ $? == 1 ]] || control "cannot read displaced ancestry"
        fi
        judge "replaced:${new:0:9}" "$old" "${new}^:$reg" "$new" "${old}..${before}" "$since"
      done
      if [ "${#gone[@]}" -gt 0 ]; then
        judge "forced:${before:0:9}" "$before" "${before}:$reg" HEAD "$since"
      fi
    fi
  fi
  summary+="${#revs[@]} revisions of $reg, "
done
[[ $(git rev-parse --verify HEAD) == "$head" ]] || control "HEAD moved during traversal"
echo "modules-sh-ratchet: ${summary}$checked changes read, $refused refused"
[ "$refused" -eq 0 ] || exit 1
