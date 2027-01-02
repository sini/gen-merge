# THE PER-PROCESS RUNNER — a program that evaluates each cell in `tests-process-cells.nix` in its
# OWN evaluator process and asserts on the EXIT STATUS, the channel a death is on, and the printed
# value. gen-scope's `ci/tests-process.nix` is the precedent and the reasons are the same: the
# verdict is a process predicate, so it is not a nix-unit output; and it is evidence only for the
# evaluator that computed it, so it is not a sandboxed check, where the evaluator is a derivation
# input identical in every CI column. As `apps.<system>.tests-process` its cells
# call the `nix-instantiate` on PATH, and gen-harness's `ci --tests-process` runs it in every column
# of `evaluators.yml`, refusing a program whose closure carries an evaluator. Locally:
#   nix develop ./ci --command ci --tests-process
#
# gen-graph and gen-identity are not inputs of this flake; they are read off gen-scope's own inputs,
# the edges `flake.lock` already records for it.
#
# The two nta-* cells relocated to gen-aspects' own runner (ADR-0037) — see `tests-process-cells.nix`'s header for why.
{ inputs, ... }:
{
  perSystem =
    { pkgs, ... }:
    let
      # Stage 1: nixpkgs' modules.sh against this engine, scored against its baseline.
      modulesSh = import ./modules-sh.nix { inherit pkgs inputs; };
      # Stage 2: NixOS through eval-config.nix on this engine, scored against its register.
      nixosBar = import ./nixos-bar.nix { inherit pkgs inputs; };
      # Stage 3: home-manager's suite and option docs on this engine.
      hmBar = import ./hm-bar.nix { inherit pkgs inputs; };
      # Stage 4: flake-parts' suite, templates and two real flakes on this engine.
      fpBar = import ./fp-bar.nix { inherit pkgs inputs; };
      # Every `ci/bench` sweep, gated here, because three of the
      # six had decayed to INVALID while no plane ran them. Each is an exit-code or thunk-count instrument whose
      # reading is evidence only for the evaluator that took it, so it runs in every column, under that column's
      # `nix-instantiate`, from a tree laid out as the repository is (each script runs from the root and reads
      # `lib/`, the root and ci flake locks and its own `.nix`).
      benches = [
        "declat-cost"
        "either-totality"
        "elided-application-cost"
        "interface-cost"
        "leaf-context-cost"
        "priority-pushdown-cost"
        "redeclaration-cost"
        "reserved-scope-cost"
        "selfmerge-totality"
      ];
      benchTree = pkgs.runCommand "gen-merge-bench-tree" { } ''
        mkdir -p $out/ci
        cp -r ${../lib} $out/lib
        cp ${../flake.lock} $out/flake.lock
        cp ${./flake.lock} $out/ci/flake.lock
        cp -r ${./bench} $out/ci/bench
        # the ONE byte reader, which `redeclaration-cost.sh` sources as the runner does
        cp ${./stats-bytes.bash} $out/ci/stats-bytes.bash
        # `leaf-context-cost` mounts the README's output slot and its twin from the cells' own fixtures
        mkdir -p $out/ci/tests/_fixtures
        cp ${./tests/_fixtures/output-slot-over-raw.nix} $out/ci/tests/_fixtures/output-slot-over-raw.nix
        cp ${./tests/_fixtures/output-slot-relatives.nix} $out/ci/tests/_fixtures/output-slot-relatives.nix
      '';
    in
    {
      apps.modules-sh.program = "${modulesSh}/bin/modules-sh";
      apps.nixos-bar.program = "${nixosBar}/bin/nixos-bar";
      apps.hm-bar.program = "${hmBar}/bin/hm-bar";
      apps.fp-bar.program = "${fpBar}/bin/fp-bar";
      apps.tests-process.program = pkgs.writeShellScriptBin "tests-process" (
        ''
          set -e
          # The tools the body calls, declared rather than ambient — and never an evaluator.
          export PATH=${
            pkgs.lib.makeBinPath [
              pkgs.coreutils
              pkgs.gnugrep
              pkgs.gnused
              # the bench sweeps' arithmetic
              pkgs.python3
            ]
          }:$PATH
          export cells=${./tests-process-cells.nix} libSrc=${../lib}
          # the staged witnesses' stock-abort twins, a cells file of its own over the seam and the shared fixture
          export stockCells=${pkgs.writeText "tests-process-stock-cells.nix" "import ${./tests-process-stock-cells.nix} { seamSrc = ${./modules-sh-lib.nix}; stagedSetsSrc = ${./tests/_fixtures/staged-nested-sets.nix}; frameModsSrc = ${./tests/_fixtures/stock-frame}; }"}
          # the recursive union's fold cost and its stock twin, a cells file of its own over the seam
          export roleCells=${pkgs.writeText "tests-process-roles.nix" "import ${./tests-process-roles.nix} { seamSrc = ${./modules-sh-lib.nix}; }"}
          export foldCells=${pkgs.writeText "tests-process-fold-cells.nix" "import ${./tests-process-fold-cells.nix} { seamSrc = ${./modules-sh-lib.nix}; }"}
          export nestingElideCells=${pkgs.writeText "tests-process-nesting-elide.nix" "import ${./tests-process-nesting-elide.nix} { seamSrc = ${./modules-sh-lib.nix}; }"}
          export generatedRowCells=${pkgs.writeText "tests-process-generated.nix" "import ${./tests-process-generated.nix} { genDifferentialSrc = ${inputs.gen-differential}; generatedFixtureSrc = ${./tests/_fixtures/generated.nix}; }"}
          export genPreludeSrc=${inputs.gen-prelude} genIdentitySrc=${inputs.gen-scope.inputs.gen-identity}
          export genGraphSrc=${inputs.gen-scope.inputs.gen-graph} genTypesSrc=${inputs.gen-types}
          export genAlgebraSrc=${inputs.gen-types.inputs.gen-algebra}
          export genMemoSrc=${inputs.gen-memo} genScopeSrc=${inputs.gen-scope}
          # nixpkgs as a VALUE, for the one cell folding a stock nixpkgs container (never a lib dep).
          export nixpkgsSrc=${inputs.nixpkgs}
          # A fresh working directory per run, as gen-scope's runner needs.
          TMPDIR=$(mktemp -d) out=$(mktemp)
          export TMPDIR out
          trap 'rm -rf "$TMPDIR" "$out"' EXIT
          cd "$TMPDIR"
          # The evaluator the cells run under, from this process and the binary they call.
          echo "evaluator: $(nix-instantiate --version | sed -n 1p)"
          # Its family, projected from that line as the registers key a column (`nixos-bar.bash`).
          evaluatorFamily=$(nix-instantiate --version | sed -n 1p | sed -nE 's/^nix-instantiate \((Determinate|Lix|Nix)[ ,)].*/\1/p')
          [ -n "$evaluatorFamily" ] || {
            echo "tests-process: CONTROL FAILED: no evaluator family of Nix, Determinate and Lix in '$(nix-instantiate --version | sed -n 1p)'" >&2
            exit 2
          }
          # A thunk count is defined only for a serial run, so the counted cells below (`callsOf`, `thunksOf`) are
          # serial, and every other cell runs under the column's own evaluator, Determinate's parallel one
          # included. The options are resolved once (gen-harness `lib.serialEval`); `evalArm` carries them only
          # while NIX_SHOW_STATS is set, so a counted cell cannot run unpinned, nor a correctness cell pinned.
          # shellcheck disable=SC1091
          source ${inputs.gen-harness.lib.serialEval { inherit pkgs; }}
          serialEvalOptions "$(command -v nix-instantiate)" || {
            echo "tests-process: CONTROL FAILED: the serial options of $(command -v nix-instantiate) could not be resolved" >&2
            exit 2
          }
          echo "tests-process: serial options: ''${SERIAL_EVAL[*]:-(none)}"
          # TESTS_PROCESS_ONLY=<glob>[,<glob>…] runs only the named blocks: a bar, a bench sweep,
          # or a cell group (named below, each with its own controls). Unset, every block runs and the plane is
          # today's. A selected run is PARTIAL: it never prints the plane's line, and green it exits 3, never 0,
          # so no gate reading this program's exit or its line can be satisfied by it.
          cellBlocks="foreign-chain-cost shared-choice-cost one-record-demand bytes-instrument contribution-growth outer-options-read rename-cycle-read undeclared-gen-abort nullor-chain engine-option-names mt-regress
            own-check-reads candidate-modules phrase-cycle foreign-knot name-keyset cyclic-derive key-walk-wide
            prefix-keyed identity-walk identity-walk-list identity-chain-cost met-cost witnessed-fold-cost collection-join-cost spine-cost foreign-share-cost import-chain-cost staged-cost closure-walk empty-read-cost decl-sites-cost sole-site-cost carried-demand-cost served-group-cost childfold-cost decl-share-cost
            graph-cost reuse-cost either-gate-cost door-cost native-cursor role-fold union-fold either-chain union-choice freeform-question nullor-tail nullor-first-force stock-abort stock-frame nesting-elide generated-differential-rows"
          allBlocks="modules-sh nixos-bar hm-bar fp-bar ${pkgs.lib.concatStringsSep " " benches} $cellBlocks"
          tpsel_partial=0 tpsel_picked="" tpsel_skipped="" tpsel_selected=" "
          [ -z "''${TESTS_PROCESS_ONLY+x}" ] || tpsel_partial=1
          # The selection is parsed ONCE, here, into `selected`; `sel` only reads it. The grammar is comma-separated
          # globs of [A-Za-z0-9-] with `*` and `?`: whitespace, a newline, an empty element and any other glob
          # character refuse, and so does an element matching no block. `[[ == ]]` never expands a pathname.
          refuseSel() {
            echo "tests-process: TESTS_PROCESS_ONLY=$(printf %q "$TESTS_PROCESS_ONLY"): $1; refusing rather than reading green. Blocks: $(echo $allBlocks)" >&2
            exit 2
          }
          if [ "$tpsel_partial" = 1 ]; then
            tpsel_re='^[A-Za-z0-9*?-]+(,[A-Za-z0-9*?-]+)*$'
            [[ $TESTS_PROCESS_ONLY =~ $tpsel_re ]] || refuseSel "not a comma-separated list of block globs ([A-Za-z0-9-], * and ?)"
            IFS=, read -ra tpsel_globs <<< "$TESTS_PROCESS_ONLY"
            for tpsel_g in "''${tpsel_globs[@]}"; do
              tpsel_hit=0
              for tpsel_b in $allBlocks; do
                # shellcheck disable=SC2053 # the right side is the glob
                if [[ $tpsel_b == $tpsel_g ]]; then
                  tpsel_hit=1
                  [[ $tpsel_selected == *" $tpsel_b "* ]] || tpsel_selected+="$tpsel_b "
                fi
              done
              [ "$tpsel_hit" = 1 ] || refuseSel "'$tpsel_g' matches no block"
            done
            tpsel_n=$(echo $tpsel_selected | wc -w)
            [ "$tpsel_n" -gt 0 ] || refuseSel "it selects no block"
            echo "tests-process: PARTIAL run, TESTS_PROCESS_ONLY='$TESTS_PROCESS_ONLY' selects $tpsel_n of $(echo $allBlocks | wc -w) blocks:$tpsel_selected"
          fi
          sel() {
            [ "$tpsel_partial" = 1 ] || return 0
            if [[ $tpsel_selected == *" $1 "* ]]; then tpsel_picked+=" $1"; return 0; fi
            tpsel_skipped+=" $1"
            return 1
          }
          # Stage 1 runs FIRST, then stage 2, stage 3
          # and stage 4, and their
          # statuses are held to the end, so a red cell below
          # (which stops this runner) never hides their reports, nor their reports the cells.
          modulesRc=0
          if sel modules-sh; then ${modulesSh}/bin/modules-sh || modulesRc=$?; fi
          nixosBarRc=0
          if sel nixos-bar; then ${nixosBar}/bin/nixos-bar || nixosBarRc=$?; fi
          hmBarRc=0
          if sel hm-bar; then ${hmBar}/bin/hm-bar || hmBarRc=$?; fi
          fpBarRc=0
          if sel fp-bar; then ${fpBar}/bin/fp-bar || fpBarRc=$?; fi
          # The bench sweeps, each held to the end as the bars are. The counted ones read the serial options
          # through GEN_SERIAL_EVAL, as under the ci devshell. 0/0 is a false pass, so the count is held too.
          export GEN_SERIAL_EVAL=${inputs.gen-harness.lib.serialEval { inherit pkgs; }}
          benchRc=0 benchRan=0 benchWant=0
          for b in ${pkgs.lib.concatStringsSep " " benches}; do
            sel "$b" || continue
            benchWant=$((benchWant + 1))
            rc=0
            ${pkgs.bash}/bin/bash ${benchTree}/ci/bench/$b.sh || rc=$?
            benchRan=$((benchRan + 1))
            echo "tests-process: bench $b exited $rc"
            [ "$rc" -eq 0 ] || benchRc=1
          done
          [ "$tpsel_partial" = 1 ] || [ "$benchWant" -eq ${toString (builtins.length benches)} ] || {
            echo "tests-process: CONTROL FAILED: selected $benchWant bench sweeps in a full run, want ${toString (builtins.length benches)}" >&2
            benchRc=2
          }
          [ "$benchRan" -eq "$benchWant" ] || {
            echo "tests-process: CONTROL FAILED: ran $benchRan bench sweeps, want $benchWant" >&2
            benchRc=2
          }
        ''
        + ''
          export NIX_STATE_DIR=$TMPDIR/nix-state NIX_LOG_DIR=$TMPDIR/nix-log
          ran=0 chainK="" maxCallDepth=""
          # The spy's trace label, generated fresh per run and never written down, so no text a cell
          # or a document carries can be mistaken for a firing.
          label="spy-$(head -c 12 /dev/urandom | od -An -tx1 | tr -d ' \n')"
          # traced <arm>: the number of lines on stderr carrying this run's label.
          traced() {
            grep -c "trace: $label\$" "$TMPDIR/err" || true
          }
          die() {
            echo "tests-process: FAILED at cell $1: $2" >&2
            exit 1
          }
          # The byte reader (den-hoag-trbso), the one `redeclaration-cost.sh` sources too; `fam` keys its pins. It is
          # the one family reading above (`evaluatorFamily`), in the reader's spelling, never a second derivation.
          # shellcheck disable=SC1091
          source ${./stats-bytes.bash}
          fam=$(statsFamily "$evaluatorFamily") || {
            echo "tests-process: CONTROL FAILED: the byte reader names no family for '$evaluatorFamily'" >&2
            exit 2
          }
          # blk <name> <n> … endblk: a cell group and its declared evaluation count, held exactly. A full run
          # checks every declaration, so a selected run's count is one CI has already verified.
          tpsel_blkSeen=0 tpsel_blkWant=0 tpsel_blk=""
          blk() {
            [ -z "$tpsel_blk" ] || die "$1" "block $1 opened inside block $tpsel_blk"
            [[ " $(echo $cellBlocks) " == *" $1 "* ]] || die "$1" "block $1 is not in cellBlocks"
            tpsel_blk=$1 tpsel_blkN=$2 tpsel_blkStart=$ran
            tpsel_blkSeen=$((tpsel_blkSeen + 1)) tpsel_blkWant=$((tpsel_blkWant + $2))
            if [ "$1" = outer-options-read ] && [ "$tpsel_partial" = 1 ]; then
              echo "tests-process: note: outer-options-read is environment-sensitive: under store = daemon with a redirected state dir it dies before evaluating; gen-harness 7d54046's store = auto, pinned here, is what CI resolves"
            fi
          }
          endblk() {
            [ $((ran - tpsel_blkStart)) = "$tpsel_blkN" ] || die "$tpsel_blk" "block $tpsel_blk ran $((ran - tpsel_blkStart)) evaluations, declared $tpsel_blkN"
            tpsel_blk=""
          }
          # evalArm <arm>: runs one cell in its own process; leaves rc/val set. The value variable
          # is `val`, never `out` — `out` is the derivation's own output path. A non-empty `maxCallDepth` bounds the
          # process's call depth, and a non-empty `showTrace` writes the whole trace to stderr.
          evalArm() {
            rc=0
            val=$(nix-instantiate ''${NIX_SHOW_STATS:+"''${SERIAL_EVAL[@]}"} ''${maxCallDepth:+--option max-call-depth "$maxCallDepth"} ''${showTrace:+--show-trace} --eval --strict --readonly-mode \
              --argstr arm "$1" \
              --argstr libSrc "$libSrc" \
              --argstr genPreludeSrc "$genPreludeSrc" \
              --argstr genIdentitySrc "$genIdentitySrc" \
              --argstr genGraphSrc "$genGraphSrc" \
              --argstr genTypesSrc "$genTypesSrc" \
              --argstr genAlgebraSrc "$genAlgebraSrc" \
              --argstr genMemoSrc "$genMemoSrc" \
              --argstr genScopeSrc "$genScopeSrc" \
              --argstr label "$label" \
              --argstr nixpkgsSrc "$nixpkgsSrc" \
              --argstr chainK "$chainK" \
              "$cells" 2> "$TMPDIR/err") || rc=$?
            ran=$((ran + 1))
          }
          # callsOf <arm>: runs one cell with the evaluator's statistics on, requires exit 0, and
          # leaves the process's own nrFunctionCalls in `calls`. A stats file with no count is a
          # broken instrument and dies as one, never a zero.
          callsOf() {
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            rm -f "$TMPDIR/stats"
            evalArm "$1"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die "$1" "expected exit 0, got $rc"
            calls=$(tr -d ' \n' < "$TMPDIR/stats" | grep -o '"nrFunctionCalls":[0-9]*' | cut -d: -f2 || true)
            [ -n "$calls" ] || die "$1" "the evaluator wrote no nrFunctionCalls to $TMPDIR/stats: cannot measure"
          }

          # thunksOf <arm>: as callsOf, leaving the process's own nrThunks in `thunks`.
          thunksOf() {
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            rm -f "$TMPDIR/stats"
            evalArm "$1"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die "$1" "expected exit 0, got $rc"
            thunks=$(tr -d ' \n' < "$TMPDIR/stats" | grep -o '"nrThunks":[0-9]*' | cut -d: -f2 || true)
            [ -n "$thunks" ] || die "$1" "the evaluator wrote no nrThunks to $TMPDIR/stats: cannot measure"
          }

          # listBytesOf <arm>: as callsOf, leaving the process's own list.bytes in `bytes`.
          listBytesOf() {
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            rm -f "$TMPDIR/stats"
            evalArm "$1"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die "$1" "expected exit 0, got $rc"
            bytes=$(tr -d ' \n' < "$TMPDIR/stats" | grep -o '"list":{[^}]*}' | grep -o '"bytes":[0-9]*' | cut -d: -f2 || true)
            [ -n "$bytes" ] || die "$1" "the evaluator wrote no list.bytes to $TMPDIR/stats: cannot measure"
          }

          # statsOf <arm>: as callsOf, leaving the process's own nrFunctionCalls in `calls`, nrThunks in `thunks`,
          # allocated bytes (values, environments, sets and lists) in `bytes` and nrPrimOpCalls in `primops`, all from one
          # evaluation. A statistics file missing any of the four is a broken instrument and dies as one, never a zero.
          statsOf() {
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            rm -f "$TMPDIR/stats"
            evalArm "$1"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die "$1" "expected exit 0, got $rc"
            calls="" thunks="" bytes="" primops=""
            stats=$(python3 -c 'import json,sys; s=json.load(open(sys.argv[1])); print(s["nrFunctionCalls"], s["nrThunks"], sum(s[k]["bytes"] for k in ("values","envs","sets","list")), s["nrPrimOpCalls"])' "$TMPDIR/stats" || true)
            read -r calls thunks bytes primops <<< "$stats" || true
            [ -n "$primops" ] || die "$1" "the evaluator's statistics in $TMPDIR/stats carry no calls, thunks, bytes and primop calls: cannot measure"
          }

          # bytesOf <arm>: as thunksOf, leaving the process's B in `bytes` and its gc.totalBytes in `totalBytes`.
          bytesOf() {
            thunksOf "$1"
            statsBytes "$TMPDIR/stats" "$fam" || die "$1" "$statsErr"
            bytes=$statsB totalBytes=$statsTotal
          }

          if sel shared-choice-cost; then blk shared-choice-cost 24
          cells_native=$cells cells=${import ./tests-process-shared-choice.nix { inherit pkgs; }}
          # Slopes per position. The fresh arm instantiates the shared judgement (`rebuildClosed.guard.judged`) at
          # every position. In `owed` and the property arms an element's coercion side states a `verify`, which is asked of
          # the definitions: a property around them is discharged once, over `owed`.
          choiceSlope() {
            local choice=$1 dt=$2 dc=$3 db=$4 pt pc pb pn gap
            if [ "$fam" = lix ]; then db=$5; fi
            for chainK in 1 8 64; do
              statsOf "$choice"
              [ "$val" = "$chainK" ] || die "$choice" "expected $chainK lists, got $val"
              echo "shared-choice $choice $chainK $thunks $calls $bytes"
              if [ "$chainK" != 1 ]; then
                gap=$((chainK - pn))
                [ "$((thunks - pt))" -eq "$((gap * dt))" ] &&
                  [ "$((calls - pc))" -eq "$((gap * dc))" ] &&
                  [ "$((bytes - pb))" -eq "$((gap * db))" ] ||
                  die "$choice" "expected $dt thunks, $dc calls and $db bytes per position over $pn..$chainK"
              fi
              pt=$thunks pc=$calls pb=$bytes pn=$chainK
            done
          }
          choiceSlope plain       19 33 1152  752
          choiceSlope distinct    28 38 1808 1152
          choiceSlope fresh       62 39 2792 1544
          choiceSlope owed        48 94 2832 1888
          choiceSlope override    70 103 3696 2304
          choiceSlope merge       74 111 3912 2424
          choiceSlope order       73 108 4000 2576
          choiceSlope conditional 69 107 3728 2352
          cells=$cells_native chainK=""
          endblk; fi

          if sel bytes-instrument; then blk bytes-instrument 9
          # THE INSTRUMENT'S CELLS (den-hoag-trbso §3a.2, §3a.4), through the one reader both byte gates read.
          # bytes-reader-refuses: the reader over canned statistics, no evaluation. Each field's object removed, one
          # object twice, a Lix file counting values and a Nix file counting none each refuse by name; the intact
          # file under each family reads its sum, so the refusals are not the reader failing on everything.
          canned() {
            local f b
            echo "{"
            for f in envs list sets symbols values; do
              [ "$f" != "$1" ] || continue
              case "$f" in
                envs) b=1000 ;;
                list) b=200 ;;
                sets) b=30 ;;
                symbols) b=4 ;;
                values) b=$3 ;;
              esac
              printf '  "%s": {\n    "bytes": %s,\n    "number": 7\n  },\n' "$f" "$b"
              [ "$f" != "$2" ] || printf '  "%s": {\n    "bytes": %s,\n    "number": 7\n  },\n' "$f" "$b"
            done
            printf '  "gc": {\n    "totalBytes": 99\n  }\n}\n'
          }
          # refusesStats <case> <family> <text>: the reader refuses $TMPDIR/canned, naming <text>.
          refusesStats() {
            nref=$((nref + 1))
            statsErr=""
            if statsBytes "$TMPDIR/canned" "$2"; then
              die bytes-reader-refuses "$1: the reader read the file ($statsB B), it did not refuse"
            fi
            [[ $statsErr == *"$3"* ]] || die bytes-reader-refuses "$1: the refusal does not name '$3': $statsErr"
          }
          # The refusals owed: one per field of B, one duplicated object, and the two values.bytes contradictions.
          fields="envs list sets values symbols" nref=0
          wantRef=$(($(echo $fields | wc -w) + 3))
          canned - - 50000 > "$TMPDIR/canned"
          statsBytes "$TMPDIR/canned" nix || die bytes-reader-refuses "the intact file refused under Nix: $statsErr"
          [ "$statsB" = 51234 ] || die bytes-reader-refuses "the intact file reads $statsB B under Nix, not 51234"
          canned - - 0 > "$TMPDIR/canned"
          statsBytes "$TMPDIR/canned" lix || die bytes-reader-refuses "the intact file refused under Lix: $statsErr"
          [ "$statsB" = 1234 ] || die bytes-reader-refuses "the intact file reads $statsB B under Lix, not 1234"
          for f in $fields; do
            canned "$f" - 50000 > "$TMPDIR/canned"
            refusesStats "without $f" nix "could not measure: 0 objects \"$f\""
          done
          canned - list 50000 > "$TMPDIR/canned"
          refusesStats "list twice" nix "could not measure: 2 objects \"list\""
          canned - - 1 > "$TMPDIR/canned"
          refusesStats "Lix counting values" lix "Lix began counting values (1 B)"
          canned - - 0 > "$TMPDIR/canned"
          refusesStats "Nix counting no values" nix "nix reports values.bytes = 0"
          [ "$nref" = "$wantRef" ] || die bytes-reader-refuses "$nref refusals driven, $wantRef owed"
          # A version line naming no family is refused, never read as Nix.
          if statsFamily "nix-instantiate (Unknown) 0.0" 2> /dev/null; then
            die bytes-reader-refuses "a version line naming no family was read as a family"
          fi
          echo "bytes-reader-refuses: $nref of $wantRef refusals by name, an unknown family refused, the intact file read under Nix and Lix"
          # bytes-element: one planted element registers, exactly the family's element constant (one Value cell and
          # one list slot: 56 B on Nix and Determinate, 24 B on Lix, which counts no Value cells).
          bytesOf instrumentPlant-0; p0=$bytes p0t=$totalBytes
          bytesOf instrumentPlant-0; p0b=$bytes
          bytesOf instrumentPlant-1; pel=$((bytes - p0)) p1t=$totalBytes
          echo "bytes-element: $pel B for one planted element over B(0) = $p0 B (totalBytes $p0t -> $p1t)"
          [ "$pel" -gt 0 ] || die bytes-element "could not measure: one planted element reads $pel B"
          case "$fam" in
            lix) ec=24 ;;
            *) ec=56 ;;
          esac
          [ "$pel" = "$ec" ] || die bytes-element "one planted element reads $pel B on $fam, not its $ec B"
          # bytes-null: the same cell in two processes reads the same B exactly, so no reading carries a time, a
          # PID or an address. Its discrimination is bytes-element firing in this run.
          [ "$p0b" = "$p0" ] || die bytes-null "one cell read $p0 B and $p0b B in two processes"
          echo "bytes-null: B(0) = $p0 B in two processes"
          # bytes-linear: B(k) - B(0) = k times the element, at k = 64 and 128. Monotone alone would pass
          # gc.totalBytes on this fixture; exactly linear does not.
          bytesOf instrumentPlant-64; p64=$((bytes - p0)) p64t=$totalBytes
          bytesOf instrumentPlant-128; p128=$((bytes - p0)) p128t=$totalBytes
          echo "bytes-linear: $p64 / $p128 B at k = 64 / 128 (totalBytes $p64t / $p128t)"
          [ "$p64" = $((64 * pel)) ] && [ "$p128" = $((128 * pel)) ] \
            || die bytes-linear "B is not linear in the planted list: $p64 / $p128 B at k = 64 / 128, element $pel B"
          # bytes-pin: the plant at k = 64 under the exact, two-sided pin every byte gate uses; one element over it
          # must refuse as a rise, one under it as a fall.
          ipn=3584 ipl=1536 ipd=3584
          statsPin "the plant at k = 64" "$p64" "$ipn" "$ipl" "$ipd" "$fam" || die bytes-pin "$statsErr"
          bytesOf instrumentPlant-63; p63=$((bytes - p0)) p63t=$totalBytes
          bytesOf instrumentPlant-65; p65=$((bytes - p0)) p65t=$totalBytes
          [ "$p63" = $((p64 - pel)) ] && [ "$p65" = $((p64 + pel)) ] \
            || die bytes-pin "k = 63 / 65 read $p63 / $p65 B, not one element under and over $p64 B"
          if statsPin "the plant at k = 65" "$p65" "$ipn" "$ipl" "$ipd" "$fam"; then
            die bytes-pin "a reading one element over the pin passed ($p65 B)"
          fi
          [[ $statsErr == *"rose to $p65 B"* ]] || die bytes-pin "k = 65 did not refuse as a rise: $statsErr"
          if statsPin "the plant at k = 63" "$p63" "$ipn" "$ipl" "$ipd" "$fam"; then
            die bytes-pin "a reading one element under the pin passed ($p63 B)"
          fi
          [[ $statsErr == *"fell to $p63 B"* ]] || die bytes-pin "k = 63 did not refuse as a fall: $statsErr"
          echo "bytes-pin: $p64 B at k = 64 holds its pin; k = 65 ($p65 B) refuses as a rise, k = 63 ($p63 B) as a fall (totalBytes $p63t / $p64t / $p65t)"
          # bytes-symbol: one fresh name registers, through symbols.bytes, which B sums and the four-field sum does
          # not: 2 B for its two characters on Nix and Lix, a flat 32 B on Determinate. A name the process had
          # already interned would read 0 there, so freshness is checked first, by name.
          bytesOf instrumentSymbols-0; y0=$bytes y0t=$totalBytes
          statsField "$TMPDIR/stats" symbols || die bytes-symbol "$statsErr"
          ys0=$statsFieldBytes
          bytesOf instrumentSymbols-1; ys=$((bytes - y0)) y1t=$totalBytes
          statsField "$TMPDIR/stats" symbols || die bytes-symbol "$statsErr"
          dsym=$((statsFieldBytes - ys0))
          echo "bytes-symbol: $ys B for one fresh name, $dsym B of it symbols.bytes (totalBytes $y0t -> $y1t)"
          case "$fam" in
            lix) yc=90 sc=2 ;;
            determinate) yc=200 sc=32 ;;
            *) yc=170 sc=2 ;;
          esac
          [ "$dsym" = "$sc" ] \
            || die bytes-symbol "fixture name not fresh: symbols.bytes moved $dsym B, not $sc B on $fam; the name the fixture interns is already interned in this process"
          [ "$ys" = "$yc" ] || die bytes-symbol "one fresh name reads $ys B on $fam, not its $yc B"
          endblk; fi

          if sel contribution-growth; then blk contribution-growth 5
          # Subtract the same evaluator and fixture at zero entries. The four digests pin the
          # original ordered relation, including duplicate paths inside each footprint.
          # Bytes are B (den-hoag-trbso), each net figure pinned exactly per family; 2.25x stays as the law.
          relationCost() {
            bytesOf "$1"
            [ "$bytes" -gt 0 ] && [ "$thunks" -gt 0 ] || die "$1" "missing allocation counters"
            if [ "$#" -eq 2 ]; then
              [ "$val" = "\"$2\"" ] || die "$1" "ordered contribution relation changed: $val"
            fi
          }
          relationCost contribution-empty
          baseB=$bytes baseT=$thunks baseX=$totalBytes
          for shape in mixed hot; do
            if [ "$shape" = mixed ]; then
              small=cb472054f7c61313144022e66a7f834299c7d4efd8c1d9081e72c92d8262dab0
              large=1492b4c92abcf40c59baf484eedd282e359d020c0068c793b8800cce0237d6c5
              # B net of contribution-empty at 1024 and 2048 entries: Nix, Lix, Determinate
              p1="1354809 715769 1392808" p2="2710585 1432569 2785448"
            else
              small=62c3b8ce250e59f4ebd2ce23846133563ffb5c8ca867090425538c792387cca2
              large=c6acc2ee572781b5bdddfb497bce2cd79cfd1b27fc40c5f6437c8e9d91c6b39a
              p1="1229066 639130 1229128" p2="2457866 1278106 2457928"
            fi
            relationCost "contribution-$shape-1024" "$small"
            b1=$((bytes-baseB)) t1=$((thunks-baseT)) x1=$totalBytes
            relationCost "contribution-$shape-2048" "$large"
            b2=$((bytes-baseB)) t2=$((thunks-baseT)) x2=$totalBytes
            echo "contribution-$shape net B $b1 -> $b2, thunks $t1 -> $t2 (totalBytes $baseX / $x1 / $x2)"
            # shellcheck disable=SC2086 # each pin list is three words, Nix Lix Determinate
            statsPin "contribution-$shape net B at 1024" "$b1" $p1 "$fam" || die "contribution-$shape-1024" "$statsErr"
            # shellcheck disable=SC2086
            statsPin "contribution-$shape net B at 2048" "$b2" $p2 "$fam" || die "contribution-$shape-2048" "$statsErr"
            (( b1 > 0 && b2 > 0 && 4*b2 <= 9*b1 )) || die "$shape" "contribution bytes grew beyond 2.25x"
            (( t1 > 0 && t2 > 0 && 10*t2 <= 21*t1 )) || die "$shape" "contribution thunks grew beyond 2.1x"
          done
          endblk; fi

          if sel one-record-demand; then blk one-record-demand 8
          # Reading the coherence mark still forces a check that depends on its own published type.
          cells_native=$cells cells=${pkgs.writeText "tests-process-one-record.nix" "import ${./tests-process-one-record.nix} { seamSrc = ${./modules-sh-lib.nix}; }"}
          evalArm one-record-stock
          [ "$rc" -eq 0 ] && [ "$val" = '{ r = 0; x = 1; }' ] || die one-record-stock "expected the stock value, got $rc '$val'"
          evalArm one-record-demand
          [ "$rc" -ne 0 ] || die one-record-demand "expected recursion, got '$val'"
          grep -q 'infinite recursion encountered' "$TMPDIR/err" || die one-record-demand "missing recursion diagnostic"
          for arm in ss2 doc elt; do
            evalArm "$arm"
            [ "$rc" -eq 1 ] || die "$arm" "expected a check refusal, got $rc '$val'"
            grep -Eq 'error: PC$' "$TMPDIR/err" || die "$arm" "missing check refusal"
            evalArm "try-$arm"
            [ "$rc" -eq 0 ] && [ "$val" = false ] || die "$arm" "expected a caught refusal, got $rc '$val'"
          done
          cells=$cells_native
          endblk; fi

          if sel outer-options-read; then blk outer-options-read 3
          # The outer fixpoint reading the evaluation's own `options` from a
          # plain attrset DIVERGES: non-zero exit, the infinite-recursion channel, no value. An
          # admission that skips the declaration guard for a formal-free module answers here.
          evalArm outer-options-read
          [ "$rc" -ne 0 ] || die outer-options-read "expected a death, got exit 0 with '$val'"
          grep -q 'infinite recursion encountered' "$TMPDIR/err" || die outer-options-read "death is not the infinite-recursion channel"
          # Its live controls, same runner, same wiring: the in-module form refuses BY NAME (the
          # guard is live), and a stratum-2 read of the same fixpoint answers (the wiring evaluates).
          evalArm in-module-options-read
          [ "$rc" -ne 0 ] || die in-module-options-read "expected a by-name refusal, got exit 0 with '$val'"
          grep -Fq "gen-merge: a module read \`options' while its own declarations were being folded" "$TMPDIR/err" || die in-module-options-read "refusal is not the declaration guard's named refusal"
          evalArm outer-default-read
          [ "$rc" -eq 0 ] || die outer-default-read "expected exit 0, got $rc"
          [ "$val" = '"on"' ] || die outer-default-read "expected value \"on\", got '$val'"
          endblk; fi

          if sel rename-cycle-read; then blk rename-cycle-read 3
          # A rename cycle dies on the guard's named channel under the staged passes;
          # a declaration reading a field its target lacks dies as nixpkgs does, and a module catching
          # a stamped-view refusal reaches the recursion abort (the stated prices).
          evalArm rename-cycle-read
          [ "$rc" -ne 0 ] || die rename-cycle-read "expected a by-name refusal, got exit 0 with '$val'"
          grep -Fq "gen-merge: a module read \`options' while its own declarations were being folded" "$TMPDIR/err" || die rename-cycle-read "refusal is not the declaration guard's named refusal"
          evalArm leaf-reads-absent-field
          [ "$rc" -ne 0 ] || die leaf-reads-absent-field "expected a death, got exit 0 with '$val'"
          grep -q "attribute 'example' missing" "$TMPDIR/err" || die leaf-reads-absent-field "death is not the missing-attribute channel"
          evalArm catch-group
          [ "$rc" -eq 0 ] || die catch-group "expected exit 0, got $rc"
          [ "$val" = '{ x = 3; }' ] || die catch-group "expected nixpkgs' value { x = 3; }, got '$val'"
          endblk; fi

          if sel undeclared-gen-abort; then blk undeclared-gen-abort 6
          # Nixpkgs' abort and divergence in a declaration of a module not declared gen
          # grammar are inherited, on nixpkgs' channel.
          for arm in undeclared-gen-abort unread-root-declaration-aborts; do
            evalArm "$arm"
            [ "$rc" -ne 0 ] || die "$arm" "expected a death, got exit 0 with '$val'"
            grep -q 'declaration aborted' "$TMPDIR/err" || die "$arm" "death is not the declaration's own abort"
          done
          # Value-read chains at gen-merge's own call-depth ceilings serve their length, k per
          # evaluator family because Determinate 3.24.3 counts selections towards max-call-depth (each k passes, k+1
          # dies). Arm B, the relational form (gen serves the base's ceiling on the same evaluator, ADR-0033
          # 2026-10-20), re-arms when its construction lands. Every chain is run and every failure reported.
          case $evaluatorFamily in
            Determinate) chains="value-chain-root:87 value-chain-group:88 value-chain-group-unheld:768" ;;
            *) chains="value-chain-root:91 value-chain-group:92 value-chain-group-unheld:1248" ;;
          esac
          chainFails=""
          for cell in $chains; do
            arm=''${cell%%:*} chainK=''${cell#*:}
            evalArm "$arm"
            if [ "$rc" -ne 0 ]; then
              chainFails="$chainFails; $arm: expected exit 0 (a chain of $chainK value reads), got $rc: $(grep -m1 -E 'error' "$TMPDIR/err" || true)"
            elif [ "$val" != "$chainK" ]; then
              chainFails="$chainFails; $arm: expected value $chainK, got '$val'"
            fi
          done
          chainK=""
          [ -z "$chainFails" ] || die value-chain "$evaluatorFamily:''${chainFails#; }"
          evalArm undeclared-gen-diverges
          [ "$rc" -ne 0 ] || die undeclared-gen-diverges "expected a death, got exit 0 with '$val'"
          grep -q 'infinite recursion encountered' "$TMPDIR/err" || die undeclared-gen-diverges "death is not the infinite-recursion channel"
          endblk; fi

          if sel nullor-chain; then blk nullor-chain 8
          # FINITE PARITY EVIDENCE: `nullOr^4000 int` holding 5 serves 5 on gen and on nixpkgs, through the
          # module fold and through the called fold, one common k on every evaluator family: a length nixpkgs
          # serves and a chain holding more frames per link than nixpkgs' cannot. The serve ceilings are
          # evidence only, never gated here.
          chains="nullor-chain-gen:4000 nullor-chain-nixpkgs:4000 nullor-chain-called-gen:4000 nullor-chain-called-nixpkgs:4000"
          chainFails=""
          for cell in $chains; do
            arm=''${cell%%:*} chainK=''${cell#*:}
            evalArm "$arm"
            if [ "$rc" -ne 0 ]; then
              chainFails="$chainFails; $arm: expected exit 0 (nullOr^$chainK int holding 5), got $rc: $(grep -m1 -E 'error' "$TMPDIR/err" || true)"
            elif [ "$val" != 5 ]; then
              chainFails="$chainFails; $arm: expected value 5 at k = $chainK, got '$val'"
            fi
          done
          # FINITE PARITY EVIDENCE: the same chain holding "s", and holding the conflict 5, 5, 6, is refused CATCHABLY
          # (`tryEval` reads false) on gen and on nixpkgs, one common k inside nixpkgs' catchable-refusal ceiling on
          # every family. A chain charging an extra frame per link under the refusal aborts here instead (exit
          # non-zero, max-call-depth).
          refuseCells="nullor-chain-refuse-gen:4000 nullor-chain-refuse-nixpkgs:4000
            nullor-chain-conflict-gen:4000 nullor-chain-conflict-nixpkgs:4000"
          for cell in $refuseCells; do
            arm=''${cell%%:*} chainK=''${cell#*:}
            evalArm "$arm"
            if [ "$rc" -ne 0 ]; then
              chainFails="$chainFails; $arm: expected exit 0 (nullOr^$chainK int refusing catchably), got $rc: $(grep -m1 -E 'error' "$TMPDIR/err" || true)"
            elif [ "$val" != false ]; then
              chainFails="$chainFails; $arm: expected value false at k = $chainK, got '$val'"
            fi
          done
          chainK=""
          [ -z "$chainFails" ] || die nullor-chain "$evaluatorFamily:''${chainFails#; }"
          endblk; fi

          if sel either-chain; then blk either-chain 6
          # PER-HOP FRAME EVIDENCE: the left-nested union chain L(100) holding 5 serves 5, and holding "s" or the
          # conflict 5, 5, 6 is refused catchably, under a max-call-depth set per evaluator family and per side. The
          # gen depth admits gen's own landed chain (2 frames per hop on every family, at its measured intercept) and
          # refuses one more frame per hop on any path, so a slope rise to nixpkgs' 3 on Determinate reds too; the
          # nixpkgs depth admits nixpkgs' own chain, the evidence that k is one nixpkgs serves at that bound. The two sides take
          # separate depths because on Determinate gen's chain spends a frame per hop fewer than nixpkgs'. A chain
          # over its depth aborts (exit non-zero, max-call-depth). At k = 100 gen's chain needs 221, 231 and 219 on Nix,
          # Determinate and Lix, and with one frame more per hop on any path needs at least 306, 311 and 307 (on
          # Determinate, 319 for the conflict with the leaf's `loc` selected per link); nixpkgs' needs 211, 320 and 211.
          chainK=100
          case $evaluatorFamily in
            Determinate) genDepth=250 npDepth=340 ;;
            Lix) genDepth=240 npDepth=240 ;;
            *) genDepth=240 npDepth=240 ;;
          esac
          chainFails=""
          for cell in either-chain-serve:5 either-chain-refuse:false either-chain-conflict:false; do
            for side in gen nixpkgs; do
              arm=''${cell%%:*}-$side want=''${cell#*:}
              if [ "$side" = gen ]; then maxCallDepth=$genDepth; else maxCallDepth=$npDepth; fi
              evalArm "$arm"
              if [ "$rc" -ne 0 ]; then
                chainFails="$chainFails; $arm: expected exit 0 at max-call-depth $maxCallDepth (L($chainK) reading $want), got $rc: $(grep -m1 -oE 'max-call-depth exceeded|error: .+' "$TMPDIR/err" || true)"
              elif [ "$val" != "$want" ]; then
                chainFails="$chainFails; $arm: expected value $want at k = $chainK, got '$val'"
              fi
            done
          done
          maxCallDepth="" chainK=""
          [ -z "$chainFails" ] || die either-chain "$evaluatorFamily:''${chainFails#; }"
          endblk; fi

          if sel union-choice; then blk union-choice 25
          # ONE CHOICE PER POSITION. A union that asks its member union again, or folds it as a union, repeats that
          # member's whole walk at every layer, so calls grow with the square or cube of the depth. Each interval's
          # increments must be the one before's, layer for layer, on calls, thunks, bytes and primops, and the last
          # interval's no larger (type construction shares a walk there).
          for arm in union-choice-left union-choice-right union-choice-oneof union-choice-left-several union-choice-right-several; do
            prev=0 first=""
            for chainK in 4 8 16 32 64; do
              statsOf "$arm"
              [ "$val" = 5 ] || die "$arm" "expected 5 at $chainK layers, got '$val'"
              if [ "$prev" -ne 0 ]; then
                step=$((chainK - prev))
                read -r d1 d2 d3 d4 <<< "$((calls - pc)) $((thunks - pt)) $((bytes - pb)) $((primops - pp))"
                if [ -z "$first" ]; then
                  first="$((d1 / step)) $((d2 / step)) $((d3 / step)) $((d4 / step))"
                  read -r f1 f2 f3 f4 <<< "$first"
                fi
                if [ "$chainK" -lt 64 ]; then
                  [ "$d1 $d2 $d3 $d4" = "$((f1 * step)) $((f2 * step)) $((f3 * step)) $((f4 * step))" ] ||
                    die "$arm" "a layer's cost moves with depth: calls/thunks/bytes/primops over $prev..$chainK are $d1/$d2/$d3/$d4, expected $step times $first"
                else
                  [ "$d1" -le "$((f1 * step))" ] && [ "$d2" -le "$((f2 * step))" ] && [ "$d3" -le "$((f3 * step))" ] && [ "$d4" -le "$((f4 * step))" ] ||
                    die "$arm" "a layer's cost grows with depth: calls/thunks/bytes/primops over $prev..$chainK are $d1/$d2/$d3/$d4, above $step times $first"
                fi
              fi
              prev=$chainK pc=$calls pt=$thunks pb=$bytes pp=$primops
            done
            echo "$arm: calls/thunks/bytes/primops per layer $first"
          done
          chainK=""
          endblk; fi

          if sel freeform-question; then blk freeform-question 6
          # ONE QUESTION FOR A FREEFORM TYPE. Every instance of a submodule asks whether its freeform type nests or owes a
          # judgement. A walk that asks a `oneOf`'s rest again at every member makes an instance's cost grow with the
          # square of the members: the thunks four members add to an instance must be the same from 4 to 8 as from 8 to 12.
          for members in 4 8 12; do
            for chainK in 8 24; do
              statsOf "freeform-question-$members"
              [ "$val" = "$chainK" ] || die "freeform-question-$members" "expected $chainK instances, got '$val'"
              [ "$chainK" = 8 ] && pt=$thunks pc=$calls
            done
            declare "ft$members=$(((thunks - pt) / 16))" "fc$members=$(((calls - pc) / 16))"
          done
          chainK=""
          echo "freeform-question: thunks per instance $ft4 / $ft8 / $ft12, calls $fc4 / $fc8 / $fc12 at 4 / 8 / 12 members"
          [ $((ft12 - ft8)) -eq $((ft8 - ft4)) ] && [ $((fc12 - fc8)) -eq $((fc8 - fc4)) ] ||
            die freeform-question "an instance's cost is not linear in the members: thunks $ft4 / $ft8 / $ft12, calls $fc4 / $fc8 / $fc12"
          endblk; fi

          if sel nullor-tail; then blk nullor-tail 2
          # REFUSAL-TAIL EVIDENCE: `nullOr^100 int` with its leaf pre-forced holding "s" is refused catchably, and holding
          # 5 serves 5, under one max-call-depth per evaluator family. The leaf's refusal is decided by `verify`'s
          # `null` test and its text carried unbuilt up the carrying chain to the option's step, which throws it there
          # (`mergeDefsCarrying`), so the refusal spends over its serve what nixpkgs' spends over nixpkgs' serve: 4, 5
          # and 3 frames on Nix, Determinate and Lix, the serve needing 208, 211 and 208. At k = 100 the refuse cell
          # needs 212, 216 and 211; with the text built at the leaf (a string `verify`), 213, 217 and 212.
          chainK=100
          case $evaluatorFamily in
            Determinate) maxCallDepth=216 ;;
            Lix) maxCallDepth=211 ;;
            *) maxCallDepth=212 ;;
          esac
          chainFails=""
          for cell in nullor-tail-refuse-gen:false nullor-tail-serve-gen:5; do
            arm=''${cell%%:*} want=''${cell#*:}
            evalArm "$arm"
            if [ "$rc" -ne 0 ]; then
              chainFails="$chainFails; $arm: expected exit 0 at max-call-depth $maxCallDepth (nullOr^$chainK int reading $want), got $rc: $(grep -m1 -oE 'max-call-depth exceeded|error: .+' "$TMPDIR/err" || true)"
            elif [ "$val" != "$want" ]; then
              chainFails="$chainFails; $arm: expected value $want at k = $chainK, got '$val'"
            fi
          done
          maxCallDepth="" chainK=""
          [ -z "$chainFails" ] || die nullor-tail "$evaluatorFamily:''${chainFails#; }"
          endblk; fi

          if sel nullor-first-force; then blk nullor-first-force 2
          # THE LEAF'S FIRST FORCE (den-hoag-t93en a-L, Q2): `nullOr^100 int` with `int` first demanded at the chain's
          # bottom (not pre-forced) serves 5, and holding "s" is refused catchably, each under a max-call-depth set per
          # evaluator family at the least depth gen's chain needs today. Serve: 207, 213 and 207 on Nix, Determinate and
          # Lix; refuse: 211, 218 and 210. The vocabulary writes out the import door's two steps and the export's
          # `defineEmbedded`, and gen-types its primitive's record, so on Nix and Lix the first force costs one frame
          # under the pre-forced serve, nixpkgs' own relation. On Determinate it costs two more (the import's fold
          # decision under `restamp` binds there): an open remainder, the pin a no-rise pin at the reached figure. Before
          # this the chain needed 208, 215 and 209 to serve and 212, 220 and 212 to refuse; with forcing inclusion alone
          # 211, 217 and 211, and 215, 222 and 214; on its base, 210, 218 and 211, and 214, 223 and 214.
          chainK=100
          case $evaluatorFamily in
            Determinate) serveDepth=213 refuseDepth=218 ;;
            Lix) serveDepth=207 refuseDepth=210 ;;
            *) serveDepth=207 refuseDepth=211 ;;
          esac
          chainFails=""
          for cell in nullor-first-force-serve-gen:5:$serveDepth nullor-first-force-refuse-gen:false:$refuseDepth; do
            arm=''${cell%%:*} rest=''${cell#*:}
            want=''${rest%%:*} maxCallDepth=''${rest#*:}
            evalArm "$arm"
            if [ "$rc" -ne 0 ]; then
              chainFails="$chainFails; $arm: expected exit 0 at max-call-depth $maxCallDepth (nullOr^$chainK int reading $want), got $rc: $(grep -m1 -oE 'max-call-depth exceeded|error: .+' "$TMPDIR/err" || true)"
            elif [ "$val" != "$want" ]; then
              chainFails="$chainFails; $arm: expected value $want at k = $chainK, got '$val'"
            fi
          done
          maxCallDepth="" chainK=""
          [ -z "$chainFails" ] || die nullor-first-force "$evaluatorFamily:''${chainFails#; }"
          endblk; fi

          if sel engine-option-names; then blk engine-option-names 14
          # The engine's option names cost no evaluation; its control, the same names
          # read off `getSubOptions`, evaluates, and both print one record.
          names='{ freeformSubmodule = [ "_freeformOptions" "_module" ]; submodule = [ "_module" ]; }'
          evalArm engine-option-names
          [ "$rc" -eq 0 ] || die engine-option-names "expected exit 0, got $rc"
          [ "$val" = "$names" ] || die engine-option-names "expected $names, got '$val'"
          n=$(traced)
          [ "$n" = "0" ] || die engine-option-names "expected 0 evaluations, the spy counted $n"
          evalArm engine-option-names-control
          [ "$rc" -eq 0 ] || die engine-option-names-control "expected exit 0, got $rc"
          [ "$val" = "$names" ] || die engine-option-names-control "expected $names, got '$val'"
          n=$(traced)
          [ "$n" -ge 1 ] || die engine-option-names-control "the spy's control expected an evaluation, counted $n"
          # ONE gen-scope evaluation per `evalModuleTree`, however many nested
          # trees its value holds. The spy counts `scope.eval` calls; its live control reads 2.
          for arm in one-eval-flat one-eval-sub-one one-eval-attrs-two one-eval-list-two one-eval-sub-empty one-eval-deep one-eval-np-attrs; do
            evalArm "$arm"
            [ "$rc" -eq 0 ] || die "$arm" "expected exit 0, got $rc"
            n=$(traced)
            [ "$n" = "1" ] || die "$arm" "expected 1 evaluation, the spy counted $n"
          done
          # An evaluation's own type's empty value is its on-demand `type` child,
          # a node of that evaluation: 1, read off one evaluation (the bridge's root would count 2).
          evalArm one-eval-own-type
          [ "$rc" -eq 0 ] || die one-eval-own-type "expected exit 0, got $rc"
          [ "$val" = "1" ] || die one-eval-own-type "expected value 1, got '$val'"
          n=$(traced)
          [ "$n" = "1" ] || die one-eval-own-type "expected 1 evaluation, the spy counted $n"
          # One `verify` copy of a nesting container declared twice reads 1 and serves.
          evalArm one-eval-verify-shared
          [ "$rc" -eq 0 ] || die one-eval-verify-shared "expected exit 0, got $rc"
          [ "$val" = "1" ] || die one-eval-verify-shared "expected value 1, got '$val'"
          n=$(traced)
          [ "$n" = "1" ] || die one-eval-verify-shared "expected 1 evaluation, the spy counted $n"
          # An extension whose base is not read evaluates the extension alone: 1, where reading the base
          # too counts both (its control, 2).
          evalArm one-eval-extend-only
          [ "$rc" -eq 0 ] || die one-eval-extend-only "expected exit 0, got $rc"
          [ "$val" = "7" ] || die one-eval-extend-only "expected value 7, got '$val'"
          n=$(traced)
          [ "$n" = "1" ] || die one-eval-extend-only "expected 1 evaluation, the spy counted $n"
          evalArm one-eval-extend-control
          [ "$rc" -eq 0 ] || die one-eval-extend-control "expected exit 0, got $rc"
          [ "$val" = "8" ] || die one-eval-extend-control "expected value 8, got '$val'"
          n=$(traced)
          [ "$n" = "2" ] || die one-eval-extend-control "the spy's control expected 2 evaluations, counted $n"
          evalArm one-eval-control-two-roots
          [ "$rc" -eq 0 ] || die one-eval-control-two-roots "expected exit 0, got $rc"
          [ "$val" = "3" ] || die one-eval-control-two-roots "expected value 3, got '$val'"
          n=$(traced)
          [ "$n" = "2" ] || die one-eval-control-two-roots "the spy's control expected 2 evaluations, counted $n"
          endblk; fi

          if sel mt-regress; then blk mt-regress 6
          # A module deep-forcing its own `moduleType` dies on the
          # call-depth channel, on gen-merge and on nixpkgs alike.
          for arm in mt-regress-formal mt-regress-args mt-regress-depth; do
            for side in "$arm" "$arm-nixpkgs"; do
              evalArm "$side"
              [ "$rc" -ne 0 ] || die "$side" "expected a death, got exit 0 with '$val'"
              grep -Eq 'stack overflow|max-call-depth exceeded' "$TMPDIR/err" || die "$side" "death is not the call-depth channel"
            done
          done
          endblk; fi

          if sel own-check-reads; then blk own-check-reads 4
          # A `_module.check` computed from the evaluation's own `moduleType` dies on the call-depth channel,
          # on gen-merge and on nixpkgs alike.
          for arm in own-check-reads-nested own-check-reads-desc; do
            for side in "$arm" "$arm-nixpkgs"; do
              evalArm "$side"
              [ "$rc" -ne 0 ] || die "$side" "expected a death, got exit 0 with '$val'"
              grep -Eq 'stack overflow|max-call-depth exceeded' "$TMPDIR/err" || die "$side" "death is not the call-depth channel"
            done
          done
          endblk; fi

          if sel candidate-modules; then blk candidate-modules 2
          # A candidate's `result` refuses before its member's modules
          # are applied — the traced module is applied 0 times — and a selected child applies it.
          evalArm candidate-modules
          [ "$rc" -eq 0 ] || die candidate-modules "expected exit 0, got $rc"
          [ "$val" = "false" ] || die candidate-modules "expected the candidate's result to refuse, got '$val'"
          n=$(traced)
          [ "$n" = "0" ] || die candidate-modules "expected 0 applications of the candidate member's modules, counted $n"
          evalArm candidate-modules-control
          [ "$rc" -eq 0 ] || die candidate-modules-control "expected exit 0, got $rc"
          [ "$val" = "1" ] || die candidate-modules-control "expected value 1, got '$val'"
          n=$(traced)
          [ "$n" -ge 1 ] || die candidate-modules-control "expected the selected child to apply the module, counted $n"
          endblk; fi

          if sel phrase-cycle; then blk phrase-cycle 5
          # A cycle closed through a foreign record's
          # `description` dies in the infinite-recursion channel (the argued exception), and the same
          # shapes over an acyclic foreign member answer nixpkgs' phrase.
          for arm in phrase-cycle-gen-through-foreign phrase-cycle-foreign-under-gen phrase-cycle-stated-from-base; do
            evalArm "$arm"
            [ "$rc" -ne 0 ] || die "$arm" "expected a death, got exit 0 with '$val'"
            grep -q 'infinite recursion encountered' "$TMPDIR/err" || die "$arm" "death is not the infinite-recursion channel"
          done
          evalArm phrase-cycle-stated-from-base-control
          [ "$rc" -eq 0 ] || die phrase-cycle-stated-from-base-control "expected exit 0, got $rc"
          [ "$val" = '"signed integer or list of (signed intege"' ] || die phrase-cycle-stated-from-base-control "expected the base's phrase, got '$val'"
          evalArm phrase-cycle-control
          [ "$rc" -eq 0 ] || die phrase-cycle-control "expected exit 0, got $rc"
          [ "$val" = '"null or (list of signed integer) | list of (null or string)"' ] || die phrase-cycle-control "expected nixpkgs' phrases, got '$val'"
          endblk; fi

          if sel foreign-knot; then blk foreign-knot 3
          # A foreign knot closed through a gen door dies in the infinite-recursion
          # channel at construction (the argued exception); crossed once, the same knot answers.
          for arm in foreign-knot-mkoptiontype foreign-knot-derivetype; do
            evalArm "$arm"
            [ "$rc" -ne 0 ] || die "$arm" "expected a death, got exit 0 with '$val'"
            grep -q 'infinite recursion encountered' "$TMPDIR/err" || die "$arm" "death is not the infinite-recursion channel"
          done
          evalArm foreign-knot-crossed-once
          [ "$rc" -eq 0 ] || die foreign-knot-crossed-once "expected exit 0, got $rc"
          [ "$val" = '[ 1 [ 2 ] ]' ] || die foreign-knot-crossed-once "expected [ 1 [ 2 ] ], got '$val'"
          endblk; fi

          if sel name-keyset; then blk name-keyset 2
          # A submodule module whose `_module.args` key set reads `name` dies in the
          # infinite-recursion channel, as nixpkgs' `submoduleWith` does; a value reading it answers.
          evalArm name-keyset-reads-name
          [ "$rc" -ne 0 ] || die name-keyset-reads-name "expected a death, got exit 0 with '$val'"
          grep -q 'infinite recursion encountered' "$TMPDIR/err" || die name-keyset-reads-name "death is not the infinite-recursion channel"
          evalArm name-keyset-control
          [ "$rc" -eq 0 ] || die name-keyset-control "expected exit 0, got $rc"
          [ "$val" = '"x:x"' ] || die name-keyset-control "expected value \"x:x\", got '$val'"
          endblk; fi

          if sel cyclic-derive; then blk cyclic-derive 3
          # A type that is its own derivation dies at construction in the
          # infinite-recursion channel, and an unguarded cycle's out-of-domain check in the call-depth
          # channel (the argued exceptions); a guarded cycle through a derivation answers.
          evalArm cyclic-derive-self
          [ "$rc" -ne 0 ] || die cyclic-derive-self "expected a death, got exit 0 with '$val'"
          grep -q 'infinite recursion encountered' "$TMPDIR/err" || die cyclic-derive-self "death is not the infinite-recursion channel"
          evalArm cyclic-unguarded
          [ "$rc" -ne 0 ] || die cyclic-unguarded "expected a death, got exit 0 with '$val'"
          grep -q 'max-call-depth exceeded' "$TMPDIR/err" || die cyclic-unguarded "death is not the call-depth channel"
          evalArm cyclic-guarded-control
          [ "$rc" -eq 0 ] || die cyclic-guarded-control "expected exit 0, got $rc"
          [ "$val" = '[ true false ]' ] || die cyclic-guarded-control "expected [ true false ], got '$val'"
          endblk; fi

          # setBytesOf <arm>: as callsOf, leaving the process's own sets.bytes in `bytes`.
          setBytesOf() {
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            rm -f "$TMPDIR/stats"
            evalArm "$1"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die "$1" "expected exit 0, got $rc"
            bytes=$(tr -d ' \n' < "$TMPDIR/stats" | grep -o '"sets":{[^}]*}' | grep -o '"bytes":[0-9]*' | cut -d: -f2 || true)
            [ -n "$bytes" ] || die "$1" "the evaluator wrote no sets.bytes to $TMPDIR/stats: cannot measure"
          }

          if sel key-walk-wide; then blk key-walk-wide 3
          # An over-approximately keyed position's walk is linear in its definitions:
          # one position of n definitions, each with its own key, at n = 100, 400, 1600. Linear growth
          # makes the second difference in function calls 4x the first; it must stay under 5x. A
          # per-key scan of the definitions read 13.9x (547500 then 7590000 calls on Nix 2.34.8).
          for n in 100 400 1600; do
            callsOf "key-walk-wide-$n"
            [ "$val" = "$n" ] || die "key-walk-wide-$n" "expected value $n, got '$val'"
            eval "kw$n=$calls"
          done
          [ $((kw1600 - kw400)) -lt $((5 * (kw400 - kw100))) ] || die key-walk-wide-1600 "function calls grow faster than linear in the definitions: $kw100 / $kw400 / $kw1600"
          endblk; fi

          if sel prefix-keyed; then blk prefix-keyed 3
          # A level's lone-keyed test is linear in the unkeyed entries before its keyed one: one level
          # of n unkeyed modules and one keyed module, at n = 500, 2000, 8000. Linear growth makes the second difference
          # in list bytes 4x the first; it must stay under 5x. A lone test copying the level once per unkeyed entry
          # read 15.8x (list bytes 2133184 / 32517184 / 514053184 on Nix 2.35.4; this lone test reads
          # 129200 / 501200 / 1989200).
          for n in 500 2000 8000; do
            listBytesOf "prefix-keyed-$n"
            [ "$val" = "$((n + 1))" ] || die "prefix-keyed-$n" "expected value $((n + 1)), got '$val'"
            eval "pk$n=$bytes"
          done
          [ $((pk8000 - pk2000)) -lt $((5 * (pk2000 - pk500))) ] || die prefix-keyed-8000 "list bytes grow faster than linear in the unkeyed entries: $pk500 / $pk2000 / $pk8000"
          echo "prefix-keyed: list bytes $pk500 / $pk2000 / $pk8000 at n = 500 / 2000 / 8000"
          endblk; fi

          if sel identity-walk; then blk identity-walk 3
          # The warm identity walk is linear in the minted instances it reads: a registry of n
          # instances and one warm evaluation from its prior, at n = 100, 400, 1600. Linear growth makes the second
          # difference in set bytes 4x the first; it must stay under 5x. A walk copying its map once per entry grows
          # faster on every evaluator.
          for n in 100 400 1600; do
            setBytesOf "identity-walk-$n"
            [ "$val" = "\"warm-$n\"" ] || die "identity-walk-$n" "expected value \"warm-$n\", got '$val'"
            eval "iw$n=$bytes"
          done
          [ $((iw1600 - iw400)) -lt $((5 * (iw400 - iw100))) ] || die identity-walk-1600 "set bytes grow faster than linear in the minted instances: $iw100 / $iw400 / $iw1600"
          echo "identity-walk: set bytes $iw100 / $iw400 / $iw1600 at n = 100 / 400 / 1600"
          endblk; fi

          if sel identity-walk-list; then blk identity-walk-list 4
          # The warm identity walk's list limb allocates the same set bytes for every instance it reads: a `listOf`
          # registry of n instances and one warm evaluation from its prior, at n = 100, 200, 400, 800. The walk answers
          # entries as a list and builds the map once, so the three marginals per instance are equal. A walk folding
          # its map with `//` copies it per entry and reads 5328 / 5944 / 7144 (4744 ×3 here, on Nix 2.36.0).
          for n in 100 200 400 800; do
            setBytesOf "identity-walk-list-$n"
            [ "$val" = "\"warm-$n\"" ] || die "identity-walk-list-$n" "expected value \"warm-$n\", got '$val'"
            eval "iwl$n=$bytes"
          done
          [ $((2 * (iwl200 - iwl100))) = $((iwl400 - iwl200)) ] && [ $((2 * (iwl400 - iwl200))) = $((iwl800 - iwl400)) ] \
            || die identity-walk-list-800 "set bytes per instance are not constant in the list limb: $iwl100 / $iwl200 / $iwl400 / $iwl800"
          echo "identity-walk-list: $(((iwl800 - iwl400) / 400)) set bytes per instance ($iwl100 / $iwl200 / $iwl400 / $iwl800 at n = 100 / 200 / 400 / 800)"
          endblk; fi

          if sel identity-chain-cost; then blk identity-chain-cost 2
          # ADR-0032: a warm chain's cost, as thunks per step between k = 1 and 4 links over 400 minted instances,
          # each link started from the one before it. A link's map is walked once, in the evaluation that owns it,
          # and read by the next link as its prior; a link re-walking its prior reads 7475 (Nix 2.36.0). The bound is
          # the landed figure, in THUNKS; an optimization lowers it in the same change.
          thunksOf identity-chain-cost-1
          [ "$val" = '"warm-1"' ] || die identity-chain-cost-1 "expected value \"warm-1\", got '$val'"
          t1=$thunks
          thunksOf identity-chain-cost-4
          [ "$val" = '"warm,warm,warm,warm-4"' ] || die identity-chain-cost-4 "expected value \"warm,warm,warm,warm-4\", got '$val'"
          per=$(((thunks - t1) / 3))
          [ "$per" -le "4138" ] || die identity-chain-cost-4 "a warm chain costs $per thunks per step, over its bound 4138"
          echo "identity-chain-cost: $per thunks per step (bound 4138)"
          endblk; fi

          if sel met-cost; then blk met-cost 8
          # ADR-0032: the cost of a met record, as thunks per option between n = 100 and
          # 200, n options each declared twice and defined. The bounds are the landed figures, in THUNKS: they
          # read the same on Nix, Determinate and Lix, while allocated bytes move with the loading route. An
          # optimization lowers its bound in the same change. This row was above its nixpkgs reference at the
          # anchor, so under ADR-0032 a rise is authorized only after a minimality attempt, and is re-anchored
          # in the landing commit that makes it. Re-anchored -1 / -2 / +1 / +1: the meet reading a gen
          # copy's replaced `verify` once on the merged value (ADR-0039's converse), after its minimality attempt,
          # with the replaced-`verify` stamp tested by comparison, which allocates nothing. Lowered
          # each by 2: a level's key grouping binds a pushed definition's fields as formals. Lowered
          # s3 by 1: a held record's operands are kept without a filter. Lowered box by 28: a
          # property-free definition list is folded without the passes, and a container root over a leaf chain
          # is not walked. Lowered s2 and s3 by 10: a met record over a foreign join lays no
          # mint fields. Lowered box by 3: a type's export allocates nothing it does not decide,
          # and by 2 more: the empty values a constructor states are bound once.
          # Lowered s2 by 4: one value compares a module-set record without its
          # own evaluation's outputs. Lowered s3 by 6: a door's closure asks the caller's check
          # before membership, so an accepted value forces no base merge.
          for bound in val:347 box:693 s2:865 s3:456; do
            mode=''${bound%%:*} max=''${bound#*:}
            thunksOf "met-cost-$mode-100"
            [ "$val" = "100" ] || die "met-cost-$mode-100" "expected value 100, got '$val'"
            t100=$thunks
            thunksOf "met-cost-$mode-200"
            [ "$val" = "200" ] || die "met-cost-$mode-200" "expected value 200, got '$val'"
            per=$(((thunks - t100) / 100))
            [ "$per" -le "$max" ] || die "met-cost-$mode-200" "a met record ($mode) costs $per thunks per option, over its bound $max; ADR-0032: this row is above its reference, so a rise is authorized only after a minimality attempt, re-anchored in the landing commit"
            echo "met-cost $mode: $per thunks per option (bound $max)"
          done
          endblk; fi

          if sel witnessed-fold-cost; then blk witnessed-fold-cost 12
          # ADR-0032: the cost of a fold the engine guards by comparing a record's `admits` and fold slots with its
          # completion's, as thunks per option between n = 100 and 200, n options each declared once and defined
          # inside the type: the declared option's fold, an element's, a partial container's element and a
          # door-imported type. The bounds are the landed figures, in THUNKS (they read the same on Nix, Determinate
          # and Lix); an optimization lowers its bound in the same change.
          for bound in decl-attrs:56 decl-deferredModule:50 decl-optionType:57 attrsOf-attrs:84 partialAttrsOf-attrs:89 door-shared:50; do
            shape=''${bound%%:*} max=''${bound#*:}
            thunksOf "witnessed-fold-cost-$shape-100"
            [ "$val" = "100" ] || die "witnessed-fold-cost-$shape-100" "expected value 100, got '$val'"
            t100=$thunks
            thunksOf "witnessed-fold-cost-$shape-200"
            [ "$val" = "200" ] || die "witnessed-fold-cost-$shape-200" "expected value 200, got '$val'"
            per=$(((thunks - t100) / 100))
            [ "$per" -le "$max" ] || die "witnessed-fold-cost-$shape-200" "a witnessed fold ($shape) costs $per thunks per option, over its bound $max"
            echo "witnessed-fold-cost $shape: $per thunks per option (bound $max)"
          done
          endblk; fi

          if sel collection-join-cost; then blk collection-join-cost 4
          # ADR-0032: what a collection its entries can read (`types.collectionOf`) adds to a declaration joined through
          # containers, gen's `k` deep around one and nixpkgs' around the other, as thunks over the same program with a
          # plain `attrsOf`, at 5 and at 10 containers. The element pair is met once at each level: met a second time
          # (`elementRelIn`, lib/types.nix) the work doubles with every level, and 10 deep the form costs 70 times the
          # plain program. The bounds are the landed figures, in THUNKS; an optimization lowers them in the same change.
          for bound in shallow:1494 deep:-6; do
            at=''${bound%%:*} max=''${bound#*:} infix=""
            [ "$at" = deep ] || infix="$at-"
            thunksOf "collection-join-cost-''${infix}plain"
            [ "$val" = "14" ] || die "collection-join-cost-''${infix}plain" "expected value 14, got '$val'"
            plain=$thunks
            thunksOf "collection-join-cost-''${infix}form"
            [ "$val" = "14" ] || die "collection-join-cost-''${infix}form" "expected value 14, got '$val'"
            over=$((thunks - plain))
            [ "$over" -le "$max" ] || die "collection-join-cost-''${infix}form" "a joined collection ($at) costs $over thunks over the plain container's $plain, over its bound $max"
            echo "collection-join-cost $at: $over thunks over the plain container's $plain (bound $max)"
          done
          endblk; fi

          if sel spine-cost; then blk spine-cost 2
          # ADR-0032: the spine's cost over a chain of `listOf` over a submodule, as the thunks to read
          # its module set at depth 30 over depth 1. A gen container answers its own `getSubModules = null` once the rest
          # of its chain bottoms out, and for a container stating none of its own that field is its own walk of the rest,
          # so the cost is quadratic in the depth and bounded by the walk's fuel (32). The bound is the landed figure, in
          # THUNKS; an optimization lowers it in the same change, and a rise needs an owner reading.
          # Lowered by 87: a type's export allocates nothing it does not decide, and by 58 more: the empty values a
          # constructor states are bound once.
          thunksOf spine-cost-1
          [ "$val" = "1" ] || die spine-cost-1 "expected value 1, got '$val'"
          t1=$thunks
          thunksOf spine-cost-30
          [ "$val" = "1" ] || die spine-cost-30 "expected value 1, got '$val'"
          per=$((thunks - t1))
          [ "$per" -le "4321" ] || die spine-cost-30 "the spine costs $per thunks from depth 1 to 30, over its bound 4321"
          echo "spine-cost: $per thunks from depth 1 to 30 (bound 4321)"
          endblk; fi

          if sel import-chain-cost; then blk import-chain-cost 6
          # ADR-0032: a stock option type stating no `verify`, imported through the published `mkOptionType` at
          # every level of a chain, as thunks per level between n = 8 and 16. Each import's `rebuildClosed.below` reads the
          # verdicts the import below it carries (`rebuildClosed.keep`), so its two walks add a constant per
          # level; walked afresh at every import they read +61 / +147 / +153 thunks per level here on deep / union /
          # hit, and grow with the depth. The rest of the deep and union figures is not flat: the published import's
          # own re-home still re-walks the foreign suffix per level. The bounds are the landed figures, in THUNKS: they
          # read the same on Nix, Determinate and Lix. An optimization lowers them in the same change.
          for bound in deep:415:1 union:823:1 hit:98:0; do
            shape=''${bound%%:*} rest=''${bound#*:}
            max=''${rest%%:*} want=''${rest#*:}
            thunksOf "import-chain-cost-$shape-8"
            [ "$val" = "$want" ] || die "import-chain-cost-$shape-8" "expected value $want, got '$val'"
            t8=$thunks
            thunksOf "import-chain-cost-$shape-16"
            [ "$val" = "$want" ] || die "import-chain-cost-$shape-16" "expected value $want, got '$val'"
            per=$(((thunks - t8) / 8))
            [ "$per" -le "$max" ] || die "import-chain-cost-$shape-16" "a stock import per level ($shape) costs $per thunks, over its bound $max; ADR-0032: a rise is authorized only after a minimality attempt, re-anchored in the landing commit"
            echo "import-chain-cost $shape: $per thunks per level (bound $max; $t8 at n = 8, $thunks at n = 16)"
          done
          endblk; fi

          if sel foreign-chain-cost; then blk foreign-chain-cost 8
          cells_native=$cells
          cells=${./tests-process-foreign-chain.nix}
          for shape in chain-options chain-elements; do
            case "$shape" in
              chain-options) limit=1287 ;;
              chain-elements) limit=869 ;;
            esac
            prev=0
            for chainK in 4 16 64 256; do
              statsOf "$shape"
              [ "$val" = "$chainK" ] || die "$shape" "expected $chainK, got $val"
              if [ "$prev" -gt 0 ]; then
                step=$((thunks - last))
                echo "foreign-chain-cost $shape $prev to $chainK: $step thunks"
                (( step > 0 && step <= limit * (chainK - prev) )) ||
                  die "$shape" "expected a positive increment of at most $limit thunks per item"
              fi
              prev=$chainK last=$thunks
            done
          done
          chainK=""
          cells=$cells_native
          endblk; fi

          if sel foreign-share-cost; then blk foreign-share-cost 8
          # At depth 8 the first option uses a sole leaf. Adding the second
          # switches to the indexed family. Bound that transition separately
          # from both indexed steps and their sum (den-hoag-oe69e).
          # Rewalking a foreign suffix loses parent FACTS. Replacing the
          # walk with canNest can save thunks but raises primitive calls.
          for shape in U1 U2; do
            case "$shape" in
              U1) oneMax=9849 twoMax=15831 switchMax=5982 stepMax=5920 pairMax=11840 primMax=3102 ;;
              U2) oneMax=9928 twoMax=15872 switchMax=5944 stepMax=5882 pairMax=11764 primMax=2928 ;;
            esac
            for n in 1 2 3 4; do
              cell=foreign-share-cost-$shape-$n
              statsOf "$cell"
              [ "$val" = "$((7*n))" ] || die "$cell" "expected $((7*n)), got '$val'"
              case "$n" in
                1) t1=$thunks ;;
                2) t2=$thunks p2=$primops ;;
                3) t3=$thunks p3=$primops ;;
                4) t4=$thunks p4=$primops ;;
              esac
            done
            echo "foreign-share-cost $shape: $t1 / $t2 / $t3 / $t4 thunks, sole-to-indexed $((t2-t1)), indexed $((t3-t2)) + $((t4-t3)), primops $((p3-p2)) + $((p4-p3))"
            (( t1 > 0 && t1 <= oneMax && t2 <= twoMax )) || die "$shape" "absolute bounds $oneMax / $twoMax"
            (( t2 > t1 && t2-t1 <= switchMax )) || die "$shape" "sole-to-indexed transition exceeds $switchMax thunks"
            (( t3 > t2 && t3-t2 <= stepMax && t4 > t3 && t4-t3 <= stepMax && t4-t2 <= pairMax )) ||
              die "$shape" "indexed steps exceed $stepMax thunks each or $pairMax together: check parent FACTS sharing"
            (( p3 > p2 && p3-p2 <= primMax && p4 > p3 && p4-p3 <= primMax )) ||
              die "$shape" "indexed step exceeds $primMax primops: check parent FACTS sharing"
          done
          endblk; fi

          if sel staged-cost; then blk staged-cost 2
          # ADR-0032: the staged declaration passes' cost, as the thunks a rename's alias adds over
          # the same option defined directly. The passes are tried once at a constant depth and an earlier pass is
          # built only when a later pass reads it, so the cost does not grow with that depth: a pass that forced the
          # pass below it would add a constant per pass, nearly three times this bound at the landed depth. The bound
          # is the landed figure under the evaluator reading highest (Lix), in THUNKS; an optimization lowers it in the
          # same change.
          thunksOf staged-cost-plain
          [ "$val" = "3" ] || die staged-cost-plain "expected value 3, got '$val'"
          t0=$thunks
          thunksOf staged-cost-rename
          [ "$val" = "3" ] || die staged-cost-rename "expected value 3, got '$val'"
          per=$((thunks - t0))
          [ "$per" -le "1406" ] || die staged-cost-rename "a rename adds $per thunks over a direct definition, over its bound 1406; ADR-0032: a rise is authorized only after a minimality attempt, re-anchored in the landing commit"
          echo "staged-cost: $per thunks for a rename over a direct definition (bound 1406)"
          endblk; fi

          if sel closure-walk; then blk closure-walk 4
          # ADR-0032: one closure decision per collection environment. A
          # later walk of the guard's environment re-applies along the guard's decision, so `moduleLevels` and
          # `moduleClosureWith` run fewer times than one full walk per stratum (12 / 12 / 6 and 4 / 5 / 3 before the
          # shared decision). The bounds are the landed figures, as calls by name (NIX_COUNT_CALLS), the most-called
          # curried lambda of each name; a stats file without them is a broken instrument.
          walkCallsOf() {
            export NIX_COUNT_CALLS=1
            callsOf "$1"
            unset NIX_COUNT_CALLS
            walks=$(python3 -c 'import json, sys
          f = json.load(open(sys.argv[1])).get("functions")
          if f is None: sys.exit(2)
          c = lambda n: max([x["count"] for x in f if x.get("name") == n] or [-1])
          print(c("moduleLevels"), c("moduleClosureWith"))' "$TMPDIR/stats") || die "$1" "the evaluator wrote no per-function counts to $TMPDIR/stats: cannot measure"
            read -r levels closures <<< "$walks"
            { [ "$levels" -ge 1 ] && [ "$closures" -ge 1 ]; } || die "$1" "no moduleLevels or moduleClosureWith call was counted ($walks): cannot measure"
          }
          for bound in rootStaged:3:1 nestedStaged:9:4 nestedPlain:3:2; do
            cell=''${bound%%:*} rest=''${bound#*:}
            maxLevels=''${rest%%:*} maxClosures=''${rest#*:}
            walkCallsOf "closure-walk-$cell"
            [ "$levels" -le "$maxLevels" ] || die "closure-walk-$cell" "moduleLevels ran $levels times, over its bound $maxLevels: a later walk of one environment re-decides its closure"
            [ "$closures" -le "$maxClosures" ] || die "closure-walk-$cell" "moduleClosureWith ran $closures times, over its bound $maxClosures"
            echo "closure-walk $cell: moduleLevels $levels (bound $maxLevels), moduleClosureWith $closures (bound $maxClosures)"
          done
          # A removal that appears at pass >= 1 is walked by every pass it reaches, never shared past: the spy it names
          # is applied at least as often as base applies it (903), where a pass sharing the guard's removal-free
          # decision applies it 303 times. The value stratum's read recurses on every arm.
          evalArm closure-removal-shift
          [ "$rc" -ne 0 ] || die closure-removal-shift "expected a death, got exit 0 with '$val'"
          grep -q 'infinite recursion encountered' "$TMPDIR/err" || die closure-removal-shift "death is not the infinite-recursion channel"
          n=$(traced)
          [ "$n" -ge 903 ] || die closure-removal-shift "the removed spy was applied $n times, under 903: a pass shared a decision past a removal"
          endblk; fi

          if sel empty-read-cost; then blk empty-read-cost 2
          # ADR-0032: a discharged read of a declared option's key, as thunks per key between n = 100
          # and 400: each read asks the evaluation's accessor whether the root rebuilds the record (`evAt`'s container
          # half), and asking it allocates no thunk, so a call argument or a binding that selects the group's type on
          # that path reds it by one thunk per key. The bound is the landed figure, in THUNKS: it reads the same on Nix,
          # Determinate and Lix. An optimization lowers it in the same change.
          max=181
          thunksOf empty-read-cost-100
          [ "$val" = "100" ] || die empty-read-cost-100 "expected value 100, got '$val'"
          t100=$thunks
          thunksOf empty-read-cost-400
          [ "$val" = "400" ] || die empty-read-cost-400 "expected value 400, got '$val'"
          per=$(((thunks - t100) / 300))
          [ "$per" -le "$max" ] || die empty-read-cost-400 "a discharged read of a declared option's key costs $per thunks, over its bound $max; ADR-0032: a rise is authorized only after a minimality attempt, re-anchored in the landing commit"
          echo "empty-read-cost: $per thunks per key (bound $max; $t100 at n = 100, $thunks at n = 400)"
          endblk; fi

          if sel decl-sites-cost; then blk decl-sites-cost 4
          # ADR-0032: a leaf's served declaring sites, as calls and thunks per option between n = 100 and 400, at depth 2
          # and 12. The served tree descends the declaring-sites trie with the key (`serveOptions`), so a leaf's sites are
          # its node's and the cost per option is flat in depth: the bound on the growth from depth 2 to 12 is 0. A leaf
          # walking the trie from its root (gen-merge f154f4e9) grows by 3 calls and 2 thunks per step, +30 calls and +20
          # thunks per option at depth 12 on Nix.
          for d in d2 d12; do
            statsOf "decl-sites-cost-$d-100"
            [ "$val" = "100" ] || die "decl-sites-cost-$d-100" "expected value 100, got '$val'"
            c100=$calls t100=$thunks
            statsOf "decl-sites-cost-$d-400"
            [ "$val" = "400" ] || die "decl-sites-cost-$d-400" "expected value 400, got '$val'"
            [ "$((calls - c100))" -le "$((300 * 13))" ] && [ "$((thunks - t100))" -le "$((300 * 18))" ] ||
              die "decl-sites-cost-$d-400" "300 more declaring sites cost $((calls - c100)) calls and $((thunks - t100)) thunks, over 13 calls or 18 thunks per option"
            eval "dsc_calls_$d=$(((calls - c100) / 300)) dsc_thunks_$d=$(((thunks - t100) / 300))"
          done
          grewCalls=$((dsc_calls_d12 - dsc_calls_d2)) grewThunks=$((dsc_thunks_d12 - dsc_thunks_d2))
          [ "$grewCalls" -le 0 ] && [ "$grewThunks" -le 0 ] || die decl-sites-cost-d12-400 "a leaf's served declaring sites cost $dsc_calls_d2 calls and $dsc_thunks_d2 thunks per option at depth 2 and $dsc_calls_d12 and $dsc_thunks_d12 at depth 12: +$grewCalls calls and +$grewThunks thunks, over the bound 0; is a leaf walking the trie from its root?"
          echo "decl-sites-cost: per option $dsc_calls_d2 calls, $dsc_thunks_d2 thunks at depth 2; $dsc_calls_d12 calls, $dsc_thunks_d12 thunks at depth 12 (growth bound 0)"
          endblk; fi

          if sel sole-site-cost; then blk sole-site-cost 2
          # Unlike decl-sites-cost, a second declaring module makes this a zipped bucket.
          # Compare widths so setup cancels. The old filter cost 21 thunks per sole key.
          cells_native=$cells cells=${./tests-process-sole-site.nix}
          statsOf 100
          [ "$val" = 100 ] || die sole-site-cost "expected 100 owner sites, got '$val'"
          t100=$thunks b100=$bytes c100=$calls
          statsOf 400
          [ "$val" = 400 ] || die sole-site-cost "expected 400 owner sites, got '$val'"
          cells=$cells_native
          perSite=2104
          if [ "$fam" = lix ]; then perSite=1416; fi
          dt=$((thunks - t100)) db=$((bytes - b100)) dc=$((calls - c100))
          echo "sole-site-cost: 300 more sites cost $dt thunks, $db bytes and $dc calls"
          [ "$dt" -le $((300 * 19)) ] && [ "$db" -le $((300 * perSite)) ] && [ "$dc" -le $((300 * 23)) ] ||
            die sole-site-cost "over 19 thunks, $perSite bytes or 23 calls per sole site"
          endblk; fi

          if sel carried-demand-cost; then blk carried-demand-cost 24
          # A second read shares the type, so its exact cost excludes construction and the first force.
          cells_native=$cells cells=${./tests-process-carried-demand.nix}
          for shape in carried met join; do
            for defs in 0 1 2 4; do
              bytesOf "$defs-1-$shape"
              [ "$val" = 1 ] || die carried-demand-cost "expected one accepted read, got '$val'"
              t1=$thunks b1=$bytes
              bytesOf "$defs-2-$shape"
              [ "$val" = 2 ] || die carried-demand-cost "expected two accepted reads, got '$val'"
              dt=$((thunks - t1)) db=$((bytes - b1))
              case "$shape-$defs" in
                carried-0) wantT=9 wantB=488 lixB=264 ;;
                carried-1) wantT=10 wantB=656 lixB=368 ;;
                carried-2) wantT=13 wantB=888 lixB=504 ;;
                carried-4) wantT=17 wantB=1288 lixB=744 ;;
                met-0) wantT=6 wantB=368 lixB=192 ;;
                met-1) wantT=7 wantB=504 lixB=280 ;;
                met-2) wantT=8 wantB=672 lixB=400 ;;
                met-4) wantT=10 wantB=976 lixB=608 ;;
                join-0) wantT=7 wantB=384 lixB=192 ;;
                join-1) wantT=9 wantB=568 lixB=312 ;;
                join-2) wantT=11 wantB=784 lixB=464 ;;
                join-4) wantT=15 wantB=1184 lixB=736 ;;
              esac
              if [ "$fam" = lix ]; then wantB=$lixB; fi
              echo "carried-demand-cost: $shape $defs definitions, second read $dt thunks and $db bytes"
              [ "$dt" = "$wantT" ] && [ "$db" = "$wantB" ] ||
                die carried-demand-cost "$shape $defs definitions: expected $wantT thunks and $wantB bytes, got $dt and $db"
            done
          done
          cells=$cells_native
          endblk; fi

          if sel served-group-cost; then blk served-group-cost 2
          # The parent set replaces the relative path thunk, offsetting the served trie descent.
          # All three evaluators reach 38, tightening the R1 admission on den-hoag-6hfcj under ADR-0032.
          max=38
          thunksOf served-group-cost-100
          [ "$val" = "100" ] || die served-group-cost-100 "expected value 100, got '$val'"
          t100=$thunks
          thunksOf served-group-cost-400
          [ "$val" = "400" ] || die served-group-cost-400 "expected value 400, got '$val'"
          per=$(((thunks - t100) / 300))
          [ "$((thunks - t100))" -le "$((300 * max))" ] || die served-group-cost-400 "300 more served groups cost $((thunks - t100)) thunks, over $max per group; ADR-0032: a rise is authorized only after a minimality attempt, re-anchored in the landing commit"
          echo "served-group-cost: $per thunks per group (bound $max; $t100 at n = 100, $thunks at n = 400)"
          endblk; fi

          if sel childfold-cost; then blk childfold-cost 6
          # ADR-0032: a refined element read through the shared-loc arm (`entriesRead`, `childFold`), as thunks per key
          # pair between n = 100 and 300 pairs, at depth 1, 2 and 4: each read walks the forwarding chain to the
          # position's declared check once, so its cost per pair is linear in the depth and constant in n. The bounds are
          # the landed figures in THUNKS, per evaluator family (Lix creates more thunks per pair on its own route), so
          # a rise of one thunk per pair reds every column: a second walk per read lands 16 to 52 over them. An
          # optimization lowers them in the same change.
          case $evaluatorFamily in
            Lix) bounds="d1:977 d2:1233 d4:1745" ;;
            *) bounds="d1:919 d2:1175 d4:1687" ;;
          esac
          for bound in $bounds; do
            d=''${bound%%:*} max=''${bound#*:}
            thunksOf "childfold-cost-$d-100"
            [ "$val" = "200" ] || die "childfold-cost-$d-100" "expected value 200, got '$val'"
            t100=$thunks
            thunksOf "childfold-cost-$d-300"
            [ "$val" = "600" ] || die "childfold-cost-$d-300" "expected value 600, got '$val'"
            per=$(((thunks - t100) / 200))
            [ "$per" -le "$max" ] || die "childfold-cost-$d-300" "a refined element read through the shared-loc arm costs $per thunks per key pair at $d, over its bound $max ($evaluatorFamily); ADR-0032: a rise is authorized only after a minimality attempt, re-anchored in the landing commit"
            echo "childfold-cost $d: $per thunks per key pair (bound $max, $evaluatorFamily)"
          done
          endblk; fi

          if sel decl-share-cost; then blk decl-share-cost 4
          # ADR-0032: the closed-set declaration fold, as allocated bytes (values, environments, sets and lists) from
          # n = 100 to 400 options. `single` is one declaring tree: the guard's `validateDeclSubtree` copy is the body's,
          # so the bound is the figure before the fold checked raw trees (gen-merge fb0751e), and a second copy of the
          # tree (+96 B per option on Nix, +64 on Lix) reds it. `multi` is two trees sharing a group, which the fold
          # zips with no per-tree copy: the bound is the landed figure, below fb0751e's (1358400 B; 772800 on Lix), so
          # folding validated copies again reds it. Bytes per evaluator family (Lix counts no value bytes, and
          # Determinate reads as Nix); an optimization lowers them in the same change.
          case $evaluatorFamily in
            Lix) bounds="single:360000 multi:753600" ;;
            *) bounds="single:624000 multi:1320000" ;;
          esac
          for bound in $bounds; do
            shape=''${bound%%:*} max=''${bound#*:} trees=1
            [ "$shape" = single ] || trees=2
            statsOf "decl-share-cost-$shape-100"
            [ "$val" = "$((100 * trees))" ] || die "decl-share-cost-$shape-100" "expected value $((100 * trees)), got '$val'"
            b100=$bytes
            statsOf "decl-share-cost-$shape-400"
            [ "$val" = "$((400 * trees))" ] || die "decl-share-cost-$shape-400" "expected value $((400 * trees)), got '$val'"
            grew=$((bytes - b100))
            [ "$grew" -le "$max" ] || die "decl-share-cost-$shape-400" "the $shape-tree declaration fold allocates $grew bytes from 100 to 400 options, over its bound $max ($evaluatorFamily)"
            echo "decl-share-cost $shape: $grew bytes from 100 to 400 options (bound $max, $evaluatorFamily)"
          done
          endblk; fi

          if sel graph-cost; then blk graph-cost 4
          # ADR-0032: a module graph read, as thunks per module between n = 100 and 400, every
          # node's `disabled` forced. With no removal the bound is the figure before removal existed (gen-merge
          # e3e1305), so a per-node re-walk of the closure (x92 at n = 400) reds it; with one removal the marking
          # is one walk of the tree. The bounds are the landed figures, in THUNKS.
          for bound in graph-cost:16 graph-cost-removal:55; do
            cell=''${bound%%:*} max=''${bound#*:} want=0
            [ "$cell" = graph-cost ] || want=1
            thunksOf "$cell-100"
            [ "$val" = "$want" ] || die "$cell-100" "expected value $want, got '$val'"
            t100=$thunks
            thunksOf "$cell-400"
            [ "$val" = "$want" ] || die "$cell-400" "expected value $want, got '$val'"
            per=$(((thunks - t100) / 300))
            [ "$per" -le "$max" ] || die "$cell-400" "a module graph read costs $per thunks per module, over its bound $max"
            echo "$cell: $per thunks per module (bound $max)"
          done
          endblk; fi

          if sel reuse-cost; then blk reuse-cost 12
          # ADR-0032: a published module set re-evaluated, as thunks per child between n = 100 and
          # 400, at each site that re-evaluates it (the type reused, `extendModules`, `emptyValue`). The located
          # name modules and wrappers are nixpkgs' own list, so the rise they brought is authorized while the row
          # stays at or under its reference arm, nixpkgs over the same construction: gen/ref <= 1. Every site's set
          # carries the child's definitions, so each reads the sum of the children's `v`. Each site also holds gen's
          # landed figure as its bound (ADR-0032: an optimization lowers the bound in the same change).
          for bound in again:1171 extN:1030 emptyV:1046; do
            cell=''${bound%%:*} max=''${bound#*:}
            for eng in gen nixpkgs; do
              thunksOf "reuse-cost-$cell-$eng-100"
              [ "$val" = "4950" ] || die "reuse-cost-$cell-$eng-100" "expected value 4950, got '$val'"
              t100=$thunks
              thunksOf "reuse-cost-$cell-$eng-400"
              [ "$val" = "79800" ] || die "reuse-cost-$cell-$eng-400" "expected value 79800, got '$val'"
              eval "per_$eng=$(((thunks - t100) / 300))"
            done
            [ "$per_gen" -le "$per_nixpkgs" ] || die "reuse-cost-$cell-gen-400" "a re-evaluated module set ($cell) costs $per_gen thunks per child, over nixpkgs' $per_nixpkgs; ADR-0032: a rise crossing its reference is returned as a repair"
            [ "$per_gen" -le "$max" ] || die "reuse-cost-$cell-gen-400" "a re-evaluated module set ($cell) costs $per_gen thunks per child, over its bound $max"
            echo "reuse-cost $cell: $per_gen thunks per child (bound $max, nixpkgs $per_nixpkgs)"
          done
          endblk; fi

          if sel either-gate-cost; then blk either-gate-cost 2
          # ADR-0032: a re-homed nixpkgs `either` whose only incoherent member states a module
          # set, as thunks per option between k = 100 and 200. The coherence gate reads adHocChecked's module-set clause,
          # so it builds no rebuild for a member coh exempts; without the clause each option pays one. The bound is the
          # landed figure, in THUNKS; an optimization lowers it in the same change.
          thunksOf either-gate-modset-100
          [ "$val" = "100" ] || die either-gate-modset-100 "expected value 100, got '$val'"
          t100=$thunks
          thunksOf either-gate-modset-200
          [ "$val" = "200" ] || die either-gate-modset-200 "expected value 200, got '$val'"
          per=$(((thunks - t100) / 100))
          [ "$per" -le "1266" ] || die either-gate-modset-200 "a re-homed either over an ad-hoc module-set member costs $per thunks per option, over its bound 1266"
          echo "either-gate-cost: $per thunks per option (bound 1266)"
          endblk; fi

          if sel door-cost; then blk door-cost 16
          # One option redeclared n times through the `mkOptionType` door, each declaration a distinct value (ADR-0039 THE
          # MEET). Every declared check is asked as main asks it: n + 1 times for n distinct declarations (one is asked twice,
          # main's own pre-existing count), and a record declared at several positions once per distinct record, plus one.
          # A step dropping a debt form reads n, one duplicating the debt 2n.
          for cell in door-owed-count-4:5 door-owed-count-8:9 door-owed-count-16:17 door-owed-share-1122:3 door-owed-share-121212:3 door-owed-share-1231234:5 door-owed-share-21111:3; do
            arm=''${cell%%:*} want=''${cell#*:}
            evalArm "$arm"
            [ "$rc" -eq 0 ] || die "$arm" "expected exit 0, got $rc"
            [ "$val" = "2" ] || die "$arm" "expected value 2, got '$val'"
            n=$(traced)
            [ "$n" = "$want" ] || die "$arm" "expected the declared checks to run $want times, the spy counted $n"
          done
          # ADR-0032 over ADR-0039 THE MEET: one option redeclared n times through the `mkOptionType` door, each declaration a
          # distinct value, so the fold's debt grows one form per declaration. Every later step owes every form, and decides
          # what it owes from the one-value key the debt carries beside each form, and asks whether any owes a `verify` by
          # primop, never by re-walking the debt. So calls and thunks are LINEAR in n: the second difference over n = 16, 32, 64,
          # c64 - 3 c32 + 2 c16, is 0 for any linear count and 1536 a for a n^2 term (re-walking the debt reads 7680 calls and
          # 10752 thunks). Bytes keep a quadratic residual, the debt's lists copied by `++` at each append (each step's
          # list is one form longer); it is ratcheted at the landed figure, per evaluator. An optimization lowers it.
          for shape in plain:24576 enum:36864; do
            sh=''${shape%%:*} maxBytes=''${shape#*:}
            for n in 16 32 64; do
              statsOf "door-redeclared-$sh-$n"
              want=2
              [ "$sh" = enum ] && want='"b"'
              [ "$val" = "$want" ] || die "door-redeclared-$sh-$n" "expected value $want, got '$val'"
              eval "c$n=$calls t$n=$thunks b$n=$bytes"
            done
            rCalls=$((c64 - 3 * c32 + 2 * c16)) rThunks=$((t64 - 3 * t32 + 2 * t16)) rBytes=$((b64 - 3 * b32 + 2 * b16))
            [ "$rCalls" -le 0 ] || die "door-redeclared-$sh-64" "calls over n = 16, 32, 64 have second difference $rCalls, not linear: a step re-walks the debt"
            [ "$rThunks" -le 0 ] || die "door-redeclared-$sh-64" "thunks over n = 16, 32, 64 have second difference $rThunks, not linear: a step re-walks the debt"
            [ "$rBytes" -le "$maxBytes" ] || die "door-redeclared-$sh-64" "bytes over n = 16, 32, 64 have second difference $rBytes, over its bound $maxBytes"
            echo "door-cost $sh: second differences calls $rCalls, thunks $rThunks, bytes $rBytes (bound $maxBytes); calls per declaration $(((c64 - c32) / 32))"
          done
          # The residual, OPEN: over gen's own `int` every form states `verify`, so the gate's `catAttrs` asks and the scan
          # still walks the debt at every step. Its second differences are bounded at the landed figure (calls 2304, thunks
          # 768; re-walking the debt as before reads 8448 and 11520), so a regression reds; carrying the gate's answer
          # beside the debt clears it to 0, and lowers the bound.
          for n in 16 32 64; do
            statsOf "door-redeclared-gen-$n"
            [ "$val" = "2" ] || die "door-redeclared-gen-$n" "expected value 2, got '$val'"
            eval "c$n=$calls t$n=$thunks b$n=$bytes"
          done
          rCalls=$((c64 - 3 * c32 + 2 * c16)) rThunks=$((t64 - 3 * t32 + 2 * t16)) rBytes=$((b64 - 3 * b32 + 2 * b16))
          [ "$rCalls" -le 2304 ] || die "door-redeclared-gen-64" "calls over n = 16, 32, 64 have second difference $rCalls, over its bound 2304"
          [ "$rThunks" -le 768 ] || die "door-redeclared-gen-64" "thunks over n = 16, 32, 64 have second difference $rThunks, over its bound 768"
          echo "door-cost gen: second differences calls $rCalls (bound 2304), thunks $rThunks (bound 768), bytes $rBytes; calls per declaration $(((c64 - c32) / 32))"
          endblk; fi

          if sel native-cursor; then blk native-cursor 8
          # The stock door skips the sole-leaf shortcut. Measure native increments
          # over 15 levels or keys, subtracting setup at both instance counts.
          cells_native=$cells cells=${./native-cursor.nix}
          for axis in width depth wide8 wide16; do
            case "$axis" in
              wide8) want="[ 0 1 2 3 4 5 6 7 ]" ;;
              wide16) want="[ 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 ]" ;;
              *) want=7 ;;
            esac
            for chainK in 1 16; do
              statsOf "$axis"
              [ "$val" = "$want" ] || die "$axis" "native cursor returned $val, expected $want"
              if [ "$chainK" = 1 ]; then firstB=$bytes firstP=$primops; fi
            done
            case "$axis" in
              width) widthB=$((bytes-firstB)) ;;
              depth) depthP=$((primops-firstP)) ;;
              wide8) wide8=$((bytes-firstB)) ;;
              wide16) wideB=$((bytes-firstB-wide8)) ;;
            esac
          done
          cells=$cells_native chainK=""
          echo "native cursor: width $widthB/15 B, depth $depthP/15 primops, wide $wideB/120 B"
          widthLimit=2488 wideLimit=560
          if [ "$fam" = lix ]; then widthLimit=1528 wideLimit=320; fi
          (( widthB > 0 && widthB <= widthLimit*15 && depthP > 0 && depthP <= 179*15 && wideB > 0 && wideB <= wideLimit*120 )) ||
            die native-cursor "native cursor slope outside its bound"
          endblk; fi

          if sel role-fold; then blk role-fold 19
          # den-hoag-kfqv8. Subtract setup on both intervals. A list at the last role
          # catches a second scan of a non-list prefix even when composite calls fall.
          cells_native=$cells cells=$roleCells
          roleSlope() {
            local shape=$1 t=$2 c=$3 p=$4 b=$5 prev=0 dt dc dp db step
            if [ "$fam" = lix ]; then b=$6; fi
            for chainK in 1 8 32; do
              statsOf "$shape"
              [ "$val" = true ] || die "$shape" "wrong role-fold answer at $chainK: $val"
              if [ "$prev" -ne 0 ]; then
                step=$((chainK - prev))
                [ "$((thunks - dt))" -eq "$((step * t))" ] &&
                  [ "$((calls - dc))" -eq "$((step * c))" ] &&
                  [ "$((primops - dp))" -eq "$((step * p))" ] &&
                  [ "$((bytes - db))" -eq "$((step * b))" ] ||
                  die "$shape" "role-fold $prev..$chainK: increments $((thunks-dt))/$((calls-dc))/$((primops-dp))/$((bytes-db)), expected $step times $t/$c/$p/$b"
              fi
              prev=$chainK dt=$thunks dc=$calls dp=$primops db=$bytes
            done
            echo "role-fold $shape: thunks/calls/primops/bytes per item $t/$c/$p/$b"
          }
          roleSlope str 32 38 16 2536 1576
          roleSlope nullable 62 82 43 4440 2856
          roleSlope either 83 93 64 5392 3376
          roleSlope composite 97 120 89 6240 4208
          roleSlope roles-mixed 4 8 5 352 240
          chainK=""
          evalArm roles-first
          [ "$rc" -eq 1 ] && grep -Eq 'error: roles-first-A$' "$TMPDIR/err" ||
            die roles-first "expected the first nested role to throw A, got exit $rc"
          evalArm roles-gen-edit
          [ "$rc" -eq 0 ] && [ "$val" = false ] ||
            die roles-gen-edit "expected carries to shield nestedTypes, got exit $rc and '$val'"
          evalArm roles-carries
          [ "$rc" -eq 0 ] && [ "$val" = true ] || die roles-carries "edited carries did not replace both alternatives"
          evalArm roles-edited
          [ "$rc" -eq 1 ] && grep -Fq 'edited roles demanded' "$TMPDIR/err" ||
            die roles-edited "expected the edited nestedTypes throw, got exit $rc"
          cells=$cells_native
          endblk; fi

          if sel union-fold; then blk union-fold 22
          # A second isAttrs on the same homed member costs six primops per item
          # in this union. Pin both increments so fixed setup costs cancel.
          for chainK in 1 4 16; do
            statsOf container-member
            [ "$val" = "$chainK" ] || die container-member "expected $chainK items, got '$val'"
            case "$chainK" in
              1) cm1=$primops ;;
              4) cm4=$primops ;;
              16) cm16=$primops ;;
            esac
          done
          chainK=""
          echo "container-member: primops $cm1 / $cm4 / $cm16 at 1 / 4 / 16 items"
          [ "$((cm4 - cm1))" -eq 381 ] && [ "$((cm16 - cm4))" -eq 1524 ] \
            || die container-member "expected 127 primops per item, got increments $((cm4 - cm1)) and $((cm16 - cm4))"
          # THE RECURSIVE UNION'S FOLD (den-hoag-6hfcj; the union-fold cost spec, §3a-C2): Home Manager's `languages`
          # shape, nixpkgs' toml value type under `addCheck … isAttrs`, folded by this engine on the seam and by nixpkgs
          # itself over the same value (`tests-process-fold-cells.nix`). Every point reports calls, thunks, bytes and primop
          # calls. A re-homed record holds its type-only answers (`homedTypeAnswers`), so the value-node walk asks no
          # type-only predicate per node: the pin holds what that removed, and the sweeps hold that nothing it does grows.
          cells_native=$cells cells=$foldCells
          # ufFam <Nix> <Lix> <Determinate>: this column's word of the three
          ufFam() {
            case "$fam" in
              lix) echo "$2" ;;
              determinate) echo "$3" ;;
              *) echo "$1" ;;
            esac
          }
          # ufInt <what> <word>: a pin that is not an integer is an uncalibrated instrument, never a pass
          ufInt() {
            case "$2" in
              "" | *[!0-9]*) die union-fold "could not measure: $1 is '$2', not an integer" ;;
            esac
          }
          for e in gen stk; do
            for p in w0-n15 w0-n30 w0-n60 w0-n120 w1-n60 w2-n60 w4-n60 w8-n60; do
              statsOf "uf-$e-$p"
              want="\"ok-''${p#*-n}\""
              [ "$val" = "$want" ] || die "uf-$e-$p" "expected value $want, got '$val'"
              q=''${p//-/_}
              eval "uc_''${e}_$q=$calls ut_''${e}_$q=$thunks ub_''${e}_$q=$bytes up_''${e}_$q=$primops"
              echo "union-fold $e $p: calls $calls, thunks $thunks, bytes $bytes, primops $primops"
            done
          done
          # union-fold-pin: the diagnosis micro (lead 0, n = 60), nrFunctionCalls and nrThunks pinned exactly per family.
          # Each pin is below this point's figure at the base without held answers (Nix 835659 calls and 529677 thunks), where every type-only
          # predicate was asked once per value node.
          pc=$(ufFam 499072 499072 499073) pt=$(ufFam 389284 389284 389284)
          ufInt "the $fam calls pin" "$pc"
          ufInt "the $fam thunks pin" "$pt"
          [ "$uc_gen_w0_n60" = "$pc" ] || die uf-gen-w0-n60 "union-fold-pin: $uc_gen_w0_n60 calls on $fam, pinned at $pc"
          [ "$ut_gen_w0_n60" = "$pt" ] || die uf-gen-w0-n60 "union-fold-pin: $ut_gen_w0_n60 thunks on $fam, pinned at $pt"
          # ufFlat <cell> <point>…: each increment ratio to stock, (gen[i+1] - gen[i]) / (stk[i+1] - stk[i]), is at most
          # 1.02 times the one before it, on all four counters: a growing ratio blocks (DISPATCH, "Flat in clause (3)")
          ufFlat() {
            local cell=$1 k i a b c g0 g1 g2 s0 s1 s2
            shift
            local pts=("$@")
            for k in uc ut ub up; do
              for ((i = 0; i + 2 < ''${#pts[@]}; i++)); do
                a=''${pts[i]} b=''${pts[i + 1]} c=''${pts[i + 2]}
                eval "g0=\$''${k}_gen_$a g1=\$''${k}_gen_$b g2=\$''${k}_gen_$c s0=\$''${k}_stk_$a s1=\$''${k}_stk_$b s2=\$''${k}_stk_$c"
                [ $((s1 - s0)) -gt 0 ] && [ $((s2 - s1)) -gt 0 ] || die "$cell" "could not measure: stock's $k does not rise over $a, $b, $c"
                [ $((100 * (g2 - g1) * (s1 - s0))) -le $((102 * (g1 - g0) * (s2 - s1))) ] \
                  || die "$cell" "the $k increment ratio to stock grows over $a, $b, $c: $(((g1 - g0) * 1000 / (s1 - s0))) then $(((g2 - g1) * 1000 / (s2 - s1))) per mille"
              done
            done
            echo "$cell: every increment ratio to stock flat or falling over $*"
          }
          # union-fold-nodes: linear in the value's nodes (each doubling's increment under 3x the one before: linear growth
          # reads 2x, a quadratic term 4x), at a ratio to stock that does not grow
          for k in uc ut ub up; do
            eval "a=\$''${k}_gen_w0_n15 b=\$''${k}_gen_w0_n30 c=\$''${k}_gen_w0_n60 d=\$''${k}_gen_w0_n120"
            [ $((c - b)) -lt $((3 * (b - a))) ] && [ $((d - c)) -lt $((3 * (c - b))) ] \
              || die union-fold-nodes "$k grows faster than linear in the value's nodes: $a / $b / $c / $d"
          done
          ufFlat union-fold-nodes w0_n15 w0_n30 w0_n60 w0_n120
          # union-fold-width: duplicate members leading the union, at a ratio to stock that does not grow
          ufFlat union-fold-width w0_n60 w1_n60 w2_n60 w4_n60 w8_n60
          # (l3) one leaf read alone, the rest of the value unforced: at or under the base's thunks (Nix 19508), so a
          # held answer is forced only where a per-node reader called its predicate before
          statsOf uf-leaf-gen
          [ "$val" = "3" ] || die uf-leaf-gen "expected value 3, got '$val'"
          lt=$(ufFam 19508 19508 19508)
          ufInt "the $fam leaf bound" "$lt"
          [ "$thunks" -le "$lt" ] || die uf-leaf-gen "one leaf read costs $thunks thunks on $fam, over the base's $lt"
          echo "union-fold leaf: calls $calls, thunks $thunks (base $lt), bytes $bytes, primops $primops"
          # (cyc) two self-referential types folded and read whole: a held answer never reads its element's, so neither
          # black-holes nor descends without end
          for arm in uf-cyc-toml uf-cyc-nullor; do
            evalArm "$arm"
            [ "$rc" -eq 0 ] || die "$arm" "expected exit 0, got $rc: $(grep -m1 'error:' "$TMPDIR/err" || true)"
            [ "$val" = '"ok"' ] || die "$arm" "expected \"ok\", got '$val'"
          done
          echo "union-fold-pin: $uc_gen_w0_n60 calls, $ut_gen_w0_n60 thunks, $ub_gen_w0_n60 bytes, $up_gen_w0_n60 primops on $fam (stock $uc_stk_w0_n60 / $ut_stk_w0_n60 / $ub_stk_w0_n60 / $up_stk_w0_n60)"
          cells=$cells_native
          endblk; fi

          if sel stock-abort; then blk stock-abort 37
          # The staged witnesses' sets nixpkgs aborts on, through nixpkgs' `lib.evalModules` on the seam (the stock
          # surface), die in the infinite-recursion channel as nixpkgs does, at the root and nested; their native twins
          # refuse by name. A set the stock surface serves answers through the same reader.
          cells_native=$cells cells=$stockCells
          for s in valcyc gcyc gcycn alcyc2 alcyc2g npcyc2 npdef2; do
            for at in root nested; do
              evalArm "stock-abort-$s-$at"
              [ "$rc" -ne 0 ] || die "stock-abort-$s-$at" "expected a death, got exit 0 with '$val'"
              grep -q 'infinite recursion encountered' "$TMPDIR/err" || die "stock-abort-$s-$at" "death is not the infinite-recursion channel"
            done
          done
          for arm in stock-abort-pending-cycle stock-abort-pending-own-value; do
            evalArm "$arm"
            [ "$rc" -ne 0 ] || die "$arm" "expected a death, got exit 0 with '$val'"
            grep -q 'infinite recursion encountered' "$TMPDIR/err" || die "$arm" "death is not the infinite-recursion channel"
          done
          # a native nesting type joined with a stock-surface partner is the partner's join: nixpkgs' abort, in both
          # orders, under both roots, over every spelling, and under recursive containers
          for p in evaluation-submoduleWith evaluation-evalModules-type submodule-submodule submodule-submoduleWith-shorthand listOf-listOf; do
            for o in native-first stock-first; do
              for r in native stock; do
                evalArm "stock-union-$p-$o-$r"
                [ "$rc" -ne 0 ] || die "stock-union-$p-$o-$r" "expected a death, got exit 0 with '$val'"
                grep -q 'infinite recursion encountered' "$TMPDIR/err" || die "stock-union-$p-$o-$r" "death is not the infinite-recursion channel"
              done
            done
          done
          evalArm stock-abort-control
          [ "$rc" -eq 0 ] || die stock-abort-control "expected exit 0, got $rc"
          [ "$val" = "null" ] || die stock-abort-control "expected null, got '$val'"
          cells=$cells_native
          endblk; fi

          if sel stock-frame; then blk stock-frame 3
          # nixpkgs' `applyModuleArgs` frame on the stock surface: a file module's missing formal aborts under "while
          # evaluating the module argument", its `_module.args` note and the imports hint, each once, whether the file is
          # named by path or by its path's text; an inline module's carries none of the three. Read from the whole trace.
          cells_native=$cells cells=$stockCells showTrace=1
          frameCount() {
            grep -cF -- "… $1" "$TMPDIR/err" || true
          }
          for arm in stock-frame-path-nope stock-frame-pathstring-nope stock-frame-inline-nope; do
            evalArm "$arm"
            [ "$rc" -ne 0 ] || die "$arm" "expected a death, got exit 0 with '$val'"
            grep -qF "error: gen-merge: module argument \`nope' is not defined" "$TMPDIR/err" || die "$arm" "death is not the missing-argument refusal"
            if [ "$arm" = stock-frame-inline-nope ]; then want=0; else want=1; fi
            fileFrames=$(grep -cE "^ *… while evaluating the module argument \`nope' in \"/nix/store/[a-z0-9]{32}-stock-frame/e-nope\.nix\":\$" "$TMPDIR/err" || true)
            [ "$fileFrames" = "$want" ] || die "$arm" "nixpkgs' module-argument frame over the file appears $fileFrames times, want $want"
            n=$(frameCount "while evaluating the module argument \`")
            [ "$n" = "$want" ] || die "$arm" "module-argument frames: $n, want $want"
            n=$(frameCount "noting that argument \`nope\` is not externally provided, so querying \`_module.args\` instead, requiring \`config\`")
            [ "$n" = "$want" ] || die "$arm" "the _module.args note appears $n times, want $want"
            n=$(frameCount "if you get an infinite recursion here, you probably reference \`config\` in \`imports\`.")
            [ "$n" = "$want" ] || die "$arm" "the imports hint appears $n times, want $want"
          done
          cells=$cells_native showTrace=""
          endblk; fi

          if sel nesting-elide; then blk nesting-elide 26
          # ADR-0033 abort/divergence -> serve parity moves for stock-door `declaresNestingAt` elision:
          # on each of the 6 cells, stock serves `"a"`, the unelided walk aborts/diverges, and the
          # candidate stock door serves `"a"` identically; root and depth-1 checks/verify still refuse.
          cells_native=$cells cells=$nestingElideCells
          for cell in child-dn-abort root-dn-abort depth1-dn-abort child-dn-infrec child-functor-abort child-elem-abort; do
            evalArm "ne-$cell-stk"
            [ "$rc" -eq 0 ] || die "ne-$cell-stk" "expected stock exit 0, got $rc"
            stkVal=$val
            evalArm "ne-$cell-cand"
            [ "$rc" -eq 0 ] || die "ne-$cell-cand" "expected candidate exit 0, got $rc: $(grep -m1 'error:' "$TMPDIR/err" || true)"
            [ "$val" = "$stkVal" ] || die "ne-$cell-cand" "candidate '$val' != stock '$stkVal'"
            evalArm "ne-$cell-unelided"
            [ "$rc" -ne 0 ] || die "ne-$cell-unelided" "expected unelided death, got exit 0 with '$val'"
            if [ "$cell" = child-dn-infrec ]; then
              grep -q 'infinite recursion encountered' "$TMPDIR/err" || die "ne-$cell-unelided" "expected infinite recursion"
            else
              grep -q 'evaluation aborted' "$TMPDIR/err" || die "ne-$cell-unelided" "expected evaluation aborted"
            fi
          done
          for cell in root-dn-abort-addcheck-bad depth1-dn-abort-addcheck-bad; do
            evalArm "ne-$cell-stk"
            [ "$rc" -ne 0 ] || die "ne-$cell-stk" "expected stock refusal, got exit 0"
            evalArm "ne-$cell-cand"
            [ "$rc" -ne 0 ] || die "ne-$cell-cand" "expected candidate refusal, got exit 0"
            grep -q 'is not of type' "$TMPDIR/err" || die "ne-$cell-cand" "expected type refusal"
          done
          evalArm ne-root-dn-abort-verify-bad-cand
          [ "$rc" -ne 0 ] || die ne-root-dn-abort-verify-bad-cand "expected candidate verify refusal, got exit 0"
          grep -q "no single \`either' member accepts" "$TMPDIR/err" || die ne-root-dn-abort-verify-bad-cand "expected either verify refusal"
          evalArm ne-depth1-dn-abort-verify-bad-cand
          [ "$rc" -ne 0 ] || die ne-depth1-dn-abort-verify-bad-cand "expected candidate verify refusal, got exit 0"
          grep -q 'no-zero' "$TMPDIR/err" || die ne-depth1-dn-abort-verify-bad-cand "expected verify message 'no-zero'"
          evalArm ne-cannest-abort-stock
          [ "$rc" -ne 0 ] || die ne-cannest-abort-stock "expected canNest abort, got exit 0"
          grep -q 'CNA' "$TMPDIR/err" || die ne-cannest-abort-stock "expected abort message 'CNA'"
          evalArm ne-native-dn-abort
          [ "$rc" -ne 0 ] || die ne-native-dn-abort "expected native declaresNesting abort, got exit 0"
          grep -q 'DNA' "$TMPDIR/err" || die ne-native-dn-abort "expected abort message 'DNA'"
          cells=$cells_native
          endblk; fi

          # Bounded per-row outcome classification sample (rows 1..14, 54, 72, 73 + uncatchable-control; 36 evals)
          if sel generated-differential-rows; then blk generated-differential-rows 36
          cells=$generatedRowCells
          for rk in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 54 72 73; do
            label="$rk" chainK=candidate evalArm "gd-row-$rk-cand"
            [ "$rc" -eq 0 ] || die "gd-row-$rk-cand" "unexpected non-zero exit $rc: $(cat "$TMPDIR/err")"
            c_cls="$val"
            case "$c_cls" in '"value"'|'"refusal"') ;; *) die "gd-row-$rk-cand" "invalid outcome class: $c_cls" ;; esac
            label="$rk" chainK=reference evalArm "gd-row-$rk-ref"
            [ "$rc" -eq 0 ] || die "gd-row-$rk-ref" "unexpected non-zero exit $rc: $(cat "$TMPDIR/err")"
            r_cls="$val"
            case "$r_cls" in '"value"'|'"refusal"') ;; *) die "gd-row-$rk-ref" "invalid outcome class: $r_cls" ;; esac
            [ "$c_cls" = "$r_cls" ] || die "gd-row-$rk" "outcome class mismatch: candidate=$c_cls reference=$r_cls"
            echo "generated-differential-row[$rk]: candidate=$c_cls reference=$r_cls"
          done
          label=uncatchable-control chainK=candidate evalArm gd-uncatchable-cand
          [ "$rc" -ne 0 ] || die gd-uncatchable-cand "expected abort exit, got 0"
          grep -qE 'evaluation aborted|attribute .* missing|infinite recursion' "$TMPDIR/err" || die gd-uncatchable-cand "classified as infra-error, not interpreter abort: $(cat "$TMPDIR/err")"
          label=uncatchable-control chainK=reference evalArm gd-uncatchable-ref
          [ "$rc" -ne 0 ] || die gd-uncatchable-ref "expected abort exit, got 0"
          grep -qE 'evaluation aborted|attribute .* missing|infinite recursion' "$TMPDIR/err" || die gd-uncatchable-ref "classified as infra-error, not interpreter abort: $(cat "$TMPDIR/err")"
          echo "generated-differential-row[uncatchable-control]: candidate=uncatchable(abort) reference=uncatchable(abort)"
          cells=$cells_native
          endblk; fi

          # 0/0 is a false pass: the runner must have executed every cell above.
          if [ "$tpsel_partial" = 0 ]; then
            [ "$tpsel_blkSeen" = "$(echo $cellBlocks | wc -w)" ] || die runner "ran $tpsel_blkSeen cell blocks, want $(echo $cellBlocks | wc -w)"
            [ "$ran" = "440" ] || die runner "expected 440 evaluations, ran $ran"
            echo "tests-process: 440 cells, every exit read unpiped, every death on its named channel, every count read" > $out
          else
            [ "$ran" = "$tpsel_blkWant" ] || die runner "the selected blocks declare $tpsel_blkWant evaluations, ran $ran"
            [ "$(echo $tpsel_picked | wc -w)" = "$tpsel_n" ] && [ -n "$tpsel_picked" ] || die runner "selected $tpsel_n blocks ($tpsel_selected), ran:''${tpsel_picked:- none}"
            echo "tests-process: PARTIAL — $ran of 440 evaluations; ran:''${tpsel_picked:- none}; skipped:''${tpsel_skipped:- none}; NOT a plane pass" > $out
          fi
        ''
        + ''
          cat "$out"
          [ "$modulesRc" -eq 0 ] || exit "$modulesRc"
          [ "$nixosBarRc" -eq 0 ] || exit "$nixosBarRc"
          [ "$hmBarRc" -eq 0 ] || exit "$hmBarRc"
          [ "$fpBarRc" -eq 0 ] || exit "$fpBarRc"
          [ "$benchRc" -eq 0 ] || exit "$benchRc"
          [ "$tpsel_partial" = 0 ] || { echo "tests-process: PARTIAL green, exit 3: the selected blocks passed; this is not the plane" >&2; exit 3; }
        ''
      );
    };
}
