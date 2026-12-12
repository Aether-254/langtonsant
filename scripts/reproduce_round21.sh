#!/usr/bin/env bash
#
# reproduce_round21.sh -- clean-shell reproduction of the **round-21 hard gate**
# over the seven frontier modules that were Lead-gated in round 21.
#
# What this script is
#   A single-file, dependency-free (bash + coreutils + grep) replay of the
#   round-21 gate.  It does exactly what the Lead did, in the same order, with
#   the same environment, and then asserts the same four "forbidden token"
#   counts are zero in every module's compiler log.
#
# What this script is NOT
#   * It never runs `lake build` (and refuses to if asked).
#   * It never compiles `SingleBlackEarly` or `SingleBlackFull` (refuses if
#     asked; those two `.olean` kernel checks cost 1-2 GiB each and are gated
#     separately by `scripts/build_cells.py`).
#   * It never writes to, replaces or deletes an existing file.  Its only
#     outputs live in the *new* directory `research/gate-logs-REPRO/`:
#         research/gate-logs-REPRO/<Module>.olean.log   one compiler log each
#         research/gate-logs-REPRO/olean/<Module>.olean one fresh .olean each
#         research/gate-logs-REPRO/summary.tsv          the machine-readable tally
#     In particular the in-tree `.olean`s of the seven modules are **not**
#     overwritten: `-o` is pointed at the fresh output directory instead.
#   * It never touches git.
#
# The concurrency gate
#   `/usr/local/bin/lean` is a 2-slot `flock` wrapper around the real binary
#   `/root/lean-4.36.0-linux/bin/lean` (two `-M1536` processes ~ 3 GiB peak, so
#   a 10-agent swarm never OOMs the box).  This script therefore invokes
#   `/usr/local/bin/lean` and nothing else, so every compile queues on that
#   gate.  Calling the real binary directly would bypass the gate and is
#   refused here (see `guard_lean_binary`).
#
# usage:
#   scripts/reproduce_round21.sh            # run the gate
#   scripts/reproduce_round21.sh --dry-run  # print the plan + hashes, no compile
#
# exit status:
#   0   all seven modules PASS
#   1   at least one module FAIL (see the tally and the per-module logs)
#   97  the invocation was refused by a hard guard (forbidden target / lake)
#   98  the environment is not the one the gate was taken in
#
set -euo pipefail

# ---------------------------------------------------------------------------
# 0. HARD GUARDS -- evaluated before anything else happens
# ---------------------------------------------------------------------------

readonly FORBIDDEN_TARGETS=(SingleBlackEarly SingleBlackFull)

refuse() {
  {
    echo "=============================================================="
    echo "REFUSED: $*"
    echo "=============================================================="
    echo "This script reproduces the round-21 gate over exactly seven"
    echo "frontier modules and nothing else."
    echo "  * SingleBlackEarly / SingleBlackFull are never built here"
    echo "    (1-2 GiB of kernel check each; use scripts/build_cells.py)."
    echo "  * \`lake build\` is never run here."
    echo "Re-run without arguments for the fixed seven-module gate."
  } >&2
  exit 97
}

# Guard 0a: no argument may name a forbidden target or ask for a lake build.
for arg in "$@"; do
  case "$arg" in
    --dry-run) continue ;;
    -h|--help) continue ;;
  esac
  base="${arg##*/}"
  base="${base%.lean}"
  base="${base%.olean}"
  for forbidden in "${FORBIDDEN_TARGETS[@]}"; do
    if [ "$base" = "$forbidden" ] || [[ "$arg" == *"$forbidden"* ]]; then
      refuse "argument '$arg' names the forbidden target $forbidden"
    fi
  done
  case "$arg" in
    *lake*|*Lake*) refuse "argument '$arg' asks for a lake build" ;;
  esac
  refuse "unknown argument '$arg' (only --dry-run / --help are accepted)"
done

DRY_RUN=0
for arg in "$@"; do
  case "$arg" in
    --dry-run) DRY_RUN=1 ;;
    -h|--help)
      sed -n '2,60p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'
      exit 0
      ;;
  esac
done

# ---------------------------------------------------------------------------
# 1. Environment: exactly the seven LEAN_PATH entries used in round 21
# ---------------------------------------------------------------------------

readonly DEFAULT_REPO="/root/langtonsant"
REPO="${LANTSANT_ROOT:-$DEFAULT_REPO}"
if [ ! -d "$REPO" ]; then
  echo "ERROR: repo root '$REPO' does not exist" >&2
  exit 98
fi
REPO="$(cd "$REPO" && pwd)"

readonly LAKELIB="$REPO/.lake/build/lib/lean"
readonly AUDIT_BUILD="$REPO/scratch-codex/audit-v21/build"
readonly P_A_WIDTH="$REPO/scratch-codex/persist-a-width"
readonly P_B="$REPO/scratch-codex/persist-b"
readonly P_BPRIME="$REPO/scratch-codex/persist-bprime"
readonly P_C="$REPO/scratch-codex/persist-c"
readonly P_D="$REPO/scratch-codex/persist-d"

# The one and only LEAN_PATH for this round -- seven entries, in this order.
export LEAN_PATH="$LAKELIB:$AUDIT_BUILD:$P_A_WIDTH:$P_B:$P_BPRIME:$P_C:$P_D"

# ---- environment sanity: refuse to run somewhere the gate cannot hold ----
env_problems=()
for d in "$LAKELIB" "$AUDIT_BUILD" "$P_A_WIDTH" "$P_B" "$P_BPRIME" "$P_C" "$P_D"; do
  [ -d "$d" ] || env_problems+=("LEAN_PATH entry missing: $d")
done
[ -f "$LAKELIB/LangtonsAnt.olean" ] || env_problems+=("$LAKELIB/LangtonsAnt.olean missing (mathlib-free core not built)")
if [ "${#env_problems[@]}" -ne 0 ]; then
  echo "ERROR: environment is not the round-21 environment:" >&2
  printf '  - %s\n' "${env_problems[@]}" >&2
  exit 98
fi

# ---------------------------------------------------------------------------
# 2. The Lean driver: /usr/local/bin/lean (the 2-slot flock wrapper) only
# ---------------------------------------------------------------------------

readonly LEAN="/usr/local/bin/lean"
readonly REAL_LEAN="/root/lean-4.36.0-linux/bin/lean"

guard_lean_binary() {
  [ -x "$LEAN" ] || { echo "ERROR: $LEAN is not executable" >&2; exit 98; }
  local resolved
  resolved="$(readlink -f "$LEAN" 2>/dev/null || echo "$LEAN")"
  if [ "$resolved" = "$REAL_LEAN" ] || [[ "$resolved" == /root/lean-*/bin/lean ]]; then
    echo "ERROR: $LEAN resolves to the ungated real binary ($resolved);" >&2
    echo "       the 2-slot flock wrapper is mandatory." >&2
    exit 98
  fi
  if ! grep -q 'flock' "$LEAN" 2>/dev/null; then
    echo "WARNING: $LEAN does not look like the flock wrapper (no 'flock' in it);" >&2
    echo "         compiling anyway, but the 2-slot memory gate may be absent." >&2
  fi
}
guard_lean_binary

readonly LEAN_FLAGS=(-M1536 -DwarningAsError=true)

# ---------------------------------------------------------------------------
# 3. The frozen seven-module set (dir under scratch-codex/  ->  Module)
#    The order is the round-21 gate order: Front C, Front B', Front B,
#    Front A-width, Front B' master, Front D, Front D.
# ---------------------------------------------------------------------------

readonly MODULE_DIRS=(
  persist-c             # Front C   rank/window
  persist-bprime        # Front B'  even attainment probe
  persist-b             # Front B   layer-table period lower bound
  persist-a-width       # Front A   width-ten obstruction structure
  persist-bprime        # Front B'  port-voltage lower-bound master
  persist-d             # Front D   case I82 fam14 east band closure (PARTIAL)
  persist-d             # Front D   structural98 upper r9 band classification
)
readonly MODULE_NAMES=(
  Round132RankWindowThreeGate
  BP141EvenAttainmentWordProbe
  S81LayerTablePeriodLowerBound
  A288WidthTenObstructionStructure
  B141PortVoltageLowerBoundMaster
  CaseI82Fam14EastBandClosure
  Structural98UpperR9BandClassification
)

if [ "${#MODULE_DIRS[@]}" -ne "${#MODULE_NAMES[@]}" ]; then
  echo "INTERNAL ERROR: module dir/name lists out of sync" >&2
  exit 98
fi

# Guard 0b: the frozen list itself may never contain a forbidden target.
for name in "${MODULE_NAMES[@]}"; do
  for forbidden in "${FORBIDDEN_TARGETS[@]}"; do
    [ "$name" = "$forbidden" ] && refuse "frozen module list contains $forbidden"
  done
done

# ---------------------------------------------------------------------------
# 4. Output layout (new directory only; nothing existing is touched)
# ---------------------------------------------------------------------------

readonly OUT_ROOT="$REPO/research/gate-logs-REPRO"
readonly OUT_OLEAN="$OUT_ROOT/olean"
readonly SUMMARY="$OUT_ROOT/summary.tsv"

mkdir -p "$OUT_ROOT" "$OUT_OLEAN"

# ---------------------------------------------------------------------------
# 5. Helpers
# ---------------------------------------------------------------------------

# count_in_log LOG PATTERN -> stdout: integer count (never fails, even if 0)
count_in_log() {
  local log="$1" pattern="$2" n
  n="$(grep -c -- "$pattern" "$log" 2>/dev/null || true)"
  [ -n "$n" ] || n=0
  printf '%s\n' "$n"
}

now_ms() { date +%s%N | cut -c1-13; }   # milliseconds since epoch

pass_count=0
fail_count=0
declare -a RESULT_ROWS=()
declare -a FAILED_MODULES=()

echo "=============================================================================="
echo " round-21 hard gate -- reproduction"
echo "=============================================================================="
echo " repo        : $REPO"
echo " driver      : $LEAN  (2-slot flock wrapper; real binary never called directly)"
echo " flags       : ${LEAN_FLAGS[*]} -o <Mod>.olean <Mod>.lean"
if [ -x "$LEAN" ]; then
  echo " toolchain   : $("$LEAN" --version 2>/dev/null | head -1 || echo 'unknown')"
fi
echo " LEAN_PATH   : (7 entries)"
printf '%s\n' "$LEAN_PATH" | tr ':' '\n' | sed 's/^/   /'
echo " outputs     : $OUT_ROOT"
echo " mode        : $([ "$DRY_RUN" -eq 1 ] && echo 'dry-run (no compile)' || echo 'full gate')"
echo "-----------------------------------------------------------------------------"
printf '%-6s %-46s %8s %6s %6s\n' "SLOT" "MODULE" "WALL_S" "EXIT" "VERDICT" | sed 's/ $//'
echo "-----------------------------------------------------------------------------"

# ---------------------------------------------------------------------------
# 6. The gate loop
# ---------------------------------------------------------------------------

for i in "${!MODULE_NAMES[@]}"; do
  dir="${MODULE_DIRS[$i]}"
  name="${MODULE_NAMES[$i]}"
  rel="$dir/$name"                                    # e.g. persist-c/Round132...
  src="$REPO/scratch-codex/$dir/$name.lean"
  out_olean="$OUT_OLEAN/$name.olean"
  log="$OUT_ROOT/$name.olean.log"

  if [ ! -f "$src" ]; then
    echo "MISSING SOURCE: $src" >&2
    FAILED_MODULES+=("$rel (source missing)")
    RESULT_ROWS+=("$rel"$'\t'"MISSING"$'\t'"0"$'\t'"0"$'\t'"0"$'\t'"0"$'\t'"0"$'\t'"0"$'\t'"FAIL")
    fail_count=$((fail_count + 1))
    continue
  fi

  lines="$(wc -l < "$src" | tr -d ' ')"
  bytes="$(wc -c < "$src" | tr -d ' ')"
  sha="$(sha256sum "$src" | cut -d' ' -f1)"
  # Target count = `#print axioms` in *command position* only (an earlier grep
  # caught the same words inside the modules' prose headers and over-counted
  # Round132 by 1, BP141 by 1 and B141 by 1).
  n_print="$(count_in_log "$src" '^[[:space:]]*#print axioms')"

  if [ "$DRY_RUN" -eq 1 ]; then
    printf '%-6s %-46s %8s %6s %6s\n' "$((i + 1))" "$rel" "-" "-" "DRY"
    RESULT_ROWS+=("$rel"$'\t'"$lines"$'\t'"$bytes"$'\t'"$sha"$'\t'"$n_print"$'\t'"-"$'\t'"-"$'\t'"-"$'\t'"DRY")
    continue
  fi

  # The gate command itself.  cwd is the project root ($REPO) because
  # `lean -o` treats the cwd as the project root and requires the input
  # `.lean` to live under it; `-o` points at the fresh output directory so
  # no existing `.olean` in the tree is overwritten.
  t0="$(now_ms)"
  if ( cd "$REPO" && "$LEAN" "${LEAN_FLAGS[@]}" -o "$out_olean" \
        "scratch-codex/$dir/$name.lean" ) > "$log" 2>&1; then
    rc=0
  else
    rc=$?
  fi
  t1="$(now_ms)"
  wall_s=$(( (t1 - t0) / 1000 ))

  n_sorry="$(count_in_log "$log" 'sorryAx')"
  n_reduce="$(count_in_log "$log" 'Lean.ofReduceBool')"
  n_oom="$(count_in_log "$log" 'excessive memory')"
  n_error="$(count_in_log "$log" 'error')"
  n_axfree="$(count_in_log "$log" 'does not depend on any axioms')"
  n_axdep="$(count_in_log "$log" 'depends on axioms')"
  n_axlines=$((n_axfree + n_axdep))

  verdict="PASS"
  reasons=()
  [ "$rc" -eq 0 ] || { verdict="FAIL"; reasons+=("exit=$rc"); }
  [ "$n_sorry" -eq 0 ] || { verdict="FAIL"; reasons+=("sorryAx=$n_sorry"); }
  [ "$n_reduce" -eq 0 ] || { verdict="FAIL"; reasons+=("Lean.ofReduceBool=$n_reduce"); }
  [ "$n_oom" -eq 0 ] || { verdict="FAIL"; reasons+=("excessive memory=$n_oom"); }
  [ "$n_error" -eq 0 ] || { verdict="FAIL"; reasons+=("error=$n_error"); }

  printf '%-6s %-46s %8s %6s %6s\n' "$((i + 1))" "$rel" "${wall_s}s" "$rc" "$verdict"
  printf '       sorryAx=%s  Lean.ofReduceBool=%s  excessive memory=%s  error=%s\n' \
         "$n_sorry" "$n_reduce" "$n_oom" "$n_error"
  printf '       #print axioms=%s  axiom-free=%s  sha256=%.16s  lines=%s bytes=%s\n' \
         "$n_print" "$n_axfree" "$sha" "$lines" "$bytes"
  if [ "$n_axlines" -ne "$n_print" ]; then
    printf '       NOTE  %s #print axioms commands but %s axiom result lines in the log\n' \
           "$n_print" "$n_axlines"
  fi
  if [ "${#reasons[@]}" -ne 0 ]; then
    printf '       FAIL because: %s\n' "${reasons[*]}"
    printf '       log tail:\n'
    tail -n 8 "$log" | sed 's/^/         | /'
    FAILED_MODULES+=("$rel")
    fail_count=$((fail_count + 1))
  else
    pass_count=$((pass_count + 1))
  fi

  RESULT_ROWS+=("$rel"$'\t'"$lines"$'\t'"$bytes"$'\t'"$sha"$'\t'"$n_print"$'\t'"$n_axlines"$'\t'"$n_axfree"$'\t'"${wall_s}"$'\t'"$verdict")
done

# ---------------------------------------------------------------------------
# 7. Tally
# ---------------------------------------------------------------------------

echo "-----------------------------------------------------------------------------"
if [ "$DRY_RUN" -eq 1 ]; then
  echo "DRY RUN: $DRY_RUN, nothing compiled; ${#MODULE_NAMES[@]} modules planned."
  exit 0
fi

total=${#MODULE_NAMES[@]}
echo "TALLY: $pass_count PASS / $fail_count FAIL  (of $total modules)"
if [ "$fail_count" -eq 0 ]; then
  echo "RESULT: round-21 hard gate REPRODUCED -- all $total modules PASS."
else
  echo "RESULT: round-21 hard gate NOT reproduced. Failing modules:"
  printf '  - %s\n' "${FAILED_MODULES[@]}"
fi

# machine-readable side-car (new file, overwritten only by this script)
{
  printf '%s\n' "# round-21 gate reproduction -- generated by scripts/reproduce_round21.sh"
  printf '%s\n' "# repo=$REPO"
  printf '%s\n' "# lean_path=$LEAN_PATH"
  printf '%s\n' "# flags=${LEAN_FLAGS[*]}"
  printf '%s\n' "# generated=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
  printf 'module\tlines\tbytes\tsha256\tprint_axioms\taxiom_lines\taxiom_free\twall_s\tverdict\n'
  for row in "${RESULT_ROWS[@]}"; do
    printf '%s\n' "$row"
  done
} > "$SUMMARY"
echo "summary: $SUMMARY"

echo "-----------------------------------------------------------------------------"
if [ "$fail_count" -eq 0 ]; then
  echo "VERDICT: PASS (7/7). Every log is free of sorryAx / Lean.ofReduceBool /"
  echo "         'excessive memory' / 'error', and every compile exited 0."
  exit 0
fi
echo "VERDICT: FAIL ($pass_count/$total passing)."
exit 1
