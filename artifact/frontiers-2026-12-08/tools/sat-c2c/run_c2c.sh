#!/usr/bin/env bash
# ---------------------------------------------------------------------------
# run_c2c.sh -- run every cube of a Cube-and-Conquer split of one CNF on N
# cores, and decide the parent CNF from the cube verdicts.
#
#   parent UNSAT  <=>  ALL 2^k cubes UNSAT     (exhaustiveness theorem)
#   parent SAT    <=  ANY cube SAT             (model transfer)
#   anything else =>   INCOMPLETE, nothing claimed.
#
# The split is produced by c2c_split.py (pure Python stdlib, no deps); this
# script only schedules solvers and aggregates their verdicts.  Run
#   ./run_c2c.sh --help
# for all options, and read c2c_plan.md for the proof and the tuning notes.
#
# Exit status: 10 parent SAT, 20 parent UNSAT, 1 incomplete, 2 setup error.
# ---------------------------------------------------------------------------
set -uo pipefail

PROG=$(basename -- "$0")
HERE=$(cd -- "$(dirname -- "$0")" && pwd)
PY=${PYTHON:-python3}
SPLITTER=""        # picked after argument parsing, see pick_splitter

BASE=""
K=0
JOBS=16
OUTDIR=""
SOLVER=${SOLVER:-kissat}
SOLVER_ARGS=${SOLVER_ARGS:--q}
POOL=word
ORDER=prefix
VARS=""
OCC=0
TIMEOUT=0
LRAT=0
PROOF_TEMPLATE='--lrat={proof}'
MATERIALIZE=0
SIMPLIFY=0
RESUME=0
FORCE=0
DRY=0
VERIFY_SHA=1
KEEP_TMP=0
DISK_CHECK=1

usage() {
    cat <<'EOF'
run_c2c.sh -- decide one CNF by solving all 2^k cubes of a sound k-split.

usage: ./run_c2c.sh --base FILE --k K [--jobs N] [--out-dir DIR] [options]

  --base FILE             CNF to split (required). Must be a *plain* CNF; a
                          file with 'x' XOR lines is refused -- convert it
                          first with scripts/xor2cnf.py.
  --k K                   number of branch variables => 2^K cubes.
                          For 16 cores: k=4 (16 cubes) or k=5 (32 cubes).
  --jobs N                parallel solvers (default 16).
  --out-dir DIR           plan / logs / proofs / verdict
                          (default: ./c2c-<basename of base>).
  --solver PATH           solver binary (default: $SOLVER, i.e. kissat).
  --solver-args "ARGS"    extra solver argv (default: -q).
  --pool word|dir|z|u|grouped
                          candidate variables (default word = W[1..P]).
  --order prefix|spread|suffix|activity|balanced
                          which of the pool to branch on (default prefix).
  --vars "1-5"            explicit branch variables, e.g. '1-5', 'dir:0-3',
                          'z:0-4'; overrides --k/--pool/--order.
  --occ                   count literal occurrences (needed by
                          --order activity|balanced).
  --timeout SECS          per-cube wall clock (0 = none).  A timed-out cube is
                          UNKNOWN, never UNSAT.
  --lrat, --proof         ask every cube for an LRAT proof (implies
                          --materialize).
  --proof-template STR    how to spell the proof flag; '{proof}' and '{cnf}'
                          are substituted.  Default: --lrat={proof}.
                          kissat versions differ -- see c2c_plan.md sec. 7.
  --materialize           write each cube CNF to <out-dir>/tmp before solving
                          (needed for proofs, or for solvers that cannot read
                          a CNF from stdin).
  --simplify              materialize with cube-unit simplification (drops
                          satisfied clauses; satisfiability-preserving).
  --resume                keep the existing plan and skip cubes already
                          recorded UNSAT in c2c_results.log.
  --force                 replace an existing plan / verdict.
  --dry-run               plan + print the solver commands, run nothing.
  --no-verify-sha         do not re-hash the base CNF against the plan.
  --keep-tmp              keep <out-dir>/tmp.
  --no-disk-check         skip the free-space warning for --materialize.
  -h, --help              this text.

outputs, inside --out-dir:
  plan.json plan.env cubes.tsv   the split (written by c2c_split.py)
  c2c_results.log                one TSV line per finished cube:
                                 started_at cube lits status exit seconds log proof
  logs/cube_<id>.log             solver output of that cube
  proofs/cube_<id>.lrat          LRAT proof, with --lrat
  c2c_verdict.txt                parent verdict + the exact argument
  SAT.model, SAT.word            the SAT cube's model and its word bitstring
EOF
    exit "${1:-0}"
}

while [ $# -gt 0 ]; do
    case "$1" in
        --base)             BASE=${2:?}; shift 2 ;;
        --base=*)           BASE=${1#*=}; shift ;;
        --k)                K=${2:?}; shift 2 ;;
        --k=*)              K=${1#*=}; shift ;;
        --jobs|-j)          JOBS=${2:?}; shift 2 ;;
        --jobs=*)           JOBS=${1#*=}; shift ;;
        --out-dir)          OUTDIR=${2:?}; shift 2 ;;
        --out-dir=*)        OUTDIR=${1#*=}; shift ;;
        --solver)           SOLVER=${2:?}; shift 2 ;;
        --solver=*)         SOLVER=${1#*=}; shift ;;
        --solver-args)      SOLVER_ARGS=${2:-}; shift 2 ;;
        --solver-args=*)    SOLVER_ARGS=${1#*=}; shift ;;
        --pool)             POOL=${2:?}; shift 2 ;;
        --pool=*)           POOL=${1#*=}; shift ;;
        --order)            ORDER=${2:?}; shift 2 ;;
        --order=*)          ORDER=${1#*=}; shift ;;
        --vars)             VARS=${2:?}; shift 2 ;;
        --vars=*)           VARS=${1#*=}; shift ;;
        --occ)              OCC=1; shift ;;
        --timeout)          TIMEOUT=${2:?}; shift 2 ;;
        --timeout=*)        TIMEOUT=${1#*=}; shift ;;
        --lrat|--proof)     LRAT=1; MATERIALIZE=1; shift ;;
        --proof-template)   PROOF_TEMPLATE=${2:?}; shift 2 ;;
        --proof-template=*) PROOF_TEMPLATE=${1#*=}; shift ;;
        --materialize)      MATERIALIZE=1; shift ;;
        --simplify)         SIMPLIFY=1; MATERIALIZE=1; shift ;;
        --resume)           RESUME=1; shift ;;
        --force)            FORCE=1; shift ;;
        --dry-run)          DRY=1; shift ;;
        --no-verify-sha)    VERIFY_SHA=0; shift ;;
        --keep-tmp)         KEEP_TMP=1; shift ;;
        --no-disk-check)    DISK_CHECK=0; shift ;;
        -h|--help)          usage 0 ;;
        *) echo "$PROG: unknown argument '$1' (try --help)" >&2; exit 2 ;;
    esac
done

say()  { printf '%s  %s\n' "$(date '+%Y-%m-%d %H:%M:%S')" "$*"; }
fail() { echo "$PROG: error: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# 0. sanity
# ---------------------------------------------------------------------------
[ -n "$BASE" ] || fail "--base is required (try --help)"
[ -f "$BASE" ] || fail "no such file: $BASE"
if [ ! -x "$SOLVER" ] && ! command -v "$SOLVER" >/dev/null 2>&1; then
    fail "solver '$SOLVER' not found; pass --solver /full/path/to/kissat \
(the cube CNFs go to it on stdin, so any DIMACS reader works)"
fi
case "$JOBS" in ''|*[!0-9]*) fail "--jobs must be a positive integer" ;; esac
[ "$JOBS" -ge 1 ] || fail "--jobs must be >= 1"
case "$TIMEOUT" in ''|*[!0-9]*) fail "--timeout must be a non-negative integer" ;; esac
# The contract is that the splitter sits next to this script as c2c_split.py.
# This directory is shared with other agents/researchers, so if that file has
# been replaced by an implementation with a different CLI, fall back to the
# identical copy under another name instead of dying.
pick_splitter() {
    local cand
    if [ -n "${C2C_SPLITTER:-}" ]; then
        "$PY" "$C2C_SPLITTER" plan --help >/dev/null 2>&1 && { printf '%s' "$C2C_SPLITTER"; return 0; }
        return 1
    fi
    for cand in "$HERE/c2c_split.py" "$HERE/c2c_split_c2c.py" "$HERE/c2c_split_alt_sibling.py"; do
        [ -f "$cand" ] || continue
        if "$PY" "$cand" plan --help >/dev/null 2>&1; then
            printf '%s' "$cand"
            return 0
        fi
    done
    return 1
}
SPLITTER=$(pick_splitter) || fail "no compatible splitter next to $PROG.
  $PROG needs c2c_split.py >= 1.2 (subcommands: plan, verify, apply, word,
  selftest); the c2c_split.py in this directory answers something else.
  Set C2C_SPLITTER=/path/to/a/c2c_split.py that has those subcommands."
[ "$SPLITTER" = "$HERE/c2c_split.py" ] ||     say "note: using splitter $SPLITTER (c2c_split.py in this directory is not the expected implementation)"

if [ -z "$OUTDIR" ]; then
    stem=$(basename -- "$BASE")
    stem=${stem%.cnf}; stem=${stem%.dimacs}
    OUTDIR="c2c-$stem"
fi
mkdir -p -- "$OUTDIR" || fail "cannot create $OUTDIR"
LOGDIR="$OUTDIR/logs"
STATDIR="$OUTDIR/status"
TMPDIR_="$OUTDIR/tmp"
PROOFDIR="$OUTDIR/proofs"
mkdir -p -- "$LOGDIR" "$STATDIR"
[ "$MATERIALIZE" = 1 ] && mkdir -p -- "$TMPDIR_"
[ "$LRAT" = 1 ] && mkdir -p -- "$PROOFDIR"

RESULTS="$OUTDIR/c2c_results.log"
VERDICT="$OUTDIR/c2c_verdict.txt"
SATMARK="$OUTDIR/SAT.marker"
PLAN_JSON="$OUTDIR/plan.json"
PLAN_ENV="$OUTDIR/plan.env"
CUBES_TSV="$OUTDIR/cubes.tsv"

[ "$RESUME" = 1 ] || rm -f -- "$SATMARK"

# ---------------------------------------------------------------------------
# 1. reuse or build the split
# ---------------------------------------------------------------------------
want_base="$(cd -- "$(dirname -- "$BASE")" && pwd)/$(basename -- "$BASE")"
need_plan=1
if [ -f "$PLAN_ENV" ] && [ -f "$PLAN_JSON" ] && [ -f "$CUBES_TSV" ] && [ "$FORCE" = 0 ]; then
    plan_base=$( set +u; . "$PLAN_ENV"; printf '%s' "${C2C_BASE:-}" )
    plan_sha=$(  set +u; . "$PLAN_ENV"; printf '%s' "${C2C_SHA256:-}" )
    plan_bytes=$( set +u; . "$PLAN_ENV"; printf '%s' "${C2C_BYTES:-0}" )
    plan_k=$(    set +u; . "$PLAN_ENV"; printf '%s' "${C2C_K:-}" )
    plan_vars=$( set +u; . "$PLAN_ENV"; printf '%s' "${C2C_VARS:-}" )
    # identify the base by content (sha256), not by spelling: the same file can
    # be 'G:\x\y.cnf', '/tmp/x/y.cnf' or '../y.cnf'
    same=0
    if [ -n "$plan_sha" ] && command -v sha256sum >/dev/null 2>&1; then
        [ "$(sha256sum < "$BASE" | awk '{print $1}')" = "$plan_sha" ] && same=1
    elif [ "$plan_base" = "$want_base" ]; then
        same=1
    elif [ "$(wc -c < "$BASE" | tr -d ' ')" = "$plan_bytes" ] && \
         [ "$(basename -- "$BASE")" = "$(basename -- "$plan_base")" ]; then
        say "note: '$BASE' is not spelled like the plan's base '$plan_base'; \
accepting it because name and size match (pass --force to re-plan)"
        same=1
    fi
    if [ "$same" = 0 ]; then
        fail "the existing plan in $OUTDIR is for '$plan_base' (sha ${plan_sha:0:16}), \
which is not $want_base; use another --out-dir or --force"
    fi
    if [ -n "$VARS" ]; then
        [ "$plan_vars" = "$VARS" ] || fail "existing plan branches on vars \
'$plan_vars' but --vars '$VARS' was given (--force to replace)"
    elif [ "$K" -ge 1 ] 2>/dev/null && [ "$plan_k" != "$K" ]; then
        fail "existing plan has k=$plan_k but --k $K was given \
(--force to replace, or --resume to continue that split)"
    fi
    need_plan=0
    say "reusing the existing plan in $OUTDIR (k=$plan_k, vars='$plan_vars')"
fi

if [ -f "$VERDICT" ] && [ "$FORCE" = 0 ]; then
    if grep -q '^verdict: *UNSATISFIABLE' "$VERDICT" 2>/dev/null; then
        say "this out-dir already holds a decided run (--force to redo):"
        cat "$VERDICT"; exit "$(sed -n 's/^exit_status: *//p' "$VERDICT" | head -1)"
    elif grep -q '^verdict: *SATISFIABLE' "$VERDICT" 2>/dev/null; then
        say "this out-dir already holds a decided run (--force to redo):"
        cat "$VERDICT"; exit "$(sed -n 's/^exit_status: *//p' "$VERDICT" | head -1)"
    elif [ "$RESUME" = 0 ]; then
        say "this out-dir holds an unfinished run (--resume to continue):"
        cat "$VERDICT"; exit 1
    fi
    mv -f -- "$VERDICT" "$VERDICT.prev" 2>/dev/null
fi

if [ "$need_plan" = 1 ]; then
    if [ -f "$RESULTS" ]; then          # never mix cube ids of two splits
        mv -f -- "$RESULTS" "$RESULTS.prev-$(date +%Y%m%d-%H%M%S)" 2>/dev/null
    fi
    plan_args=(plan --base "$BASE" --out-dir "$OUTDIR")
    if [ -n "$VARS" ]; then
        plan_args+=(--vars "$VARS")
    else
        { [ "$K" -ge 1 ]; } 2>/dev/null || fail "give --k K (or --vars)"
        plan_args+=(--k "$K" --pool "$POOL" --order "$ORDER")
        [ "$OCC" = 1 ] && plan_args+=(--occ)
    fi
    say "planning: $PY $SPLITTER ${plan_args[*]}"
    "$PY" "$SPLITTER" "${plan_args[@]}" || fail "c2c_split.py plan failed"
fi

# shellcheck disable=SC1090
set +u; . "$PLAN_ENV"; set -u
NVARS=$C2C_NVARS
NCLAUSES=$C2C_NCLAUSES
NCUBES=$C2C_NCUBES
K=$C2C_K
BODY_START=$C2C_BODY_START
# read the base through the caller's path (verified by sha256 below); the path
# recorded in plan.env is provenance only and may be spelled differently
BASE_ABS=$want_base
[ -f "$BASE_ABS" ] || fail "no such file: $BASE_ABS"
[ "$C2C_XOR_LINES" = 0 ] || fail "$BASE_ABS holds $C2C_XOR_LINES 'x' XOR line(s), \
which a plain solver cannot read; convert it first:
    python3 scripts/xor2cnf.py '$BASE_ABS' '$BASE_ABS.plain.cnf'"

if [ "$VERIFY_SHA" = 1 ] && [ -n "${C2C_SHA256:-}" ] && command -v sha256sum >/dev/null 2>&1; then
    say "verifying the base CNF against the plan (sha256) ..."
    # stdin form: no filename escaping (sha256sum prefixes a backslash when the
    # path contains one, e.g. on Windows/MSYS)
    got=$(sha256sum < "$BASE_ABS" | awk '{print $1}')
    [ "$got" = "$C2C_SHA256" ] || fail "the base CNF changed since the plan was \
made; re-plan with --force
   plan: $C2C_SHA256
   file: $got"
fi

if [ "$MATERIALIZE" = 1 ] && [ "$DISK_CHECK" = 1 ] && command -v df >/dev/null 2>&1; then
    av=$(df -Pk -- "$OUTDIR" 2>/dev/null | awk 'NR==2{print $4}')
    needkb=$(( JOBS * (C2C_BYTES / 1024 + 1024) ))
    if [ -n "$av" ] && [ "$av" -lt "$needkb" ]; then
        say "WARNING: $((av / 1024)) MiB free in $OUTDIR, --materialize --jobs $JOBS \
needs ~$((needkb / 1024)) MiB; drop --jobs, drop --materialize, or pass --no-disk-check"
    fi
fi

BASE_SHA_SHORT=$(printf '%s' "${C2C_SHA256:-none}" | cut -c1-16)
say "base      : $BASE_ABS ($NVARS vars, $NCLAUSES clauses, sha $BASE_SHA_SHORT)"
say "split     : k=$K -> $NCUBES cubes, branch vars: $C2C_VARS (kissat header per cube: $((NCLAUSES + K)) clauses)"
say "solver    : $SOLVER $SOLVER_ARGS"
say "jobs      : $JOBS"
[ "$TIMEOUT" -gt 0 ] && say "timeout   : ${TIMEOUT}s per cube"
[ "$LRAT" = 1 ] && say "proofs    : enabled, template '$PROOF_TEMPLATE' -> $PROOFDIR"

# ---------------------------------------------------------------------------
# 2. worker
# ---------------------------------------------------------------------------
emit_cnf() {                      # $1 = cube literals; writes a CNF to stdout
    printf 'p cnf %s %s\n' "$NVARS" "$((NCLAUSES + K))"
    local l
    for l in $1; do printf '%s 0\n' "$l"; done
    tail -n +"$BODY_START" -- "$BASE_ABS"
}

solver_pid=0
on_term() {
    if [ "$solver_pid" -gt 0 ] 2>/dev/null; then
        kill -TERM "$solver_pid" 2>/dev/null
    fi
    exit 143
}

record() {                        # id lits status rc elapsed log proof
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
        "$(date '+%Y-%m-%d %H:%M:%S')" "$1" "$2" "$3" "$4" "$5" "$6" "${7:--}" \
        >> "$RESULTS"
}

run_one() {
    local id="$1" lits="$2"
    local logf="$LOGDIR/cube_$id.log"
    local statf="$STATDIR/cube_$id.status"
    local pf="-" cnfpath="" rc=0 st t0 t1 el sline
    local -a cmd=() pa=() ap=()

    t0=$(date +%s)
    if [ -n "$SOLVER_ARGS" ]; then
        read -r -a pa <<< "$SOLVER_ARGS"
        cmd+=("${pa[@]}")
    fi
    if [ "$TIMEOUT" -gt 0 ]; then
        cmd=(timeout --signal=TERM --kill-after=30 "$TIMEOUT" "$SOLVER" "${cmd[@]}")
    else
        cmd=("$SOLVER" "${cmd[@]}")
    fi

    if [ "$MATERIALIZE" = 1 ]; then
        cnfpath="$TMPDIR_/cube_$id.cnf"
        ap=(apply --plan "$PLAN_JSON" --cube "$id" --out "$cnfpath")
        [ "$SIMPLIFY" = 1 ] && ap+=(--simplify)
        if ! "$PY" "$SPLITTER" "${ap[@]}" >> "$logf" 2>&1; then
            record "$id" "$lits" MATERIALIZE_FAIL 2 0 "$logf" -
            echo MATERIALIZE_FAIL > "$statf"
            say "cube $id MATERIALIZE_FAIL -- see $logf"
            return 2
        fi
    fi

    if [ "$LRAT" = 1 ]; then
        pf="$PROOFDIR/cube_$id.lrat"
        local arg=${PROOF_TEMPLATE//\{proof\}/$pf}
        arg=${arg//\{cnf\}/$cnfpath}
        read -r -a pa <<< "$arg"
        cmd+=("${pa[@]}")
    fi
    [ -n "$cnfpath" ] && cmd+=("$cnfpath")

    if [ "$DRY" = 1 ]; then
        printf 'cube %-4s lits: %-28s %s\n' \
            "$id" "$lits" "${cmd[*]} ${cnfpath:-<CNF on stdin>}"
        echo DRY > "$statf"
        return 0
    fi

    trap on_term TERM INT
    if [ -n "$cnfpath" ]; then
        "${cmd[@]}" > "$logf" 2>&1 &
    else
        emit_cnf "$lits" | "${cmd[@]}" > "$logf" 2>&1 &
    fi
    solver_pid=$!
    printf '%s\n' "$solver_pid" > "$STATDIR/cube_$id.pid"
    wait "$solver_pid"
    rc=$?
    solver_pid=0
    trap - TERM INT

    t1=$(date +%s); el=$(( t1 - t0 ))
    sline=$(awk '/^s[ \t]/{print $2; exit}' "$logf" 2>/dev/null)
    case "$sline" in
        SATISFIABLE)   st=SAT ;;
        UNSATISFIABLE) st=UNSAT ;;
        UNKNOWN)       st=UNKNOWN ;;
        *) case "$rc" in
               10)  st=SAT ;;
               20)  st=UNSAT ;;
               124|137) st=TIMEOUT ;;
               0)   st=UNKNOWN ;;
               *)   st=ERROR ;;
           esac ;;
    esac

    if [ "$LRAT" = 1 ] && [ "$st" = UNSAT ] && [ ! -s "$pf" ]; then
        say "WARNING: cube $id is UNSAT but no proof appeared at $pf -- check \
--proof-template against \"$SOLVER --help | grep -i lrat\""
        pf="$pf.MISSING"
    fi
    if [ "$LRAT" = 1 ] && [ "$st" != UNSAT ]; then
        pf="-"
    fi

    record "$id" "$lits" "$st" "$rc" "$el" "$logf" "$pf"
    printf '%s\n' "$st" > "$statf"
    say "cube $id  $(printf '%-7s' "$st") ${el}s  [$lits]"

    if [ "$st" = SAT ] && [ ! -f "$SATMARK" ]; then
        printf '%s\t%s\t%s\n' "$id" "$lits" "$logf" > "$SATMARK"
        cp -- "$logf" "$OUTDIR/SAT.model" 2>/dev/null
        if [ "${C2C_P:-0}" -gt 0 ] 2>/dev/null; then
            if "$PY" "$SPLITTER" word --plan "$PLAN_JSON" --cube "$id" \
                   --solver-out "$logf" > "$OUTDIR/SAT.word" 2> "$OUTDIR/SAT.word.err"; then
                say "SAT word witness -> $OUTDIR/SAT.word"
            fi
        else
            say "no word layout for this CNF; model in $OUTDIR/SAT.model"
        fi
    fi
    if [ "$MATERIALIZE" = 1 ] && [ "$KEEP_TMP" = 0 ] && [ "$LRAT" = 0 ]; then
        rm -f -- "$cnfpath"
    fi
    return 0
}

# ---------------------------------------------------------------------------
# 3. schedule
# ---------------------------------------------------------------------------
if [ ! -f "$RESULTS" ]; then
    printf 'started_at\tcube\tlits\tstatus\texit\tseconds\tlog\tproof\n' \
        > "$RESULTS"
fi
printf '# %s start: %s cubes, k=%s, vars=%s, solver=%s %s\n' \
    "$(date '+%Y-%m-%d %H:%M:%S')" "$NCUBES" "$K" "$C2C_VARS" "$SOLVER" \
    "$SOLVER_ARGS" >> "$RESULTS"

declare -A DONE=()
if [ "$RESUME" = 1 ] && [ -f "$RESULTS" ]; then
    while IFS=$'\t' read -r _ts cid _lits cst _rest; do
        case "${cid:-}" in ''|*[!0-9]*) continue ;; esac
        [ "$cst" = UNSAT ] || continue
        DONE[$cid]=1
    done < <(tac -- "$RESULTS" 2>/dev/null || cat -- "$RESULTS")
    say "--resume: $(( ${#DONE[@]} )) cube(s) already UNSAT, will be skipped"
fi

CUBE_ID=(); CUBE_LITS=()
while IFS=$'\t' read -r cid clits; do
    case "${cid:-}" in ''|*[!0-9]*) continue ;; esac
    case "${DONE[$cid]:-0}" in 1) continue ;; esac
    CUBE_ID+=("$cid"); CUBE_LITS+=("$clits")
done < "$CUBES_TSV"
TODO=${#CUBE_ID[@]}
say "todo      : $TODO cube(s) on $JOBS job(s)"

if [ "$DRY" = 1 ]; then
    say "dry run: nothing will be solved"
    i=0
    while [ "$i" -lt "$TODO" ]; do
        run_one "${CUBE_ID[$i]}" "${CUBE_LITS[$i]}"
        i=$((i + 1))
    done
    say "dry run done: $TODO command line(s)"
    exit 0
fi

PIDS=()
live() {
    local n=0 p
    for p in "${PIDS[@]}"; do
        kill -0 "$p" 2>/dev/null && n=$((n + 1))
    done
    printf '%s' "$n"
}
stop_children() {
    local p
    for p in "${PIDS[@]}"; do kill -TERM "$p" 2>/dev/null; done
    for p in "${PIDS[@]}"; do wait "$p" 2>/dev/null; done
    PIDS=()
}
trap 'say "interrupted -- recording what finished"; stop_children' INT TERM

# dynamic pool needs `wait -n` (bash >= 4.3); otherwise fall back to waves
HAS_WAITN=0
if [ "${BASH_VERSINFO[0]:-0}" -gt 4 ] || \
   { [ "${BASH_VERSINFO[0]:-0}" -eq 4 ] && [ "${BASH_VERSINFO[1]:-0}" -ge 3 ]; }; then
    HAS_WAITN=1
else
    say "note: bash $BASH_VERSION has no 'wait -n'; scheduling in waves of $JOBS"
fi

if [ "$TODO" -gt 0 ] && [ "$HAS_WAITN" = 1 ]; then
    launched=0
    while :; do
        if [ ! -f "$SATMARK" ]; then
            while [ "$launched" -lt "$TODO" ] && [ "$(live)" -lt "$JOBS" ]; do
                run_one "${CUBE_ID[$launched]}" "${CUBE_LITS[$launched]}" &
                PIDS+=("$!")
                launched=$((launched + 1))
            done
        fi
        [ "$(live)" -eq 0 ] && break
        wait -n 2>/dev/null
        rc=$?
        if [ -f "$SATMARK" ]; then
            say "SAT cube found -- stopping the remaining cube(s)"
            stop_children
            break
        fi
        if [ "$rc" = 127 ] && [ "$(live)" -eq 0 ]; then
            break
        fi
    done
elif [ "$TODO" -gt 0 ]; then
    # wave mode: exact multiples of $JOBS for k >= 4 on 16 cores
    launched=0
    while [ "$launched" -lt "$TODO" ]; do
        j=0
        while [ "$j" -lt "$JOBS" ] && [ "$launched" -lt "$TODO" ] \
              && [ ! -f "$SATMARK" ]; do
            run_one "${CUBE_ID[$launched]}" "${CUBE_LITS[$launched]}" &
            PIDS+=("$!")
            launched=$((launched + 1))
            j=$((j + 1))
        done
        wait
        PIDS=()
        [ -f "$SATMARK" ] && break
    done
fi

# ---------------------------------------------------------------------------
# 4. aggregate -- the only place a parent verdict is produced
# ---------------------------------------------------------------------------
n_unsat=0; n_sat=0; n_unk=0; n_err=0
seen_ids="|"
if [ -f "$RESULTS" ]; then
    while IFS=$'\t' read -r _ts cid _lits cst _rest; do
        case "${cid:-}" in ''|*[!0-9]*) continue ;; esac
        case "$seen_ids" in *"|$cid|"*) continue ;; esac   # last line wins
        seen_ids="$seen_ids$cid|"
        case "$cst" in
            UNSAT)   n_unsat=$((n_unsat + 1)) ;;
            SAT)     n_sat=$((n_sat + 1)) ;;
            UNKNOWN|TIMEOUT) n_unk=$((n_unk + 1)) ;;
            *)       n_err=$((n_err + 1)) ;;
        esac
    done < <(tac -- "$RESULTS" 2>/dev/null || cat -- "$RESULTS")
fi
n_missing=$(( NCUBES - (n_unsat + n_sat + n_unk + n_err) ))

{
    echo "# Cube-and-Conquer verdict"
    echo "generated_at:   $(date '+%Y-%m-%d %H:%M:%S')"
    echo "base:           $BASE_ABS"
    echo "base_sha256:    ${C2C_SHA256:-unknown}"
    echo "k / branch vars: $K / $C2C_VARS"
    echo "cubes:          $NCUBES"
    echo "unsat:          $n_unsat"
    echo "sat:            $n_sat"
    echo "unknown:        $n_unk"
    echo "error:          $n_err"
    echo "not_started:    $n_missing"
    echo "solver:         $SOLVER $SOLVER_ARGS"
    echo "results_log:    $RESULTS"
} > "$VERDICT"

if [ "$n_sat" -gt 0 ]; then
    satcube=$(cut -f1 "$SATMARK" 2>/dev/null)
    {
        echo "verdict:        SATISFIABLE (parent CNF)"
        echo "argument:       a model of (F AND cube_i) is literally a model of F,"
        echo "                so one SAT cube decides the parent."
        echo "witness_cube:   $satcube"
        echo "witness:        SAT.model (solver output), SAT.word (word bitstring)"
        echo "exit_status:    10"
    } >> "$VERDICT"
    say "VERDICT SATISFIABLE (parent) from cube $satcube"
    sed 's/^/  /' "$VERDICT"
    exit 10
fi

if [ "$n_unsat" -eq "$NCUBES" ]; then
    {
        echo "verdict:        UNSATISFIABLE (parent CNF)"
        echo "argument:       all $NCUBES cubes of a k=$K split are UNSAT.  The"
        echo "                cubes are pairwise disjoint and exhaustive for any"
        echo "                formula (F == OR_i (F AND cube_i)), hence F is UNSAT."
        echo "                Re-check the split:  $PY $SPLITTER verify --plan $PLAN_JSON"
        echo "trust_boundary: $SOLVER's verdict on each cube, nothing else."
        if [ "$LRAT" = 1 ]; then
            echo "proofs:         $PROOFDIR/cube_<id>.lrat (one per cube)"
            echo "                check with cake_lpr / drat-trim; see c2c_plan.md sec. 7"
        fi
        echo "exit_status:    20"
    } >> "$VERDICT"
    say "VERDICT UNSATISFIABLE (parent): all $NCUBES cubes UNSAT"
    sed 's/^/  /' "$VERDICT"
    exit 20
fi

{
    echo "verdict:        INCOMPLETE (nothing is claimed)"
    echo "reason:         $n_unsat/$NCUBES UNSAT, $n_unk unknown/timeout,"
    echo "                $n_err error, $n_missing not started."
    echo "next:           rerun the same command with --resume (UNSAT cubes are"
    echo "                skipped), or raise --timeout / --jobs."
    echo "exit_status:    1"
} >> "$VERDICT"
say "VERDICT INCOMPLETE: $n_unsat/$NCUBES UNSAT, $n_unk unknown, $n_err error, $n_missing missing"
sed 's/^/  /' "$VERDICT"
exit 1
