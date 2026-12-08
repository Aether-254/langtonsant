#!/usr/bin/env bash
# =============================================================================
# run_job3.sh -- Daytona Job #3 turnkey launcher
#
#   Front A : n = 8,10,12 even constant-flow matched blocks -- SAT encoding,
#             solver-driven enumeration, structured sampling, and the exact
#             exhaustive sweep at n = 8 (round-213/215 spatial + beta +
#             secondary analysis).
#   Front D : wide Bellman-Ford tight-potential threshold scan H_graph(a,b)
#             for all coprime 1 <= b < a <= 60 with 2b < a, plus the
#             candidate closed-form tests for q = 2,3,4,5.
#
# Everything is written under $OUT (default /root/sat/job3):
#
#   $OUT/logs/                       one log per step (tee'd to stdout)
#   $OUT/job3_front_d_wide.{csv,md,json}
#   $OUT/job3_front_a_sat_*.{json,md}
#   $OUT/job3_front_a_sat_candidates.csv
#   $OUT/SUMMARY.md                  condensed result digest
#
# Usage
# -----
#   ./run_job3.sh                     # full run, all defaults
#   JOBS=16 ./run_job3.sh             # pin the worker count
#   STEPS="frontd" ./run_job3.sh      # only the Front D scan
#   STEPS="fronta counts" ./run_job3.sh
#   STRICT=1 ./run_job3.sh            # abort on the first failing step
#   DRY_RUN=1 ./run_job3.sh           # print the plan, run nothing
#   SKIP_APT=1 ./run_job3.sh          # never try to install a SAT solver
#
# Environment
# -----------
#   OUT      output root                       (default /root/sat/job3)
#   JOBS     parallel workers                  (default: nproc)
#   AMAX     Front D largest a                 (default 60)
#   NS       Front A block lengths             (default "8 10 12")
#   SIGMAS   Front A parity states             (default "0")
#   TRIALS10 / TRIALS12   sampling budgets     (default 3000000 / 600000)
#   SAT_LIMIT / SAT_ROUNDS / SAT_PER_ROUND     SAT budgets (2000 / 400 / 200)
#   EXH_MAX  max blocks for an exhaustive run  (default 20000000)
#   EXH_BUDGET  seconds for the n=8 exhaustive sweep (0 = no cap)
#   STEPS    subset of: pre frontd counts exhaustive sample sat summary
#   STRICT   abort on first failure (default 0)
#   DRY_RUN  print only (default 0)
#   SKIP_APT do not attempt solver installation (default 0)
#
# The launcher never edits the repository: it only runs the two new scripts in
# the directory holding this file and writes into $OUT.
# =============================================================================
set -Eeuo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT="${OUT:-/root/sat/job3}"
LOGS="$OUT/logs"
JOBS="${JOBS:-$( (command -v nproc >/dev/null && nproc) || echo 4 )}"
AMAX="${AMAX:-60}"
NS="${NS:-8 10 12}"
SIGMAS="${SIGMAS:-0}"
TRIALS10="${TRIALS10:-3000000}"
TRIALS12="${TRIALS12:-600000}"
SAT_LIMIT="${SAT_LIMIT:-2000}"
SAT_ROUNDS="${SAT_ROUNDS:-400}"
SAT_PER_ROUND="${SAT_PER_ROUND:-200}"
EXH_MAX="${EXH_MAX:-20000000}"
EXH_BUDGET="${EXH_BUDGET:-0}"
STEPS="${STEPS:-pre frontd counts exhaustive sample sat summary}"
STRICT="${STRICT:-0}"
DRY_RUN="${DRY_RUN:-0}"
SKIP_APT="${SKIP_APT:-0}"
PY="${PY:-python3}"

FRONT_D="$HERE/job3_front_d_wide.py"
FRONT_A="$HERE/job3_front_a_sat.py"

mkdir -p "$OUT" "$LOGS"
START_TS="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
START_EPOCH="$(date +%s)"
FAILED_STEPS=()

# ------------------------------------------------------------------ helpers
say()  { printf '%s\n' "$*"; }
hr()   { printf '%s\n' "------------------------------------------------------------"; }

step_enabled() {
  local want="$1" s
  for s in $STEPS; do [[ "$s" == "$want" ]] && return 0; done
  return 1
}

# run_step <name> <cmd...>  -- logs to $LOGS/<name>.log, tee to stdout
run_step() {
  local name="$1"; shift
  local log="$LOGS/$name.log"
  hr
  say ">>> step '$name'  ($(date -u +%H:%M:%SZ))"
  say "    log: $log"
  if [[ "$DRY_RUN" == "1" ]]; then
    say "    [dry-run] $*"
    return 0
  fi
  local rc=0
  set +e
  ( "$@" ) 2>&1 | tee "$log"
  rc=${PIPESTATUS[0]}
  set -e
  if [[ $rc -ne 0 ]]; then
    say "!!! step '$name' exited with $rc"
    FAILED_STEPS+=("$name(rc=$rc)")
    if [[ "$STRICT" == "1" ]]; then
      say "STRICT=1: aborting"
      exit "$rc"
    fi
  else
    say "<<< step '$name' ok"
  fi
  return 0
}

need_file() {
  if [[ ! -f "$1" ]]; then
    say "FATAL: missing $1" >&2
    exit 1
  fi
}

# ------------------------------------------------------- step 0: preflight
step_pre() {
  say "== environment =="
  say "date (utc)   : $START_TS"
  say "host         : $(uname -a 2>/dev/null || echo unknown)"
  say "cwd/scripts  : $HERE"
  say "out          : $OUT"
  say "cores        : $JOBS"
  say "python       : $($PY -V 2>&1)"
  if command -v free >/dev/null; then say "memory       : $(free -g | awk '/^Mem:/{print $2" GiB total, "$7" GiB available"}')"; fi
  if [[ -f /proc/cpuinfo ]]; then
    say "model name   : $(awk -F: '/model name/{print $2; exit}' /proc/cpuinfo | sed 's/^ //')"
  fi
  say ""
  say "== SAT solvers =="
  local s found=0
  for s in cadical kissat minisat cryptominisat5 glucose; do
    if command -v "$s" >/dev/null; then say "  found: $(command -v "$s")"; found=1; fi
  done
  if [[ $found -eq 0 ]]; then
    say "  no solver on PATH"
    if [[ "$SKIP_APT" != "1" ]] && command -v apt-get >/dev/null; then
      say "  trying: apt-get install -y cadical kissat  (SKIP_APT=1 to skip)"
      if [[ "$DRY_RUN" != "1" ]]; then
        (apt-get update -qq && apt-get install -y --no-install-recommends \
           cadical kissat) || say "  apt install failed (harmless: sample mode still works)"
      fi
      for s in cadical kissat; do
        command -v "$s" >/dev/null && say "  now found: $(command -v "$s")"
      done
    else
      say "  skipping installation; --mode sample remains fully functional"
    fi
  fi
  say ""
  say "== script checksums =="
  (sha256sum "$FRONT_D" "$FRONT_A" 2>/dev/null || echo "sha256sum unavailable")
  say ""
  say "== syntax gate =="
  "$PY" -m py_compile "$FRONT_D" "$FRONT_A"
  say "py_compile: ok"
  say ""
  say "== self-tests =="
  "$PY" "$FRONT_D" --selftest
  JOB3_SAT_SELFTEST="${JOB3_SAT_SELFTEST:-1}" "$PY" "$FRONT_A" --selftest
}

# ------------------------------------------------------ step 1: Front D wide
step_frontd() {
  "$PY" "$FRONT_D" --amax "$AMAX" -j "$JOBS" --outdir "$OUT"
}

# -------------------------------------------- step 2: Front A exact counts
step_counts() {
  # shellcheck disable=SC2086
  "$PY" "$FRONT_A" --mode counts --n $NS --outdir "$OUT"
}

# --------------------------------- step 3: Front A exhaustive (n = 8 only)
step_exhaustive() {
  local n budget_args=()
  for n in $NS; do
    if [[ "$n" -gt 8 ]]; then
      say "skipping exhaustive n=$n (space is 4.5e8 / 7.0e10 blocks; use sample+sat)"
      continue
    fi
    [[ "$EXH_BUDGET" != "0" ]] && budget_args=(--budget-seconds "$EXH_BUDGET")
    # shellcheck disable=SC2086
    "$PY" "$FRONT_A" --mode exhaustive --n "$n" --sigma $SIGMAS \
      -j "$JOBS" --shards 512 --max-exhaustive "$EXH_MAX" \
      ${budget_args[@]+"${budget_args[@]}"} --outdir "$OUT"
  done
}

# ------------------------------------------- step 4: Front A bulk sampling
step_sample() {
  local n trials
  for n in $NS; do
    case "$n" in
      8)  trials=$(( TRIALS10 / 3 )) ;;
      10) trials="$TRIALS10" ;;
      12) trials="$TRIALS12" ;;
      *)  trials=$(( TRIALS12 / 2 )) ;;
    esac
    # shellcheck disable=SC2086
    "$PY" "$FRONT_A" --mode sample --n "$n" --sigma $SIGMAS \
      --trials "$trials" -j "$JOBS" --seed 20260119 --outdir "$OUT"
  done
}

# ------------------------------------------------- step 5: Front A SAT runs
step_sat() {
  local n
  for n in $NS; do
    # shellcheck disable=SC2086
    "$PY" "$FRONT_A" --mode sat --n "$n" --sigma $SIGMAS \
      --limit "$SAT_LIMIT" -j "$JOBS" --outdir "$OUT"
    # shellcheck disable=SC2086
    "$PY" "$FRONT_A" --mode sat-sample --n "$n" --sigma $SIGMAS \
      --rounds "$SAT_ROUNDS" --per-round "$SAT_PER_ROUND" -j "$JOBS" \
      --outdir "$OUT"
  done
}

# --------------------------------------------------------- step 6: summary
step_summary() {
  "$PY" - "$OUT" "$START_TS" "$JOBS" "$AMAX" "$NS" "$SIGMAS" <<'PYEOF'
import glob, json, os, sys, time

out, start_ts, jobs, amax, ns, sigmas = sys.argv[1:7]
L = []
A = L.append
A("# Daytona Job #3 -- result digest")
A("")
A("started (utc): %s   generated (utc): %s" %
  (start_ts, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
A("cores: %s   Front D amax: %s   Front A n: %s   sigmas: %s" % (jobs, amax, ns, sigmas))
A("")

# ---- Front D
fd = os.path.join(out, "job3_front_d_wide.json")
A("## Front D (wide tight-potential threshold scan)")
A("")
if os.path.exists(fd):
    d = json.load(open(fd))
    m = d["meta"]
    A("- pairs scanned: **%d** (a <= %s, 2b < a, coprime) in %ss wall / %ss cpu"
      % (m["n_pairs"], m["amax"], m["wall_seconds"], m["cpu_seconds"]))
    A("- all thresholds finite: %s; inconsistency monotone in H: %s; "
      "every first obstruction is a drift multiple: %s"
      % (m["all_finite"], m["all_monotone"], m["all_drift_multiple"]))
    rows = d["rows"]
    A("- H_graph range: %s .. %s; H_graph = 2a for %d/%d pairs"
      % (min(r["h_graph"] for r in rows), max(r["h_graph"] for r in rows),
         sum(1 for r in rows if r["h_graph"] == 2 * r["a"]), len(rows)))
    A("")
    A("### Candidate closed-form tests (exact matches over the scanned range)")
    A("")
    A("| candidate | statement | matches | mismatches |")
    A("|---|---|---:|---:|")
    for c in d["candidates"]:
        A("| `%s` | %s | %d/%d | %d |"
          % (c["name"], c["statement"].replace("|", "\\|"),
             c["matches"], c["total"], c["mismatches"]))
    A("")
    res = [c for c in d["candidates"] if c.get("residue_table")]
    if res:
        A("### Residue tables `H - 2a` vs `r = a mod 2b` (well-defined for every b)")
        A("")
        for c in res:
            A("- `b=%s` well-defined=%s : %s"
              % (c["q"], c["residue_well_defined"],
                 ", ".join("%s:%s" % (k, v) for k, v in
                           sorted(c["residue_table"].items(), key=lambda kv: int(kv[0])))))
        A("")
    s = d.get("search") or {}
    if s:
        A("- bounded expression search: exact single-expression fit = **%s**"
          % s.get("exact"))
        for miss, expr in (s.get("search_candidates") or [])[:3]:
            A("  - %d mismatches: `%s`" % (miss, expr))
        A("")
else:
    A("_missing %s_" % fd)
    A("")

# ---- Front A
A("## Front A (even constant-flow matched blocks)")
A("")
for path in sorted(glob.glob(os.path.join(out, "job3_front_a_sat_*.json"))):
    d = json.load(open(path))
    if "count_tables" in d:
        A("### exact combinatorial counts (`%s`)" % os.path.basename(path))
        A("")
        A("| n | sigma | matched | matched + constant flow |")
        A("|---:|---:|---:|---:|")
        for t in d["count_tables"]:
            A("| %d | %d | %d | %d |" % (t["n"], t["sigma"], t["matched_blocks"],
                                         t["matched_constant_flow_blocks"]))
        A("")
        continue
    A("### `%s`" % os.path.basename(path))
    A("")
    A("| n | sigma | mode | analysed | of space | spatial_sat | survive both (b)&(c) | survive exactly one | survive neither |")
    A("|---:|---:|---|---:|---:|---:|---:|---:|---:|")
    for r in d.get("results", []):
        v = r.get("survivor_counts") or {}
        A("| %s | %s | %s | %d | %s | %d | %d | %d | %d |"
          % (r.get("n"), r.get("sigma"), r.get("mode"), r.get("cards_analyzed", 0),
             r.get("blocks_in_space", "?"),
             (r.get("status_counts") or {}).get("spatial_sat", 0),
             v.get("both", 0), v.get("exactly_one", 0), v.get("neither", 0)))
    A("")
    for r in d.get("results", []):
        cands = [c for c in (r.get("candidates") or []) if c.get("survives_both")]
        if not cands:
            continue
        A("#### joint survivors at n=%s (mode %s), first %d of %d"
          % (r.get("n"), r.get("mode"), min(5, len(cands)), len(cands)))
        A("")
        for c in cands[:5]:
            A("```")
            A("slope %s  defect %s  cuts %s  tight_edges %s  beta_conflicts %s  secondary %s"
              % (c.get("slope"), c.get("defect"), c.get("cuts"),
                 c.get("tight_edges"), c.get("beta_conflicts"),
                 c.get("secondary_feasible")))
            for row in c["B"]:
                A("  " + "".join(map(str, row)))
            A("```")
            A("")

A("## Notes")
A("")
A("- Front D thresholds are exact integer computations (no floats, no numerics).")
A("- Front A `survive both (b)&(c)` is a215's `joint_sat`; `survive (b) or (c)` "
  "counts one-obstruction escapes too, so both readings are recorded.")
A("- Only `--mode exhaustive` gives exhaustive counts; `sample`/`sat` rows are "
  "budget-limited evidence, stated with the fraction of the space covered.")
A("")
text = "\n".join(L) + "\n"
with open(os.path.join(out, "SUMMARY.md"), "w", encoding="utf-8") as f:
    f.write(text)
print(text)
PYEOF
}

# ------------------------------------------------------------------- main
say "Daytona Job #3 launcher"
say "  scripts : $FRONT_D"
say "            $FRONT_A"
say "  out     : $OUT"
say "  steps   : $STEPS"
say "  cores   : $JOBS"
[[ "$DRY_RUN" == "1" ]] && say "  DRY RUN"

need_file "$FRONT_D"
need_file "$FRONT_A"

step_enabled pre        && run_step pre         step_pre
step_enabled frontd     && run_step frontd      step_frontd
step_enabled counts     && run_step counts      step_counts
step_enabled exhaustive && run_step exhaustive  step_exhaustive
step_enabled sample     && run_step sample      step_sample
step_enabled sat        && run_step sat         step_sat
step_enabled summary    && run_step summary     step_summary

true

END_EPOCH="$(date +%s)"
hr
say "total wall time: $(( END_EPOCH - START_EPOCH )) s"
if [[ ${#FAILED_STEPS[@]} -gt 0 ]]; then
  say "failed steps: ${FAILED_STEPS[*]}"
  say "partial results are still in $OUT (see SUMMARY.md)"
  exit 1
fi
say "all steps ok"
say "digest: $OUT/SUMMARY.md"
exit 0
