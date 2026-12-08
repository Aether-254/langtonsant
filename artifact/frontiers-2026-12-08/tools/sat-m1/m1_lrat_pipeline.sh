#!/usr/bin/env bash
# =============================================================================
#  m1_lrat_pipeline.sh
#
#  Paper Milestone M1 — certified LRAT UNSAT pipeline for the bounded-box
#  "no periodic tail" instances  sweepL_P.cnf  (P = 38 40 42 44 46 48 by default).
#
#  Chain produced for every period P:
#
#      scripts/periodic_sat.py  --free-start --plain
#            -> work/cnf/sweepL_P.cnf                     (DIMACS, plain CNF)
#            -> cadical --lrat [-–no-binary]              -> work/lrat/P.lrat[.bin]
#            -> cake_lpr   (CakeML-verified LRAT/LPR checker,  x64 asm)
#            -> work/zst/P.lrat.zst                       (zstd)
#            -> m1_cert_ledger.md   +   m1_cert_ledger.jsonl  +  .sha256
#
#  Every row records: CNF SHA256, LRAT SHA256, compressed SHA256, solver and
#  checker wall times, proof size, exit codes, and — critically — the box and
#  drift that the instance was generated with, plus whether that box is
#  *complete* for the period (see "HONESTY" below).
#
#  ---------------------------------------------------------------------------
#  HONESTY / SCOPE (read before quoting the ledger)
#
#  `periodic_sat.py` fixes the drift to v = (-2,-2) (i.e. du = -4, dz = 0) and
#  uses one-hot positions inside a bounded box z in [-ZMAX,ZMAX],
#  u in [UMIN,UMAX].  Therefore an UNSAT result certifies
#
#     "no phase word of period P and drift (-2,-2) whose P visits all lie
#      inside the box is colour-consistent"
#
#  and it does NOT certify  ¬ ConsistentWord P w  (the Lean predicate), because
#  (a) words whose orbit leaves the box are not represented, and
#  (b) non-diagonal drifts are not represented.
#  The historical Day-14 sweep used the small box  z[-10,10] u[-20,12]
#  ("M1_BOX=small"), which is NOT complete for P > 20 (it satisfies the box
#  constraints only while P/2 <= 10).
#  A box that IS complete for period P needs  ZMAX >= P/2, UMIN <= -(P/2+2),
#  UMAX >= P/2-2  ("M1_BOX=complete"); that is much harder to solve but is the
#  only setting that supports the paper-level claim.  The ledger emits a
#  `box complete?` column and an automatic WARNING block so that a partial-box
#  row can never be silently quoted as a theorem.
#  ---------------------------------------------------------------------------
#
#  Tested against:  CaDiCaL 3.1.0 (rel-3.1.0), cake_lpr 033aad5 (1 Nov 2026),
#                   drat-trim lrat-check 2e3b2dc.
#  Target:          Ubuntu 22.04 / 24.04, x86-64 (Daytona VM, 192.168.1.14).
#  Idempotent:      a period already VERIFIED with the same CNF SHA256 is skipped.
#
#  Usage:
#      bash m1_lrat_pipeline.sh                 # default campaign
#      M1_PERIODS="38 40" M1_BOX=complete bash m1_lrat_pipeline.sh
#      M1_CHECKER=lrat-check M1_LRAT_FORMAT=txt bash m1_lrat_pipeline.sh
#      nohup bash m1_lrat_pipeline.sh > m1.log 2>&1 &
#
#  Exit codes: 0 all requested periods VERIFIED, 1 otherwise.
# =============================================================================

set -Eeuo pipefail
export LC_ALL=C
umask 022

# ---------------------------------------------------------------------------
# 0.  Configuration (all overridable from the environment)
# ---------------------------------------------------------------------------

SELF_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
M1_HOME="${M1_HOME:-$SELF_DIR}"

# --- instances -------------------------------------------------------------
M1_PERIODS="${M1_PERIODS:-38 40 42 44 46 48}"
M1_PS="${M1_PS:-}"                      # path to periodic_sat.py (auto-detected)
M1_BOX="${M1_BOX:-small}"               # small | complete | "<ZMAX> <UMIN> <UMAX>"
M1_GEN_EXTRA="${M1_GEN_EXTRA:---free-start --plain}"

# --- solver ----------------------------------------------------------------
CADICAL_VERSION="${CADICAL_VERSION:-rel-3.1.0}"
M1_CADICAL="${M1_CADICAL:-}"            # use a pre-built cadical instead of building
M1_LRAT_FORMAT="${M1_LRAT_FORMAT:-bin}" # bin | txt
M1_SOLVER_OPTS_EXTRA="${M1_SOLVER_OPTS_EXTRA:-}"
M1_SOLVER_TIMEOUT="${M1_SOLVER_TIMEOUT:-0}"   # seconds, 0 = unlimited
M1_NICE="${M1_NICE:-10}"

# --- checker ---------------------------------------------------------------
M1_CHECKER="${M1_CHECKER:-auto}"        # auto | cake_lpr | lrat-check
M1_CAKE_LPR="${M1_CAKE_LPR:-}"          # use a pre-built cake_lpr (skips building)
M1_LRAT_CHECK="${M1_LRAT_CHECK:-}"      # use a pre-built lrat-check (skips building)
CAKE_LPR_COMMIT="${CAKE_LPR_COMMIT:-033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2}"
CAKE_LPR_SHA_X64="${CAKE_LPR_SHA_X64:-d20ceae0d8fe973a03a1ba8db623b2594161721ab9091305ae60cd581dcc78f7}"
CAKE_LPR_SHA_ARM8="${CAKE_LPR_SHA_ARM8:-50b63e18facbf1e6a814ab4bd5c9c9175d59ba3eb271286ffaabff5499c4852b}"
DRAT_TRIM_COMMIT="${DRAT_TRIM_COMMIT:-2e3b2dc0ecf938addbd779d42877b6ed69d9a985}"
M1_CML_HEAP_MIB="${M1_CML_HEAP_MIB:-8192}"
M1_CML_STACK_MIB="${M1_CML_STACK_MIB:-1024}"
M1_CHECK_TIMEOUT="${M1_CHECK_TIMEOUT:-0}"     # seconds for the checker, 0 = unlimited

# --- storage / compression -------------------------------------------------
M1_ZSTD_LEVEL="${M1_ZSTD_LEVEL:-19}"
M1_ZSTD_THREADS="${M1_ZSTD_THREADS:-4}"
M1_KEEP_RAW="${M1_KEEP_RAW:-0}"         # 1 = keep uncompressed .lrat next to .zst
M1_KEEP_CNF="${M1_KEEP_CNF:-1}"         # 1 = keep sweepL_P.cnf (needed to re-verify)
M1_MIN_FREE_GB="${M1_MIN_FREE_GB:-8}"

# --- misc ------------------------------------------------------------------
M1_AUTO_INSTALL="${M1_AUTO_INSTALL:-1}" # apt-get install missing build deps
M1_FORCE="${M1_FORCE:-0}"               # 1 = redo already-VERIFIED periods

# --- layout ----------------------------------------------------------------
WORK="$M1_HOME/work"
CNF_DIR="$WORK/cnf"
LRAT_DIR="$WORK/lrat"
ZST_DIR="$WORK/zst"
LOG_DIR="$WORK/log"
STATE_DIR="$M1_HOME/state"
TOOLS="$M1_HOME/tools"
LEDGER_MD="$M1_HOME/m1_cert_ledger.md"
LEDGER_JSONL="$M1_HOME/m1_cert_ledger.jsonl"
LEDGER_SHA="$M1_HOME/m1_cert_ledger.sha256"
TOOLCHAIN_JSON="$STATE_DIR/toolchain.json"

mkdir -p "$CNF_DIR" "$LRAT_DIR" "$ZST_DIR" "$LOG_DIR" "$STATE_DIR" "$TOOLS"

# ---------------------------------------------------------------------------
# 1.  Small helpers
# ---------------------------------------------------------------------------

C_RED=$'\033[31m'; C_GRN=$'\033[32m'; C_YEL=$'\033[33m'; C_BLU=$'\033[36m'; C_OFF=$'\033[0m'
if [[ ! -t 1 || "${NO_COLOR:-}" != "" ]]; then
  C_RED=""; C_GRN=""; C_YEL=""; C_BLU=""; C_OFF=""
fi

ts()   { date -u +%Y-%m-%dT%H:%M:%SZ; }
log()  { printf '%s [%-5s] %s\n' "$(date -u +%H:%M:%S)" "${1}" "${*:2}" >&2; }
info() { log "info" "$@"; }
warn() { log "${C_YEL}warn${C_OFF}" "$@"; }
die()  { log "${C_RED}FATAL${C_OFF}" "$@"; exit 1; }
hr()   { printf -- '------------------------------------------------------------------------\n' >&2; }

now_epoch() { date +%s; }

have() { command -v "$1" >/dev/null 2>&1; }

sha256_of() {
  if have sha256sum; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1
  fi
}

bytes_of() { stat -c%s "$1" 2>/dev/null || stat -f%z "$1"; }

free_gb_at() {
  local out
  out="$(df -Pk "$1" 2>/dev/null | awk 'NR==2 && $4 ~ /^[0-9]+$/ {printf "%d", $4/1048576}')" || out=""
  printf '%s' "$out"
}

nproc_safe() {
  if have nproc; then nproc
  elif [[ -r /proc/cpuinfo ]]; then grep -c '^processor' /proc/cpuinfo
  else echo 2; fi
}

# fetch URL -> path  (curl, then wget; returns 1 on failure so callers can fall back)
fetch() {
  local url=$1 out=$2
  if [[ -s $out ]]; then return 0; fi
  info "downloading $url"
  rm -f "$out.part"
  if have curl; then
    if curl -fsSL --retry 2 --retry-delay 2 -o "$out.part" "$url"; then
      mv "$out.part" "$out"; return 0
    fi
  elif have wget; then
    if wget -q -O "$out.part" "$url"; then
      mv "$out.part" "$out"; return 0
    fi
  else
    warn "need curl or wget to download $url"
    return 1
  fi
  rm -f "$out.part"
  warn "download failed: $url"
  return 1
}

# json_record <outfile> key=value ...   (all values are strings)
json_record() {
  local out=$1; shift
  python3 - "$out" "$@" <<'PY'
import json, sys
out, kv = sys.argv[1], sys.argv[2:]
d = {}
for item in kv:
    k, _, v = item.partition('=')
    d[k] = v
with open(out, 'w', encoding='utf-8') as f:
    json.dump(d, f, indent=1, sort_keys=True)
    f.write('\n')
PY
}

# ---------------------------------------------------------------------------
# 2.  Preflight: commands and (optionally) packages
# ---------------------------------------------------------------------------

APT_PKGS=(build-essential gcc make curl tar python3 zstd xz-utils)

missing_pkgs() {
  local m=()
  have cc       || m+=(build-essential)
  have gcc      || m+=(gcc)
  have make     || m+=(make)
  have curl     || m+=(curl)
  have tar      || m+=(tar)
  have python3  || m+=(python3)
  have zstd     || m+=(zstd)
  have xz       || m+=(xz-utils)
  # de-duplicate
  printf '%s\n' "${m[@]:-}" | awk 'NF' | sort -u | tr '\n' ' '
}

preflight() {
  hr
  info "M1_HOME = $M1_HOME"
  local miss
  miss="$(missing_pkgs)"
  if [[ -n ${miss// /} ]]; then
    warn "missing tools/packages: $miss"
    if [[ "$M1_AUTO_INSTALL" == "1" ]] && have apt-get; then
      if sudo -n true 2>/dev/null || [[ $EUID -eq 0 ]]; then
        info "installing (apt-get): $miss"
        local SUDO=(); [[ $EUID -ne 0 ]] && SUDO=(sudo -n)
        ${SUDO[@]+"${SUDO[@]}"} apt-get update -qq || warn "apt-get update failed (continuing)"
        # shellcheck disable=SC2086
        ${SUDO[@]+"${SUDO[@]}"} env DEBIAN_FRONTEND=noninteractive apt-get install -y -qq $miss \
          || warn "apt-get install failed; will try to continue"
      else
        warn "no passwordless sudo: cannot apt-get install. Install manually:"
        warn "  sudo apt-get install -y $miss"
      fi
    fi
  fi
  have python3 || die "python3 is required"
  have curl || have wget || die "curl or wget is required"
  have tar || die "tar is required"
  have sha256sum || have shasum || die "sha256sum or shasum is required"
  # A C compiler is only needed if we actually have to build a checker.
  local need_cc=0
  case "$M1_CHECKER" in
    cake_lpr)   [[ -n "$M1_CAKE_LPR" && -x "$M1_CAKE_LPR" ]] || need_cc=1 ;;
    lrat-check) [[ -n "$M1_LRAT_CHECK" && -x "$M1_LRAT_CHECK" ]] || need_cc=1 ;;
    *)
      if [[ -n "$M1_CAKE_LPR" && -x "$M1_CAKE_LPR" ]] \
         || [[ -n "$M1_LRAT_CHECK" && -x "$M1_LRAT_CHECK" ]]; then
        need_cc=0
      else
        need_cc=1
      fi ;;
  esac
  if (( need_cc )) && ! have cc && ! have gcc; then
    die "a C compiler (gcc/cc) is required to build cake_lpr and lrat-check.
     Install build-essential, or point M1_CAKE_LPR / M1_LRAT_CHECK at pre-built binaries."
  fi
  # `nice` is pathologically slow on some non-Linux shells (e.g. MSYS); skip it there.
  NICE_CMD=()
  if [[ "$M1_NICE" != "0" ]] && have nice; then
    local n0 n1 dt
    n0="$(date +%s%N 2>/dev/null || echo 0)"
    nice -n 0 true 2>/dev/null || true
    n1="$(date +%s%N 2>/dev/null || echo 0)"
    if [[ "$n0" != "0" && "$n1" != "0" ]]; then
      dt=$(( (n1 - n0) / 1000000 ))
      if (( dt > 2000 )); then
        warn "'nice' takes ${dt} ms here; disabling priority adjustment"
      else
        NICE_CMD=( nice -n "$M1_NICE" )
      fi
    else
      NICE_CMD=( nice -n "$M1_NICE" )
    fi
  fi
  info "priority: ${NICE_CMD[*]:-none}"
  info "preflight OK  (python3 $(python3 -c 'import platform;print(platform.python_version())'))"
}

# ---------------------------------------------------------------------------
# 3.  Build / locate CaDiCaL
# ---------------------------------------------------------------------------

CADICAL=""

build_cadical() {
  if [[ -n "$M1_CADICAL" ]]; then
    [[ -x "$M1_CADICAL" ]] || die "M1_CADICAL=$M1_CADICAL is not executable"
    CADICAL="$M1_CADICAL"
    info "using pre-built cadical: $CADICAL"
    return
  fi

  local top="$TOOLS/cadical-${CADICAL_VERSION}"
  local bin="$top/build/cadical"
  if [[ -x "$bin" ]]; then
    CADICAL="$bin"; info "reusing cadical: $CADICAL"; return
  fi

  local tarball="$TOOLS/cadical-${CADICAL_VERSION}.tar.gz"
  if fetch "https://github.com/arminbiere/cadical/archive/refs/tags/${CADICAL_VERSION}.tar.gz" "$tarball"; then
    info "extracting $tarball"
    tar -xzf "$tarball" -C "$TOOLS" || warn "extraction of $tarball failed"
  fi
  [[ -d "$top" ]] || top="$(find "$TOOLS" -maxdepth 1 -type d -name 'cadical-*' 2>/dev/null | head -1)"
  if [[ -n "${top:-}" && -d "$top" ]]; then
    bin="$top/build/cadical"
    info "building cadical ${CADICAL_VERSION} in $top"
    if ( cd "$top" && ./configure >/dev/null && make -j"$(nproc_safe)" >/dev/null ) 2>>"$LOG_DIR/build_cadical.log"; then
      if [[ ! -x "$bin" ]]; then
        bin="$(find "$top" -maxdepth 3 -type f -name cadical -perm -u+x 2>/dev/null | head -1)"
      fi
    fi
  fi
  if [[ -n "${bin:-}" && -x "$bin" ]]; then
    CADICAL="$bin"
    info "built cadical: $CADICAL"
    return
  fi

  warn "could not build cadical ${CADICAL_VERSION} (see $LOG_DIR/build_cadical.log)"
  if have cadical; then
    CADICAL="$(command -v cadical)"
    warn "falling back to system cadical: $CADICAL ($("$CADICAL" --version 2>/dev/null | head -1 || echo '?'))"
    warn "the artifact is then NOT tied to ${CADICAL_VERSION}; record the version in the paper"
    return
  fi
  die "no cadical available and the build failed"
}

# ---------------------------------------------------------------------------
# 4.  Build / locate a checker
# ---------------------------------------------------------------------------

CHECKER=""          # "cake_lpr" or "lrat-check"
CAKE_LPR=""         # path to cake_lpr binary
LRAT_CHECK=""       # path to lrat-check binary
CHECKER_FLAGS=()    # extra argv prepended to the checker call

build_cake_lpr() {
  if [[ -n "$M1_CAKE_LPR" ]]; then
    [[ -x "$M1_CAKE_LPR" ]] || { warn "M1_CAKE_LPR not executable: $M1_CAKE_LPR"; return 1; }
    CAKE_LPR="$M1_CAKE_LPR"
    warn "using pre-supplied cake_lpr ($CAKE_LPR) — verified-assembly checksum NOT checked"
    return 0
  fi

  local want_arch sha
  case "$(uname -m)" in
    x86_64)        want_arch="cake_lpr.S";      sha="$CAKE_LPR_SHA_X64" ;;
    arm64|aarch64) want_arch="cake_lpr_arm8.S"; sha="$CAKE_LPR_SHA_ARM8" ;;
    *) warn "unsupported arch $(uname -m) for cake_lpr"; return 1 ;;
  esac

  local top="$TOOLS/cake_lpr-${CAKE_LPR_COMMIT}"
  local bin="$top/cake_lpr"
  if [[ -x "$bin" ]]; then CAKE_LPR="$bin"; return 0; fi

  local tarball="$TOOLS/cake_lpr-${CAKE_LPR_COMMIT}.tar.gz"
  fetch "https://codeload.github.com/tanyongkiam/cake_lpr/tar.gz/${CAKE_LPR_COMMIT}" "$tarball" \
    || return 1
  tar -xzf "$tarball" -C "$TOOLS" || return 1
  [[ -d "$top" ]] || { warn "cake_lpr source dir missing"; return 1; }

  # provenance: verify the checked-in verified-assembly checksum
  local got
  got="$(sha256_of "$top/$want_arch" 2>/dev/null || true)"
  if [[ "$got" != "$sha" ]]; then
    warn "cake_lpr $want_arch checksum MISMATCH"
    warn "  expected $sha"
    warn "  got      $got"
    warn "  refusing to build a checker whose verified assembly does not match."
    return 1
  fi
  info "cake_lpr verified-assembly checksum OK ($want_arch)"

  local cfg="-O2"
  if ( cd "$top" && make CFLAGS="$cfg" ) >>"$LOG_DIR/build_cake_lpr.log" 2>&1; then
    :
  elif ( cd "$top" && make clean >/dev/null 2>&1;
         make CFLAGS="$cfg -no-pie" ) >>"$LOG_DIR/build_cake_lpr.log" 2>&1; then
    warn "cake_lpr needed -no-pie (recorded in $LOG_DIR/build_cake_lpr.log)"
  else
    warn "cake_lpr build failed; see $LOG_DIR/build_cake_lpr.log"
    return 1
  fi

  [[ -x "$bin" ]] || { warn "cake_lpr binary missing after build"; return 1; }
  CAKE_LPR="$bin"
  return 0
}

build_lrat_check() {
  if [[ -n "$M1_LRAT_CHECK" ]]; then
    [[ -x "$M1_LRAT_CHECK" ]] || { warn "M1_LRAT_CHECK not executable: $M1_LRAT_CHECK"; return 1; }
    LRAT_CHECK="$M1_LRAT_CHECK"
    warn "using pre-supplied lrat-check ($LRAT_CHECK)"
    return 0
  fi

  local top="$TOOLS/drat-trim-${DRAT_TRIM_COMMIT}"
  local bin="$top/lrat-check"
  if [[ -x "$bin" ]]; then LRAT_CHECK="$bin"; return 0; fi

  local tarball="$TOOLS/drat-trim-${DRAT_TRIM_COMMIT}.tar.gz"
  fetch "https://codeload.github.com/marijnheule/drat-trim/tar.gz/${DRAT_TRIM_COMMIT}" "$tarball" \
    || return 1
  tar -xzf "$tarball" -C "$TOOLS" || return 1
  [[ -d "$top" ]] || { warn "drat-trim source dir missing"; return 1; }
  local cc="gcc"; have gcc || cc="cc"
  if ! ( cd "$top" && "$cc" -std=c99 -DLONGTYPE -O2 lrat-check.c -o lrat-check ) \
        >>"$LOG_DIR/build_lrat_check.log" 2>&1; then
    warn "lrat-check build failed; see $LOG_DIR/build_lrat_check.log"
    return 1
  fi
  [[ -x "$bin" ]] || return 1
  LRAT_CHECK="$bin"
  return 0
}

setup_checker() {
  local cake_ok=0 lc_ok=0
  case "$M1_CHECKER" in
    auto)
      build_cake_lpr && cake_ok=1
      if [[ $cake_ok -eq 0 ]]; then
        warn "falling back to drat-trim's lrat-check (text LRAT only)"
        build_lrat_check && lc_ok=1
      fi
      ;;
    cake_lpr)   build_cake_lpr || die "M1_CHECKER=cake_lpr but build failed" ; cake_ok=1 ;;
    lrat-check) build_lrat_check || die "M1_CHECKER=lrat-check but build failed"; lc_ok=1 ;;
    *) die "M1_CHECKER must be auto|cake_lpr|lrat-check (got '$M1_CHECKER')" ;;
  esac

  if [[ $cake_ok -eq 1 ]]; then
    CHECKER="cake_lpr"
    CHECKER_FLAGS=()
    # The 1 Nov 2026 cake_lpr release takes --CML_HEAP_SIZE/--CML_STACK_SIZE;
    # older releases used environment variables.  Detect, do not guess.
    local wh; wh="$("$CAKE_LPR" --h 2>&1 || true)"
    case "$wh" in
      *--CML_HEAP_SIZE*)
        CHECKER_FLAGS=( "--CML_HEAP_SIZE=$M1_CML_HEAP_MIB" "--CML_STACK_SIZE=$M1_CML_STACK_MIB" ) ;;
      *)
        export CML_HEAP_SIZE="$M1_CML_HEAP_MIB" CML_STACK_SIZE="$M1_CML_STACK_MIB"
        warn "cake_lpr has no --CML_HEAP_SIZE flag; using CML_HEAP_SIZE env var" ;;
    esac
    info "checker: cake_lpr ($CAKE_LPR)"
  elif [[ $lc_ok -eq 1 ]]; then
    CHECKER="lrat-check"
    CHECKER_FLAGS=()
    info "checker: lrat-check ($LRAT_CHECK)"
    if [[ "$M1_LRAT_FORMAT" == "bin" ]]; then
      warn "lrat-check reads TEXT LRAT only -> forcing M1_LRAT_FORMAT=txt"
      M1_LRAT_FORMAT="txt"
    fi
  else
    die "no LRAT checker could be built (tried cake_lpr, lrat-check)"
  fi
}

# ---------------------------------------------------------------------------
# 5.  Solver option assembly (feature-detected, so it cannot break on
#     older/newer CaDiCaL builds)
# ---------------------------------------------------------------------------

SOLVER_OPTS=()
NICE_CMD=()

# NOTE: capture the help text instead of piping into `grep -q` -- with
# `set -o pipefail` an early-exiting grep can SIGPIPE the solver and make a
# perfectly good option look unsupported.
cadical_has_opt() {
  local h
  h="$("$CADICAL" --help 2>/dev/null || true)"
  case "$h" in *"--$1="*) return 0 ;; *) return 1 ;; esac
}

build_solver_opts() {
  # NOTE: no '-n' (no-witness): in the unexpected SAT case the witness `v` lines
  # are the counterexample, so they must stay in the log.
  SOLVER_OPTS=( -q --lrat )
  if [[ "$M1_LRAT_FORMAT" == "txt" ]]; then
    SOLVER_OPTS+=( --no-binary )
  fi
  # Techniques that emit proof steps cake_lpr cannot check:
  #   factor      -> extended resolution (fresh variables)                 (3.x)
  #   cover       -> blocked-clause / ER additions
  #   instantiate -> non-RUP additions
  #   elimdef     -> semantic definitions ("kitten"), extended resolution
  # All are off by default in CaDiCaL 3.1.0; we pin them off explicitly when
  # the binary knows the option, so a future default flip cannot silently
  # produce an unverifiable proof.
  local o
  for o in factor cover instantiate elimdef; do
    if cadical_has_opt "$o"; then SOLVER_OPTS+=( "--no-$o" ); fi
  done
  if [[ -n "$M1_SOLVER_OPTS_EXTRA" ]]; then
    # shellcheck disable=SC2206
    SOLVER_OPTS+=( $M1_SOLVER_OPTS_EXTRA )
  fi
  info "solver options: ${SOLVER_OPTS[*]}"
}

# ---------------------------------------------------------------------------
# 6.  Box geometry
# ---------------------------------------------------------------------------

# box_for_period P -> "ZMAX UMIN UMAX"
box_for_period() {
  local P=$1
  case "$M1_BOX" in
    small)    echo "10 -20 12" ;;
    complete) echo "$(( P / 2 )) $(( -(P / 2 + 2) )) $(( P / 2 - 2 ))" ;;
    *[0-9]*)
      local z lo hi extra
      read -r z lo hi extra <<<"$M1_BOX" || true
      [[ "$z" =~ ^-?[0-9]+$ && "$lo" =~ ^-?[0-9]+$ && "$hi" =~ ^-?[0-9]+$ && -z "$extra" ]] \
        || die "M1_BOX must be 'small', 'complete' or '<ZMAX> <UMIN> <UMAX>' (got '$M1_BOX')"
      echo "$z $lo $hi" ;;
    *) die "M1_BOX must be 'small', 'complete' or '<ZMAX> <UMIN> <UMAX>' (got '$M1_BOX')" ;;
  esac
}

# box_complete P "ZMAX UMIN UMAX" -> yes|no
# A period-P orbit of a drift-(0,-4) walk in (u,z) satisfies |z| <= P/2 and
# -(P/2+2) <= u <= P/2-2, so this is exactly the box needed to represent every
# colour-consistent candidate word of period P.
box_complete() {
  local P=$1 z lo hi
  read -r z lo hi <<<"$2"
  if (( z >= P / 2 && hi >= P / 2 - 2 && lo <= -(P / 2 + 2) )); then echo yes; else echo no; fi
}

# ---------------------------------------------------------------------------
# 6b. Config validation (fail fast, before anything expensive)
# ---------------------------------------------------------------------------

validate_config() {
  case "$M1_LRAT_FORMAT" in
    bin|txt) ;;
    *) die "M1_LRAT_FORMAT must be 'bin' or 'txt' (got '$M1_LRAT_FORMAT')" ;;
  esac
  case "$M1_BOX" in
    small|complete) ;;
    *[0-9]*)
      local z lo hi extra
      read -r z lo hi extra <<<"$M1_BOX" || true
      [[ "${z:-}" =~ ^-?[0-9]+$ && "${lo:-}" =~ ^-?[0-9]+$ && "${hi:-}" =~ ^-?[0-9]+$ && -z "${extra:-}" ]] \
        || die "M1_BOX must be 'small', 'complete' or '<ZMAX> <UMIN> <UMAX>' (got '$M1_BOX')"
      ;;
    *) die "M1_BOX must be 'small', 'complete' or '<ZMAX> <UMIN> <UMAX>' (got '$M1_BOX')" ;;
  esac
  local P
  for P in $M1_PERIODS; do
    [[ "$P" =~ ^[0-9]+$ ]] || die "M1_PERIODS contains a non-number: '$P'"
    (( P >= 4 )) || die "period must be >= 4 (got $P)"
  done
  [[ "$M1_PERIODS" =~ [0-9] ]] || die "M1_PERIODS is empty"
}

# ---------------------------------------------------------------------------
# 7.  Smoke test of the whole chain
# ---------------------------------------------------------------------------

smoke_test() {
  hr
  info "smoke test: tiny UNSAT instance through solver+checker"
  local d="$WORK/smoke"
  mkdir -p "$d"
  local cnf="$d/php32.cnf" lrat="$d/php32.lrat" clog="$d/solver.log" klog="$d/check.log"
  # pigeonhole PHP(3,2): unsatisfiable, 6 vars, 9 clauses
  cat >"$cnf" <<'CNF'
c PHP(3,2) -- unsatisfiable smoke test
p cnf 6 9
1 2 0
3 4 0
5 6 0
-1 -3 0
-1 -5 0
-3 -5 0
-2 -4 0
-2 -6 0
-4 -6 0
CNF
  rm -f "$lrat"
  local rc=0
  set +e
  "$CADICAL" "${SOLVER_OPTS[@]}" "$cnf" "$lrat" >"$clog" 2>&1
  rc=$?
  set -e
  [[ $rc -eq 20 ]] || die "smoke test: solver exit $rc (expected 20 UNSAT); see $clog"
  [[ -s "$lrat" ]] || die "smoke test: no proof produced"
  info "smoke test: solver OK ($(bytes_of "$lrat") bytes of LRAT)"

  if ! run_checker "$cnf" "$lrat" "$klog"; then
    die "smoke test: checker rejected a valid proof. See $klog.
     If the checker is cake_lpr, the most likely cause is an ER/RAT proof step:
     keep --no-factor / --no-cover / --no-instantiate and M1_LRAT_FORMAT=bin."
  fi
  info "smoke test: PASS  ($CHECKER accepted the proof)"
}

# run_checker <cnf> <lrat> <logfile> ; returns 0 iff VERIFIED
run_checker() {
  local cnf=$1 lrat=$2 logf=$3
  local rc=0
  local -a cmd
  if [[ "$CHECKER" == "cake_lpr" ]]; then
    cmd=( "$CAKE_LPR" "${CHECKER_FLAGS[@]}" "$cnf" "$lrat" )
  else
    cmd=( "$LRAT_CHECK" "$cnf" "$lrat" )
  fi
  local attempt heap
  for attempt in 1 2 3; do
    set +e
    if [[ "$M1_CHECK_TIMEOUT" != "0" ]]; then
      timeout "$M1_CHECK_TIMEOUT" "${cmd[@]}" >"$logf" 2>&1
    else
      "${cmd[@]}" >"$logf" 2>&1
    fi
    rc=$?
    set -e
    if [[ $rc -eq 0 ]]; then return 0; fi
    # cake_lpr: exit 1 = heap exhausted, 2 = stack exhausted, 3 = runtime error
    if [[ "$CHECKER" == "cake_lpr" && ( $rc -eq 1 || $rc -eq 2 ) && $attempt -lt 3 ]]; then
      heap=$(( M1_CML_HEAP_MIB * (attempt + 1) ))
      warn "checker OOM (exit $rc), retrying with --CML_HEAP_SIZE=$heap"
      if [[ ${#CHECKER_FLAGS[@]} -eq 0 ]]; then
        export CML_HEAP_SIZE="$heap"
      else
        cmd=( "$CAKE_LPR" "--CML_HEAP_SIZE=$heap" "--CML_STACK_SIZE=$(( M1_CML_STACK_MIB * (attempt + 1) ))" "$cnf" "$lrat" )
      fi
      continue
    fi
    return 1
  done
  return 1
}

checker_says_verified() {
  local logf=$1
  if [[ "$CHECKER" == "cake_lpr" ]]; then
    grep -q 's VERIFIED UNSAT' "$logf"
  else
    grep -q 'c VERIFIED' "$logf"
  fi
}

# ---------------------------------------------------------------------------
# 8.  Compression
# ---------------------------------------------------------------------------

COMPRESS_EXT=""
COMPRESS_TOOL=""

pick_compressor() {
  if have zstd; then COMPRESS_TOOL="zstd"; COMPRESS_EXT="zst"
  elif have xz;   then COMPRESS_TOOL="xz";   COMPRESS_EXT="xz"
  elif have gzip; then COMPRESS_TOOL="gzip"; COMPRESS_EXT="gz"
  else die "no compressor available (install zstd)"
  fi
  info "compressor: $COMPRESS_TOOL (.$COMPRESS_EXT)"
}

compress_proof() {
  local src=$1 dst=$2
  case "$COMPRESS_TOOL" in
    zstd) zstd -q -f -"$M1_ZSTD_LEVEL" -T"$M1_ZSTD_THREADS" -o "$dst" "$src" ;;
    xz)   xz -q -f -T"$M1_ZSTD_THREADS" -9 -c "$src" >"$dst" ;;
    gzip) gzip -q -f -9 -c "$src" >"$dst" ;;
  esac
}

# ---------------------------------------------------------------------------
# 9.  Ledger rendering
# ---------------------------------------------------------------------------

render_ledger() {
  python3 - "$M1_HOME" "$STATE_DIR" "$LEDGER_MD" "$LEDGER_JSONL" "$LEDGER_SHA" \
           "$M1_BOX" "$M1_LRAT_FORMAT" "$M1_PERIODS" <<'PY'
import glob, hashlib, json, os, sys, datetime

home, state_dir, md_path, jsonl_path, sha_path = sys.argv[1:6]
box_mode, lrat_fmt, periods_given = sys.argv[6:9]

def load(path, default=None):
    try:
        with open(path, encoding='utf-8') as f:
            return json.load(f)
    except Exception:
        return default

recs = []
for p in glob.glob(os.path.join(state_dir, 'P*.json')):
    d = load(p)
    if isinstance(d, dict) and 'P' in d:
        recs.append(d)
recs.sort(key=lambda d: int(d['P']))

tool = load(os.path.join(state_dir, 'toolchain.json'), {}) or {}
now = datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')

def nx(v, dash='—'):
    return dash if v in (None, '', 'nan') else v

def human(n):
    try:
        n = int(n)
    except Exception:
        return nx(n)
    if n >= 1 << 30: return f'{n/1073741824:.2f} GiB'
    if n >= 1 << 20: return f'{n/1048576:.1f} MiB'
    if n >= 1 << 10: return f'{n/1024:.1f} KiB'
    return f'{n} B'

def secs(v):
    try:
        return f'{int(v)} s'
    except Exception:
        return nx(v)

L = []
A = L.append
A('# M1 — certified LRAT UNSAT ledger')
A('')
A(f'Generated `{now}` by `m1_lrat_pipeline.sh`.  Box mode: `{box_mode}`.  '
  f'LRAT format: `{lrat_fmt}`.')
A('')
A('## Provenance')
A('')
A('| item | value |')
A('| :--- | :--- |')
A(f'| solver | CaDiCaL `{nx(tool.get("cadical_version"))}` |')
A(f'| solver options | `{nx(tool.get("solver_opts"))}` |')
A(f'| checker | `{nx(tool.get("checker"))}` |')
A(f'| checker binary sha256 | `{nx(tool.get("checker_sha256"))}` |')
A(f'| cake_lpr verified-assembly sha256 | `{nx(tool.get("cake_asm_sha256"))}` |')
A(f'| generator | `periodic_sat.py` (drift fixed to (−2,−2), `--free-start --plain`) |')
A(f'| box mode | `{box_mode}` |')
A('')
A('## What each row certifies — and what it does not')
A('')
A('A `VERIFIED` row means: **the listed CNF is unsatisfiable, and that fact has been checked by a')
A('machine-verified checker** (CakeML `cake_lpr`, i.e. the checker itself carries a')
A('soundness proof down to the hardware semantics).  The CNF encodes the statement')
A('')
A('> there is no phase word `w` of period `P`, drift `v = (−2,−2)`, whose `P` cell visits all lie')
A('> inside the stated box `z ∈ [−Z, Z]`, `u ∈ [Uₘᵢₙ, Uₘₐₓ]`, and whose colours are consistent with')
A('> the parity of its earlier-phase visits.')
A('')
A('It does **not** imply `¬ ConsistentWord P w` (the Lean predicate of `PeriodicWordCore.lean`), hence')
A('it is **not** a proof of `no_periodic_tail` for that period.  Two independent restrictions remain:')
A('')
A('1. **Box.**  A period-`P` orbit only satisfies `|z| ≤ P/2` and `−(P/2+2) ≤ u ≤ P/2−2`, so a box is')
A('   *complete* only when `Z ≥ P/2`, `Uₘᵢₙ ≤ −(P/2+2)`, `Uₘₐₓ ≥ P/2−2`.  Rows with')
A('   `box complete? = no` exclude only words whose orbit happens to stay inside the box.')
A('2. **Drift.**  Only diagonal drifts (after rotation, `(−2,−2)`) are encoded; drifts such as')
A('   `(4,0)` or `(6,2)` are not represented at all.')
A('')
A('Never write "no period ≤ 48 occurs (certified)" from this table.  Write, at most:')
A('"`P` is UNSAT inside box `B` at diagonal drift, verified by `cake_lpr`".')
A('')
A('## Table M1-A — certification results')
A('')
A('| `P` | box `z` | box `u` | box complete? | status | solver | checker | CNF | LRAT | LRAT (compressed) |')
A('| --: | :--- | :--- | :---: | :--- | --: | --: | --: | --: | --: |')
for r in recs:
    box = f"±{r.get('box_zmax','?')}"
    ubox = f"[{r.get('box_umin','?')},{r.get('box_umax','?')}]"
    status = r.get('status', '?')
    flag = {'VERIFIED': '**VERIFIED**', 'SAT': '**SAT (!)**',
            'UNKNOWN': 'UNKNOWN', 'FAILED': 'FAILED'}.get(status, status)
    if status == 'VERIFIED' and r.get('box_complete') == 'no':
        flag = 'VERIFIED (partial box)'
    A(f"| {r['P']} | {box} | {ubox} | {nx(r.get('box_complete'))} | {flag} | "
      f"{secs(r.get('solver_s'))} | {secs(r.get('checker_s'))} | "
      f"{human(r.get('cnf_bytes'))} | {human(r.get('lrat_bytes'))} | "
      f"{human(r.get('zst_bytes'))} |")
if not recs:
    A('| — | — | — | — | *no runs recorded yet* | — | — | — | — | — |')
A('')
A('## Table M1-B — hashes (verification material)')
A('')
A('| `P` | CNF vars/clauses | sha256(`sweepL_P.cnf`) | sha256(`P.lrat`) | sha256(compressed proof) | checker exit |')
A('| --: | :--- | :--- | :--- | :--- | --: |')
for r in recs:
    vc = f"{nx(r.get('cnf_vars'))}/{nx(r.get('cnf_clauses'))}"
    A(f"| {r['P']} | {vc} | `{nx(r.get('cnf_sha'))}` | `{nx(r.get('lrat_sha'))}` | "
      f"`{nx(r.get('zst_sha'))}` | {nx(r.get('checker_exit'))} |")
if not recs:
    A('| — | — | — | — | — | — |')
A('')
A('`status = SAT` would be a genuine counterexample to the box-bounded claim and must be')
A('investigated before anything else (the witness word is dumped next to the CNF as')
A('`sweepL_P.word`).')
A('')

with open(md_path, 'w', encoding='utf-8') as f:
    f.write('\n'.join(L))

# jsonl + sha256 sidecar
keys = ['P', 'status', 'box_zmax', 'box_umin', 'box_umax', 'box_complete', 'drift',
        'solver_s', 'checker_s', 'cnf_vars', 'cnf_clauses', 'cnf_bytes', 'lrat_bytes',
        'zst_bytes', 'cnf_sha', 'lrat_sha', 'zst_sha', 'checker', 'checker_exit', 'ts']
with open(jsonl_path, 'w', encoding='utf-8') as f:
    for r in recs:
        f.write(json.dumps({k: r.get(k) for k in keys}, sort_keys=True) + '\n')

lines = []
for r in recs:
    for kind in ('cnf', 'lrat', 'zst'):
        h = r.get(f'{kind}_sha')
        if h and h != '-':
            ext = {'cnf': 'cnf', 'lrat': ('lrat.bin' if lrat_fmt == 'bin' else 'lrat'),
                   'zst': 'lrat.zst'}[kind]
            lines.append(f"{h}  P{r['P']}.{ext}")
with open(sha_path, 'w', encoding='utf-8') as f:
    f.write('\n'.join(sorted(lines)) + ('\n' if lines else ''))

print(f'rendered {len(recs)} record(s) -> {md_path}')
PY
  info "ledger: $LEDGER_MD"
}

# ---------------------------------------------------------------------------
# 10.  Already-verified short-circuit
# ---------------------------------------------------------------------------

is_done() { # P cnf_sha
  local P=$1 sha=$2 st="$STATE_DIR/P$1.json"
  if [[ "$M1_FORCE" == "1" ]]; then return 1; fi
  if [[ ! -f "$st" ]]; then return 1; fi
  python3 - "$st" "$sha" <<'PY' >/dev/null 2>&1
import json, sys
d = json.load(open(sys.argv[1], encoding='utf-8'))
sys.exit(0 if d.get('status') == 'VERIFIED' and d.get('cnf_sha') == sys.argv[2] else 1)
PY
}

# ---------------------------------------------------------------------------
# 11.  One period
# ---------------------------------------------------------------------------

run_period() {
  local P=$1
  local box zmax umin umax
  box="$(box_for_period "$P")"
  read -r zmax umin umax <<<"$box" || true
  local complete; complete="$(box_complete "$P" "$box")"

  local cnf="$CNF_DIR/sweepL_$P.cnf"
  local ext="lrat"
  if [[ "$M1_LRAT_FORMAT" == "bin" ]]; then ext="lrat.bin"; fi
  local lrat="$LRAT_DIR/P$P.$ext"
  local zst="$ZST_DIR/P$P.$ext.$COMPRESS_EXT"
  local slog="$LOG_DIR/P$P.solver.log"
  local klog="$LOG_DIR/P$P.check.log"
  local glog="$LOG_DIR/P$P.gen.log"
  local statef="$STATE_DIR/P$P.json"

  hr
  info "=== P = $P   box z±$zmax  u[$umin,$umax]   complete=$complete ==="

  # ---- CNF ---------------------------------------------------------------
  if [[ ! -s "$cnf" ]]; then
    info "generating CNF (this takes a few seconds)"
    # shellcheck disable=SC2086
    python3 "$M1_PS" "$P" "$zmax" "$umin" "$umax" "$cnf" $M1_GEN_EXTRA >"$glog" 2>&1 \
      || die "periodic_sat.py failed for P=$P (see $glog)"
  else
    info "reusing existing CNF: $cnf"
  fi
  [[ -s "$cnf" ]] || die "CNF is empty: $cnf"
  local cnf_sha cnf_bytes cnf_vars cnf_clauses
  cnf_sha="$(sha256_of "$cnf")"
  cnf_bytes="$(bytes_of "$cnf")"
  read -r cnf_vars cnf_clauses <<<"$(awk '/^p cnf /{print $3, $4; exit}' "$cnf")" || true
  cnf_vars="${cnf_vars:-?}"; cnf_clauses="${cnf_clauses:-?}"
  info "CNF: $cnf_vars vars / $cnf_clauses clauses / $(printf '%s' "$cnf_bytes" | numfmt --to=iec 2>/dev/null || echo "$cnf_bytes B")"

  if is_done "$P" "$cnf_sha"; then
    info "already VERIFIED with the same CNF hash -> skipping (M1_FORCE=1 to redo)"
    return 0
  fi

  local freegb; freegb="$(free_gb_at "$M1_HOME")"
  if [[ -n "$freegb" ]] && (( freegb < M1_MIN_FREE_GB )); then
    warn "only ${freegb} GB free under $M1_HOME (M1_MIN_FREE_GB=$M1_MIN_FREE_GB)"
  fi

  # ---- solve -------------------------------------------------------------
  rm -f "$lrat"
  info "solving (LRAT tracing on) ..."
  local t0 t1 solver_s=0 rc=0
  t0="$(now_epoch)"
  set +e
  if [[ "$M1_SOLVER_TIMEOUT" != "0" ]]; then
    ${NICE_CMD[@]+"${NICE_CMD[@]}"} timeout "$M1_SOLVER_TIMEOUT" \
      "$CADICAL" "${SOLVER_OPTS[@]}" "$cnf" "$lrat" >"$slog" 2>&1
  else
    ${NICE_CMD[@]+"${NICE_CMD[@]}"} "$CADICAL" "${SOLVER_OPTS[@]}" "$cnf" "$lrat" >"$slog" 2>&1
  fi
  rc=$?
  set -e
  t1="$(now_epoch)"; solver_s=$(( t1 - t0 ))

  local status ts_field=""
  case $rc in
    20) status="UNSATISFIABLE"; ts_field="UNSAT" ;;
    10) status="SATISFIABLE";   ts_field="SAT" ;;
    124|137) status="TIMEOUT"; ts_field="UNKNOWN" ;;
    *)  status="ERROR(exit $rc)"; ts_field="FAILED" ;;
  esac
  info "solver exit $rc -> $status in ${solver_s}s"

  if [[ "$ts_field" == "SAT" ]]; then
    # dump the witness word for P (W-vars are 1..P in periodic_sat.py):
    #   +k -> 1 (black), -k -> 0 (white)
    awk -v P="$P" '
      $1 == "v" {
        for (i = 2; i <= NF; i++) {
          l = $i + 0
          if (l != 0 && l <= P && l >= -P) printf "%d\n", (l < 0 ? 0 : 1)
        }
      }' "$slog" | head -n "$P" > "$CNF_DIR/sweepL_$P.word" || true
    warn "*** SAT — this is a counterexample to the box-bounded claim for P=$P ***"
    warn "*** witness dumped to $CNF_DIR/sweepL_$P.word                     ***"
    json_record "$statef" \
      "P=$P" "status=SAT" "box_zmax=$zmax" "box_umin=$umin" "box_umax=$umax" \
      "box_complete=$complete" "drift=(-2,-2) diagonal" \
      "solver_s=$solver_s" "checker_s=-" "cnf_vars=$cnf_vars" \
      "cnf_clauses=$cnf_clauses" "cnf_bytes=$cnf_bytes" "lrat_bytes=-" \
      "zst_bytes=-" "cnf_sha=$cnf_sha" "lrat_sha=-" "zst_sha=-" \
      "checker=$CHECKER" "checker_exit=-" "ts=$(ts)"
    return 1
  fi

  if [[ "$ts_field" != "UNSAT" ]]; then
    warn "no UNSAT conclusion (status: $status); nothing to certify"
    json_record "$statef" \
      "P=$P" "status=$ts_field" "box_zmax=$zmax" "box_umin=$umin" "box_umax=$umax" \
      "box_complete=$complete" "drift=(-2,-2) diagonal" \
      "solver_s=$solver_s" "checker_s=-" "cnf_vars=$cnf_vars" \
      "cnf_clauses=$cnf_clauses" "cnf_bytes=$cnf_bytes" "lrat_bytes=-" \
      "zst_bytes=-" "cnf_sha=$cnf_sha" "lrat_sha=-" "zst_sha=-" \
      "checker=$CHECKER" "checker_exit=-" "ts=$(ts)"
    return 1
  fi

  [[ -s "$lrat" ]] || die "solver reported UNSAT but no proof was written ($lrat)"

  local lrat_sha lrat_bytes
  lrat_bytes="$(bytes_of "$lrat")"
  lrat_sha="$(sha256_of "$lrat")"
  info "LRAT: $(printf '%s' "$lrat_bytes" | numfmt --to=iec 2>/dev/null || echo "$lrat_bytes B")  sha256=${lrat_sha:0:16}…"

  # ---- check -------------------------------------------------------------
  info "verifying with $CHECKER ..."
  local c0 c1 checker_s=0 crc=0
  c0="$(now_epoch)"
  set +e
  run_checker "$cnf" "$lrat" "$klog"
  crc=$?
  set -e
  c1="$(now_epoch)"; checker_s=$(( c1 - c0 ))

  local verified=0
  if [[ $crc -eq 0 ]] && checker_says_verified "$klog"; then verified=1; fi

  if [[ $verified -eq 0 ]]; then
    warn "CHECK FAILED for P=$P (checker exit $crc).  Tail of $klog:"
    tail -n 20 "$klog" >&2 || true
    json_record "$statef" \
      "P=$P" "status=FAILED" "box_zmax=$zmax" "box_umin=$umin" "box_umax=$umax" \
      "box_complete=$complete" "drift=(-2,-2) diagonal" \
      "solver_s=$solver_s" "checker_s=$checker_s" "cnf_vars=$cnf_vars" \
      "cnf_clauses=$cnf_clauses" "cnf_bytes=$cnf_bytes" "lrat_bytes=$lrat_bytes" \
      "zst_bytes=-" "cnf_sha=$cnf_sha" "lrat_sha=$lrat_sha" "zst_sha=-" \
      "checker=$CHECKER" "checker_exit=$crc" "ts=$(ts)"
    return 1
  fi
  info "VERIFIED in ${checker_s}s"

  # ---- compress ----------------------------------------------------------
  local zst_sha zst_bytes
  rm -f "$zst"
  info "compressing ($COMPRESS_TOOL -$M1_ZSTD_LEVEL) ..."
  compress_proof "$lrat" "$zst"
  zst_bytes="$(bytes_of "$zst")"
  zst_sha="$(sha256_of "$zst")"
  info "compressed: $(printf '%s' "$zst_bytes" | numfmt --to=iec 2>/dev/null || echo "$zst_bytes B")  sha256=${zst_sha:0:16}…"

  if [[ "$M1_KEEP_RAW" == "1" ]]; then
    info "keeping uncompressed proof (M1_KEEP_RAW=1)"
  else
    rm -f "$lrat"
  fi
  if [[ "$M1_KEEP_CNF" != "1" ]]; then
    rm -f "$cnf"
  fi

  # ---- record ------------------------------------------------------------
  json_record "$statef" \
    "P=$P" "status=VERIFIED" "box_zmax=$zmax" "box_umin=$umin" "box_umax=$umax" \
    "box_complete=$complete" "drift=(-2,-2) diagonal" \
    "solver_s=$solver_s" "checker_s=$checker_s" "cnf_vars=$cnf_vars" \
    "cnf_clauses=$cnf_clauses" "cnf_bytes=$cnf_bytes" "lrat_bytes=$lrat_bytes" \
    "zst_bytes=$zst_bytes" "cnf_sha=$cnf_sha" "lrat_sha=$lrat_sha" \
    "zst_sha=$zst_sha" "checker=$CHECKER" "checker_exit=$crc" "ts=$(ts)"

  render_ledger >&2
  return 0
}

# ---------------------------------------------------------------------------
# 12.  Main
# ---------------------------------------------------------------------------

record_toolchain() {
  local cadv csha="" asha=""
  cadv="$("$CADICAL" --version 2>/dev/null | head -1 || echo unknown)"
  case "$CHECKER" in
    cake_lpr)   csha="$(sha256_of "$CAKE_LPR" 2>/dev/null || true)" ;;
    lrat-check) csha="$(sha256_of "$LRAT_CHECK" 2>/dev/null || true)" ;;
  esac
  # prefer the arch-specific verified-assembly checksum
  if [[ "$CHECKER" == "cake_lpr" ]]; then
    local asm="$TOOLS/cake_lpr-$CAKE_LPR_COMMIT"
    case "$(uname -m)" in
      x86_64)        asha="$(sha256_of "$asm/cake_lpr.S" 2>/dev/null || true)" ;;
      arm64|aarch64) asha="$(sha256_of "$asm/cake_lpr_arm8.S" 2>/dev/null || true)" ;;
    esac
  fi
  json_record "$TOOLCHAIN_JSON" \
    "cadical_version=$cadv" \
    "cadical_path=$CADICAL" \
    "solver_opts=${SOLVER_OPTS[*]}" \
    "lrat_format=$M1_LRAT_FORMAT" \
    "checker=$CHECKER" \
    "checker_sha256=${csha:--}" \
    "cake_asm_sha256=${asha:--}" \
    "box_mode=$M1_BOX" \
    "host=$(uname -srm)" \
    "ts=$(ts)"
}

main() {
  local t_start; t_start="$(now_epoch)"
  preflight
  validate_config

  # locate periodic_sat.py
  if [[ -z "$M1_PS" ]]; then
    local cand
    for cand in "$SELF_DIR/periodic_sat.py" \
                "$SELF_DIR/../scripts/periodic_sat.py" \
                "$SELF_DIR/../../scripts/periodic_sat.py" \
                "$M1_HOME/../scripts/periodic_sat.py"; do
      if [[ -f "$cand" ]]; then M1_PS="$(cd "$(dirname "$cand")" && pwd)/$(basename "$cand")"; break; fi
    done
  fi
  [[ -n "$M1_PS" && -f "$M1_PS" ]] \
    || die "cannot find periodic_sat.py; set M1_PS=/path/to/scripts/periodic_sat.py"
  info "generator: $M1_PS"

  build_cadical
  setup_checker
  pick_compressor
  build_solver_opts
  record_toolchain

  smoke_test

  local failed=() done_=()
  local P
  for P in $M1_PERIODS; do
    [[ "$P" =~ ^[0-9]+$ ]] || die "M1_PERIODS contains a non-number: '$P'"
    if run_period "$P"; then done_+=("$P"); else failed+=("$P"); fi
  done

  render_ledger
  hr
  local dt=$(( $(now_epoch) - t_start ))
  info "campaign finished in $((dt/60))m$((dt%60))s"
  info "VERIFIED : ${done_[*]:-none}"
  if ((${#failed[@]})); then
    warn "NOT VERIFIED: ${failed[*]}"
    warn "see $LOG_DIR for per-period logs"
    exit 1
  fi
  info "all requested periods VERIFIED — ledger: $LEDGER_MD"
}

main "$@"
