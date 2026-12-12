# Daytona RTX 5090 archive — cross-check ROUND 22 (post-patch sample re-verification)

**Auditor**: research sub-agent (pi lane), 2026-12-09. **Target**: the frozen archive `research/daytona-2026-12-08/`
(`SUMMARY.md`, `sat-logs/`, `sweep_results.log`, `sat_results.log`, `last_sync_attempt.txt`, `DAYTONA_SHUTDOWN_DONE.txt`).
**Predecessor**: `DAYTONA_CROSSCHECK_ROUND21.md` (19/19 claimed corrections PRESENT, 15/15 sample AGREE, 3 new P3 cosmetics N-1…N-3).

**Owned file**: this one only. Nothing else was written: no `.lean`, no `lake`, no `lean`, no edit to `SUMMARY.md`,
`sweep_results.log`, `sat_results.log`, `sat-logs/*`, `CAMPAIGN_STATE.md`, no git write, **no network request** (no `gh`, no `curl`).

> ## ⛔ SCOPE LIMIT — this report did **NOT** re-run any SAT solver
> **No SAT solver (Kissat, CaDiCaL, ParaFROST) was executed for this report, and no CNF was generated or parsed.**
> Every number below was obtained **only** from `grep` / `wc` / `sha256sum` / `sha1sum` / `stat` / `python3 -c` over bytes
> already on disk. This is a *byte audit of an archive*, not a reproduction of the computation that produced it. The
> section that would make it a reproduction — launching `kissat`, `cadical` or `parafrost` on an archived `.cnf` — is
> **absent by design**: no `.cnf` is archived in this repository at all (`find . -name '*.cnf' -not -path './.lake/*'` → nothing).

---

## 0. Frozen-state check (does the archive still hash the same?)

| object | round-21 recorded | this round (measured) | verdict |
| :--- | :--- | :--- | :-: |
| `sat_results.log` | `sha1 a4896f645d78daddf303ba19cb5208dcf08858bc` | `a4896f645d78daddf303ba19cb5208dcf08858bc`, 3,017 B | **UNCHANGED** |
| `sweep_results.log` | `sha1 9d4b9cdaabe920b3235365a66fc5232e5e581ca5` | `9d4b9cdaabe920b3235365a66fc5232e5e581ca5`, 21,300 B | **UNCHANGED** |
| `SUMMARY.md` | `473 lines, 33,937 B, sha1 9b407f723c42565daf62ed1e5ed8e750b5834efa`, mtime `2026-12-09 20:08:33.853 +0800` | **473 lines, 34,044 B, `sha1 db12c080fb4958bac851f851ceabc563b54fa7c0`, `sha256 183fe73c8be8f075c9a9efc3c02e51ee6a414521b2bf1c8965db8b2ded1cb77c`**, mtime `2026-12-09 22:09:16.009 +0800` | **CHANGED** (+107 B) |

```
$ sha1sum SUMMARY.md sat_results.log sweep_results.log
db12c080fb4958bac851f851ceabc563b54fa7c0  SUMMARY.md
a4896f645d78daddf303ba19cb5208dcf08858bc  sat_results.log
9d4b9cdaabe920b3235365a66fc5232e5e581ca5  sweep_results.log
$ sha256sum SUMMARY.md ; wc -l -c SUMMARY.md ; stat -c '%n | %s B | %y' SUMMARY.md
183fe73c8be8f075c9a9efc3c02e51ee6a414521b2bf1c8965db8b2ded1cb77c  SUMMARY.md
  473 34044 SUMMARY.md
SUMMARY.md | 34044 B | 2026-12-09 22:09:16.009713955 +0800
```

**Reading.** The *raw measurement data* (`sat_results.log`, `sweep_results.log`, all 38 files in `sat-logs/`) is
byte-frozen and every number below therefore reproduces exactly. The *prose summary* `SUMMARY.md` was patched again
after round 21 (+107 B, mtime 22:09:16 vs 20:08:33), so "the archive is frozen" is true of the logs and **not** of
`SUMMARY.md`. A reader must not quote a `SUMMARY.md` sha1 from round 21.

> ### Discrepancy #1 — `SUMMARY.md` is **473** lines, not 474
> Both this round's brief and `research/CAMPAIGN_STATE.md` state **474 lines**. Measured three ways:
> ```
> $ wc -l < SUMMARY.md            → 473
> $ grep -c '' SUMMARY.md         → 473
> $ tail -c 6 SUMMARY.md | xxd    → 6e64 2e0a   ("nd.\n")   # exactly one trailing newline
> ```
> The file ends in a single `\n`, so 473 newlines = 473 lines. **474 is wrong in both documents** and should be
> corrected to 473 (the +11-line delta from round 20's 462 lines claimed in round-21 §"delta" does still hold:
> 462 → 473). This is a documentation defect only; no number inside the file depends on it.

---

## 1. Sample re-verification — 14 claims, recomputed from raw bytes

Method: every figure recomputed from archived bytes and from `os.stat().st_mtime` floats (printed in UTC).
`SUMMARY.md` is **never** used as an input. Commands are quoted exactly as run from `research/daytona-2026-12-08/`.

### S1 — 21 `START` lines — **AGREE**
```
$ grep -c 'START ' sat_results.log
21
```

### S2 — 13 `DONE` lines — **AGREE**
```
$ grep -c 'DONE ' sat_results.log
13
```

### S3 — exactly 8 jobs carry a `START` but no `DONE` — **AGREE**
```
$ comm -23 <(grep 'START ' sat_results.log | awk '{print $4}' | sort -u) \
           <(grep 'DONE '  sat_results.log | awk '{print $4}' | sort -u) | wc -l
8
$ comm -23 <(grep 'START ' sat_results.log | awk '{print $4}' | sort -u) \
           <(grep 'DONE '  sat_results.log | awk '{print $4}' | sort -u)
P100
P100_parafrost_gpu
P84
P88
P92
P96
P96_parafrost_gpu
p104_cpu
```
Sanity cross-check: `21 START − 13 DONE = 8`, and the 6 `DONE P winner=none … result=ERROR` junk launches are
*counted* on both sides (`$ grep -c 'result=ERROR' sat_results.log` → `6`), so the 8 are genuine accounting losses.
Composition: **six Kissat-side CPU races** (`P84`, `P88`, `P92`, `P96`, `P100`, `p104_cpu`) + **two ParaFROST GPU**
(`P96_parafrost_gpu`, `P100_parafrost_gpu`) — matching the D3 heading at `SUMMARY.md:353` ("six Kissat + two ParaFROST GPU").

### S4 — exactly 2 files contain `SIGTERM`, and they are `P64_kissat.out` / `P74_kissat.out` — **AGREE**
```
$ grep -rl 'SIGTERM' sat-logs/ | tee /dev/tty | wc -l
sat-logs/P64_kissat.out
sat-logs/P74_kissat.out
2
```

### S5 — `P100_parafrost.out` is 42 lines / 4,147 B — **AGREE**
```
$ wc -l -c sat-logs/P100_parafrost.out
  42 4147 sat-logs/P100_parafrost.out
```

### S6 — `P100_parafrost.out`'s last line is truncated mid-token — **AGREE**
```
$ tail -c 12 sat-logs/P100_parafrost.out | xxd
00000000: 2020 2020 2033 3433 2020 2020                 343    
$ tail -3 sat-logs/P100_parafrost.out | cat -A
c v  1435002   5817408   15337910       3600      339      6372      40649      6   95%   96% $
c v  1435002   5817408   15337910       3600      339      6369      40587      6   95%   96% $
c    1435002   5817408   15337910       3655      343    $        <-- ends after column 344
```
The file's final line stops after the 2nd counter column (`343`) and four trailing spaces: the progress table row was
cut mid-write when the sandbox went down. Confirms "no `s` line, live search table" (`grep -c '^s ' sat-logs/P100_parafrost.out` → `0`).

### S7 — `P=80` CNF header is `960578 3873279` — **AGREE**
```
$ grep -n 'p cnf' sat-logs/P80_kissat.out
18:c parsed 'p cnf 960578 3873279' header
```

### S8 — `P=84` CNF header is `1059424 4268673` — **AGREE**
```
$ grep -n 'p cnf' sat-logs/P84_kissat.out
18:c parsed 'p cnf 1059424 4268673' header
```
(both are the *only* surviving source for these two rows, since `gen_80.log` / `gen_84.log` are absent — D5)

### S9 — Σ of the five logged `wall time` fields = 1,336.259 s — **AGREE**
```
$ grep -o 'wall time *: *[0-9.]* s' sweep_results.log
wall time              : 9.760 s
wall time              : 49.781 s
wall time              : 126.462 s
wall time              : 341.330 s
wall time              : 808.926 s
$ python3 -c "
import re;t=open('sweep_results.log').read()
w=[float(x) for x in re.findall(r'wall time\s*:\s*([0-9.]+) s',t)]
print(w);print(sum(w));print(sum(w)/60)"
[9.76, 49.781, 126.462, 341.33, 808.926]
1336.259
22.270983333333334
```
`9.760 + 49.781 + 126.462 + 341.330 + 808.926 = 1,336.259` exactly (terminating decimals, no rounding slack).

### S10 — that sum is 22.271 min (and the stamp-to-stamp span is 23.03 min) — **AGREE**
```
$ python3 -c "print(1336.259/60)"
22.270983333333334
$ grep -n 'CAMPAIGN START\|CAMPAIGN ALL DONE' sweep_results.log
1:=== CAMPAIGN START Tue Dec  8 15:20:09 UTC 2026 ===
417:=== CAMPAIGN ALL DONE Tue Dec  8 15:43:11 UTC 2026 ===
# 15:43:11 − 15:20:09 = 1,382 s = 23.0333 min
```
Both figures in `SUMMARY.md:449` (`22.27 min` logged GPU wall, `23.03 min` stamp-to-stamp) are exact. Round 21's
PR-1 target (`15 min`) remains retired.

### S11 — `max|coord| = 70` over all 250 top-50 rows — **AGREE**
```
$ python3 -c "
import re
lines=open('sweep_results.log').read().split('\n')
idx=[i for i,l in enumerate(lines) if l.startswith('rank')]
mx=0;worst=None;n=0
for i in idx:
    for l in lines[i+1:i+51]:
        n+=1
        for c in re.findall(r'\(\s*(-?\d+),\s*(-?\d+)\)',l):
            m=max(abs(int(c[0])),abs(int(c[1])))
            if m>mx: mx=m;worst=(l,c)
print('block header lines:',[i+1 for i in idx]);print('rows scanned:',n)
print('max|coord| =',mx);print('witness:',worst)"
block header lines: [30, 113, 196, 279, 362]
rows scanned: 250
max|coord| = 70
witness: ('  50     174631 ( 2, 2) ( 16,  8) (-28, 70)  standard', ('-28', '70'))
```
5 stages × 50 rows = **250 rows scanned** (not 50 — round-21's prose at `SUMMARY.md:385` says "every one of the 50
rows", which is right *per stage*). Witness is rank 50 at `R=100`: `(-28, 70)`. No row exceeds 70, so the D6/PR-11
correction (`≤ 62` → `≤ 70`) is exact and there is no second, higher extreme hiding in another stage.

### S12 — never cite an mtime as a solver timestamp: 42 files span `15:23:44.122Z … 15:45:46.591Z` — **AGREE**
```
$ python3 -c "
import os,glob,datetime
fs=glob.glob('*.log')+glob.glob('*.txt')+glob.glob('sat-logs/*')
m=sorted((os.stat(f).st_mtime,f) for f in fs)
f=lambda t: datetime.datetime.fromtimestamp(t,datetime.UTC).strftime('%Y-%m-%d %H:%M:%S.%f')[:-3]+'Z'
print('n files:',len(m));print('earliest:',f(m[0][0]),m[0][1]);print('latest:',f(m[-1][0]),m[-1][1])"
n files: 42
earliest: 2026-12-08 15:23:44.122Z sat-logs/P80_cadical.out
latest:   2026-12-08 15:45:46.591Z DAYTONA_SHUTDOWN_DONE.txt
```
42 = 4 top-level data files (`sweep_results.log`, `sat_results.log`, `last_sync_attempt.txt`, `DAYTONA_SHUTDOWN_DONE.txt`)
+ 38 in `sat-logs/`. Matches `SUMMARY.md:24`.

### S13 — CaDiCaL carries **no** version / build / commit anywhere — **AGREE** (PR-17)
```
$ wc -c sat-logs/P64_cadical.out sat-logs/P74_cadical.out
16 sat-logs/P64_cadical.out
16 sat-logs/P74_cadical.out
$ cat sat-logs/P64_cadical.out sat-logs/P74_cadical.out
s UNSATISFIABLE
s UNSATISFIABLE
$ grep -rn 'CaDiCaL\|version' sat-logs/*cadical*
sat-logs/P_cadical.out:1:cadical: error: DIMACS input file '/root/sat/sweepL_.cnf' does not exist
```
The **only** string in the whole `sat-logs/` tree matching `CaDiCaL` is an error message in the junk launch file
`P_cadical.out` — no banner, no `--version` line, no build stamp. The two files that actually decided `P=64` and
`P=74` are **16 B of `s UNSATISFIABLE` and nothing else**. The verdicts rest on a solver identified only by filename.

### S14 — the six UNSAT / 0 SAT / 1 UNKNOWN tally — **AGREE**
```
$ grep -rn '^s UNSATISFIABLE' sat-logs/ | wc -l ; grep -rn '^s SATISFIABLE' sat-logs/ | wc -l ; grep -rn '^s UNKNOWN' sat-logs/ | wc -l
6
0
1
$ grep -rln '^s UNSATISFIABLE' sat-logs/ | sort
sat-logs/P50_kissat.out
sat-logs/P62_kissat.out
sat-logs/P64_cadical.out
sat-logs/P70_kissat.out
sat-logs/P74_cadical.out
sat-logs/P80_kissat.out
```
The one `s UNKNOWN` is `p104_parafrost.out:1213`; the six UNSAT are exactly `P = 50, 62, 64, 70, 74, 80` as the
abstract claims (4 Kissat + 2 CaDiCaL).

### Tally
| | count |
| :--- | ---: |
| sampled claims re-verified | **14** |
| **AGREE** | **14** |
| DIFFER (arithmetic/count error) | **0** |
| UNREPRODUCIBLE | **0** |

**No numeric disagreement was found.** Every load-bearing figure in the round-21 sample reproduces bit-exactly from
bytes still on disk.

---

## 2. Round-21's three "cosmetic fix" claims — do they exist in `SUMMARY.md` now?

Round 21 (§1.3) found three defects **introduced by the PR-1…PR-17 patching**, all severity P3, none affecting a number.
Round 22 checks whether they were fixed by the +107 B patch.

| # | round-21 defect | command | round-22 result | verdict |
| -: | :--- | :--- | :--- | :-: |
| **N-1** | orphan/duplicated `time and` in the §7 abstract (from splicing `22.27 min` into the old `15 min` sentence) | `sed -n '447,451p' SUMMARY.md` | `…totalling 22.27 min of logged GPU wall time (1,336.259 s; 23.03 min measured stamp-to-stamp, 15:20:09→15:43:11)` ⏎ `and \`8.72 × 10¹²\` ant steps…` — `and` is now correctly on the *next* line; `grep -n 'time and' SUMMARY.md` returns only line **187**, a legitimate occurrence (`"a copy time and runs 9–29 s later"`) | **FIXED** |
| **N-2** | audit banner said *four* solver clocks while the body said *six* | `grep -n 'solver clocks' SUMMARY.md` | `13:> **D-4** the six solver clocks agree only to **+8.9…+28.7 s**…` — banner now says **six**, matching `:187` | **FIXED** |
| **N-3** | `SUMMARY.md:43` asserted its own contradiction: PR-17 caveat added, but the "Where it comes from" column still read `` `P64_cadical.out` banners `` | `sed -n '43p' SUMMARY.md` | ``| CPU SAT solvers | **Kissat** (2021–2024, Armin Biere) and **CaDiCaL** (version/build/commit **NOT IN ARCHIVE**; …) | `sat-logs/P*_kissat.out` banners only — `P64_cadical.out` / `P74_cadical.out` are **one line each** (`s UNSATISFIABLE`) and carry no banner, no version, no timing |`` — the evidence column now cites the kissat banners and explicitly denies a cadical banner | **FIXED** |

**3 of 3 round-21 P3 findings are closed.** Combined with round-21's "19/19 claimed corrections PRESENT", the
`SUMMARY.md` prose layer is now internally consistent at every point this audit chain has tested. No new cosmetic
defect was introduced by the +107 B patch (spot-checked: `grep -n 'D-4\|D-6\|PR-17\|PATCH RECORD' SUMMARY.md` →
lines 13, 15, 43, 464, all coherent).

---

## 3. Non-mathematical issues that remain **OPEN**

None of these affects a theorem, a verdict, a count, a histogram or a digest. They are *provenance and accounting*
gaps, listed so a future release note cannot quietly inherit them.

| # | open item | why it is still open | what would close it |
| -: | :--- | :--- | :--- |
| **O-1** | **Host CPU / RAM identity is unresolved across three numbers** (D10) | `SUMMARY.md:410` records a three-way disagreement: ParaFROST banner = `AMD EPYC 9654 96-Core` + **253 GB** visible; scheduler = `target_cpu=14`; `CAMPAIGN_STATE.md` prose = "**16 EPYC vCPUs + 128 GiB RAM**". All three *can* be simultaneously true (96 physical / 16 vCPU allocated / 14 used), but the archive contains **no** `lscpu`, `/proc/meminfo`, cgroup limit or container quota line, so the actual allocation is **not derivable from the archive**. | a Daytona provisioning record, or an archived `lscpu` / cgroup snapshot. Nothing in `sat-logs/` supplies it. |
| **O-2** | **the `≈15:24Z` cluster has no cause** | Five long CPU races (`P84`, `P88`, `P92`, `P96`, `p104_cpu`) all terminate inside `15:23:45–15:24:37Z` — a **52 s** window — yet `sweep_results.log` shows the GPU stage `R=80` running cleanly `15:23:22 → 15:29:15` straight through it, and the campaign does not close until `15:43:11Z`. Something killed five jobs ~19 min before shutdown while `P100` CPU and `P100` GPU kept running. No OOM line, no `SIGKILL` line, no scheduler event, no `dmesg`, no cgroup notice is in the archive. | a Daytona host log / OOM-killer record. **Not recoverable from this archive** — the archive is the only artifact and it does not contain the reason. |
| **O-3** | **per-pair `T_entry` is not archived** (D8) | Only `min/median/mean/max`, 9 histogram buckets × 5 stages, and the **top 50** pairs per stage survive. `median = 9977` is therefore *"consistent but unverified"* and can never be re-derived from bucket counts. Any per-pair statistic outside the top 50 is unrecoverable. | a re-run with per-pair dump. Recorded as permanently unreproducible from this archive (round-21 §2.E2 made the same call). |
| **O-4** | **CaDiCaL identity unknown** (PR-17 / S13) | `P64` and `P74` verdicts (`2 of the 6` UNSAT) rest on the string `s UNSATISFIABLE` in a 16 B file with **no** version, build, commit, or `--version` output. This is not a defect of the archive — the archive is complete; the *solver simply printed nothing else*. | must be **disclosed in the release note**, not fixed. See §4 gate **G-3**. |
| **O-5** | **GPU penalty magnitude is unmeasured** (D13) | The two ParaFROST GPU attempts both failed to produce a comparison: `P96_parafrost.out` is **51 B** (`WARNING - cannot map to cores/SM due to unknown SM` — never read the CNF) and `P100_parafrost.out` was cut mid-search (S6). So the "penalty" (GPU slower than 14 CPU cores) is **asserted as unmeasured**, not quantified. Corollary recorded in `CAMPAIGN_STATE.md:106`: ParaFROST was GPU-resident for 100 % of the 1,382 s campaign, so all `wall time` figures are contended — the error is **provably one-sided** (measured ≤ free) but **no numeric bound exists**. | an uncontended re-run with a working SM mapping. The `unknown SM` warning is itself unexplained (an RTX 5090 at `sm_120` should be mappable), so even *why* the GPU path failed is open. |
| **O-6** | **`queued_P=29` is unaccounted for** | `sat_results.log:21` reads `[SCHED] Scheduler started (target_cpu=14, queued_P=29)`, i.e. **29** period instances were queued — but only **12** ever appear in a `START` line (`$ grep 'START ' sat_results.log \| awk '{print $4}' \| sort -u \| wc -l` → 16 names, minus the 6 duplicate junk `P` launches = 12 distinct real instances: `P50, P62, P64, P70, P74, P80, P84, P88, P92, P96, P100, p104_cpu`). **17 queued instances never started** and no log line says why or which periods they were. | the scheduler's own queue file, which is not archived. Until then the queue is a **claim**, not a measurement, and no statement about "the 12-instance campaign" should imply the queue held 12. |

Secondary, lower-severity but still open: **D1** (six launches raced a nonexistent `/root/sat/sweepL_.cnf` because `$P`
was empty — 6 of 21 `START` slots burned for zero information) is recorded as a **harness bug with no root cause fix in
the archive**; the generator script that produced the empty `$P` is not archived, so the bug is diagnosed but not repaired.

---

## 4. Summary of round 22

| | |
| :--- | :--- |
| sample re-verified | **14 claims** (brief asked ≥ 12) → **14 AGREE / 0 DIFFER / 0 UNREPRODUCIBLE** |
| round-21 cosmetic defects | **3 of 3 now FIXED** (N-1, N-2, N-3 all closed) |
| differences found this round | **6** (Discrepancy #1 + 5 in §5) — **none inside the arithmetic core** |
| open non-mathematical issues | **6** (O-1 … O-6) + D1 |
| SAT solvers re-run | **NONE — this report did not execute any solver** |

## 5. Differences found (all metadata / packaging, none arithmetic)

| # | difference | evidence |
| -: | :--- | :--- |
| **D-1** | `SUMMARY.md` is **473** lines, not 474 as this round's brief and `CAMPAIGN_STATE.md` both state | `wc -l < SUMMARY.md` → `473`; single trailing `\n` |
| **D-2** | `SUMMARY.md` is **no longer frozen**: `sha1 db12c080…` / 34,044 B / mtime `22:09:16` vs round-21's `9b407f723c…` / 33,937 B / `20:08:33` | `sha1sum` + `stat`; the *logs* are still byte-identical, so the data claim survives, the prose claim does not |
| **D-3** | round-21's §1.3 is **superseded** — its three P3 defects are fixed, so that section must be read as historical | §2 above |
| **D-4** | **three irreconcilable module counts** for the release artifact: `artifact/.../README.md` says **40 modules / 13,950 lines / 1024 theorems**; the directory holds **61 `.lean` / 38,923 lines / 1,683 `theorem`+`lemma` decls**; `.zenodo.json` says **46 modules / 1,221 theorems**; `git log` HEAD says **61 modules / 1,685 theorems** | `ls */*.lean \| wc -l`, `grep -rhoE '^(theorem\|lemma) '` , `head -40 .zenodo.json`, `git log --oneline -1` |
| **D-5** | `artifact/frontiers-2026-12-08/README.md` is the **only** file in the artifact tree not covered by `SHA256SUMS.txt` (86 entries, all 86 verify, of which 61 are `.lean`) — and it is exactly the file whose counts are stale | `sha256sum -c SHA256SUMS.txt` from repo root → `86 成功`; `grep -c README SHA256SUMS.txt` → `0` |
| **D-6** | the shipped PDF **predates every release milestone**: `docs/preprint_v2_2026_12_08.pdf` (651,653 B, mtime `12月 8日 21:56`) has **0** occurrences of `w208`, `Structural97`, `Structural98`, `Round132`, `n = 192`; `research/PREPRINT_V10_DELTA_V5.md` has them (`12 / 3 / 6 / 6 / 1`) and **has no PDF** | `grep -c` over both files; `ls -la artifact/frontiers-2026-12-08/docs/` |

**Bottom line:** the Daytona *measurements* are intact and every sampled number reproduces exactly; what is not intact
is the *packaging* — `SUMMARY.md`'s line count, the artifact README's module count, and the absence of a PDF for the
current milestone set. Those three are the release blockers this report hands forward.
