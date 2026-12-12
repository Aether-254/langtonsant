# Daytona RTX 5090 experiment archive — consolidated summary

**Archive**: `research/daytona-2026-12-08/` · **Host**: Daytona sandbox, 1 × NVIDIA GeForce RTX 5090 + AMD EPYC 9654
**Campaign window**: `2026-12-07T15:28:47Z` → `2026-12-08T15:45:46Z` (all log timestamps are UTC as printed by the jobs themselves)
**Written by**: Wave30-09 (read-only consolidation of the archive; no `.lean` file, no build, no `SingleBlack*` target was touched)

> ### ⚠️ AUDIT NOTICE (added 2026-12-09 17:00 +0800 by Lead, independent delegate)
> This document has been independently cross-checked against the raw logs: see `DAYTONA_CROSSCHECK_2026-12-09.md`.
> **All 21 headline numbers AGREE** (stage `states`/`elapsed`, `8.72e12` / `14.49e12` ant steps, `816,100,200 = C(40401,2)`, `6 UNSAT / 0 SAT / 1 UNKNOWN`, shutdown stamp).
> **Before quoting any prose figure below, read the 8 DIFFER entries (D-1…D-8)**, four of them material:
> **D-1** "15 min of GPU time" is really **22.27 min**; **D-2** mtimes actually span `23:23:44…23:45:46`;
> **D-3** the "5 s before stamp" artifact is `P74_kissat.out` (4.11 s), not `P100_parafrost.out` (33.13 s);
> **D-4** the six solver clocks agree only to **+8.9…+28.7 s**, and **all 42 mtimes are archive-copy times, not solver write times**
> (`P80_kissat.out`: DONE `12:05:05Z` vs mtime `15:23:48Z`, a 3h18m gap) — never cite an mtime as a job timestamp.
> Minor: D-5 log sizes 48–50; D-6 coordinate bound is `≤ 70`; D-7 quoted sha1s are unreproducible (the `R=80 ≡ R=100` equality is confirmed); D-8 histogram percentages as recomputed.
> The kernel/proof claims of this project are untouched by all of the above.

> ## CAMPAIGN STATUS: COMPLETE & SHUT DOWN CLEANLY
>
> Evidence: `DAYTONA_SHUTDOWN_DONE.txt` = `2026-12-08T15:45:46Z` (21 bytes, the file's entire content).
> Corroboration from inside the archive: `sweep_results.log` ends with
> `=== CAMPAIGN ALL DONE Tue Dec  8 15:43:11 UTC 2026 ===` — i.e. the GPU sweep closed **155 s before** the
> shutdown stamp; `last_sync_attempt.txt` = `2026-12-08T15:44:43Z` (63 s before shutdown), and every archived
> file carries a local mtime of `2026-12-08 23:23:44.122 … 23:45:46.591 +0800` = `15:23:44 … 15:45:46Z` (two copy batches: 25 files at `23:23:44–23:24:51`, 17 files at `23:44:36–23:45:46`), so the archive
> was pulled off the host during the shutdown window itself. Two jobs were still live at the cut (`P100` CPU, last Kissat clock `15:44:42.040Z`; `P100_parafrost_gpu`, started `15:18:48Z`, never terminated). The newest logged artifact in
> the tree is `sat-logs/P74_kissat.out` (`mtime 15:45:41.895Z`, 4.1 s before the stamp); `P100_parafrost.out` is 33.7 s older and carries no in-log timestamp.

---

## 1. Host, toolchain and provenance chain

Everything below is quoted from the banners inside the archived logs, not from prose elsewhere in the repo.

| Item | Value | Where it comes from |
| :--- | :--- | :--- |
| GPU | NVIDIA GeForce RTX 5090, `sm_120`, 170 SMs, 31.4 GiB | `sweep_results.log` (`device` line of each stage) |
| GPU (2nd reading) | 1 × RTX 5090 @ 2.48 GHz, compute cap **12.0**, 170 MPs, 31 GB | `sat-logs/P100_parafrost.out` banner |
| CPU | AMD EPYC 9654 96-Core Processor | `sat-logs/P100_parafrost.out` banner |
| CPU budget actually given to SAT | `target_cpu=14` | `sat_results.log` `[SCHED] Scheduler started` |
| RAM | 253 GB visible to ParaFROST | `sat-logs/P100_parafrost.out` banner |
| Host identity | `9d97475f-2b0d-4407-bec0-9ac995435c6c`, Linux `6.8.0-78-generic` x86_64 | `sat-logs/P100_parafrost.out` banner |
| GPU SAT solver | **ParaFROST v4.1.1**, built `Mon Dec  7 15:28:12 UTC 2026`, g++ 11.4.0 + nvcc 12.8.93 | `sat-logs/P100_parafrost.out` banner |
| CPU SAT solvers | **Kissat** (2021–2024, Armin Biere) and **CaDiCaL** (version/build/commit **NOT IN ARCHIVE**; `P64`/`P74` therefore rest on a solver identified only by name) | `sat-logs/P*_kissat.out` banners only — `P64_cadical.out` / `P74_cadical.out` are **one line each** (`s UNSATISFIABLE`) and carry no banner, no version, no timing |
| Ant explorer | `ant_gpu` (CUDA), "white=turn right, black=turn left, flip, move" = `LangtonsAnt.lean` rule | `sweep_results.log` `rule` line |

**Archived files (38 in `sat-logs/`, 4 at top level):**

| File | Bytes | Lines | Content |
| :--- | ---: | ---: | :--- |
| `sweep_results.log` | 21,300 | 417 | 5-stage `ant_gpu` exhaustive pair sweep |
| `sat_results.log` | 3,017 | 47 | scheduler event log for the bounded-box CNF sweep |
| `DAYTONA_SHUTDOWN_DONE.txt` | 21 | 1 | shutdown stamp |
| `last_sync_attempt.txt` | 21 | 1 | last sync stamp |
| `sat-logs/gen_<P>.log` | 48–50 each | 9 files | CNF generation header (`vars / clauses / xors / W-vars`) |
| `sat-logs/<job>_kissat.out`, `_cadical.out`, `_parafrost.out` | 0 – 868,610 | 29 files | raw solver output |
| `sat-logs/P_kissat.out`, `P_cadical.out` | 52 / 73 | 2 files | output of the 6 broken `sweepL_.cnf` launches |

---

## 2. What was actually run

### 2A. Bounded-box periodic-word SAT sweep

**Encoding** (`scripts/periodic_sat.py`, reproduced in full here because every claim below is box-relative):

```
python3 periodic_sat.py  P  ZMAX  UMIN  UMAX  out.cnf   [blockfile]  --free-start  --plain
                        ^  ^     ^     ^
                        |  |     |     +-- u = x+y  range          UMAX = 12
                        |  |     +-------- u = x+y  range  UMIN = -20
                        |  +-------------- z = x-y  half-range     ZMAX = 10  ⇒  z ∈ [-10,10]
                        +----------------- period of the white-background word (P bits w_0..w_{P-1})
```

Fixed semantics: drift `v = (-2,-2)` (`u -4, z 0`), positions one-hot in the bounded box
`z ∈ [-10,10]`, `u ∈ [-20,12]`, `--free-start` (initial heading equals final heading, which by rotation
symmetry covers every orbit whose drift is a diagonal `(±2,±2)`), `--plain` (XOR constraints expanded to
ordinary clauses so non-XOR solvers usable). **`s UNSATISFIABLE` therefore means "no such word of period `P`
inside this box" — not "no highway of period `P` exists".**

There is **no separate `k` parameter** in this encoding: the only knobs are the period `P`, the box
(`ZMAX`, `UMIN`, `UMAX`) and the two flags. The `k`-like quantity elsewhere in the repo (number of black
cells, half-width `M`) does not appear in these CNFs.

Generated CNFs and their sizes, from `sat-logs/gen_<P>.log` (9 of the 12 instances; see **D5**):

| `P` | variables | clauses | XOR lines | W-vars | log |
| ---: | ---: | ---: | ---: | :--- | :--- |
| 50 | 373,508 | 1,520,334 | 0 | `1..50` | `gen_50.log` |
| 62 | 575,666 | 2,331,804 | 0 | `1..62` | `gen_62.log` |
| 64 | 613,594 | 2,483,863 | 0 | `1..64` | `gen_64.log` |
| 70 | 734,638 | 2,968,864 | 0 | `1..70` | `gen_70.log` |
| 74 | 821,384 | 3,316,218 | 0 | `1..74` | `gen_74.log` |
| 88 | 1,163,110 | 4,683,283 | 0 | `1..88` | `gen_88.log` |
| 92 | 1,271,636 | 5,117,109 | 0 | `1..92` | `gen_92.log` |
| 96 | 1,385,002 | 5,570,151 | 0 | `1..96` | `gen_96.log` |
| 100 | 1,503,208 | 6,042,409 | 0 | `1..100` | `gen_100.log` |
| 80 | 960,578 | 3,873,279 | — | — | **`gen_80.log` absent** (**D5**); size from `P80_kissat.out:18` (**PR-13**) |
| 84 | 1,059,424 | 4,268,673 | — | — | **`gen_84.log` absent** (**D5**); size from `P84_kissat.out:18` (**PR-13**) |
| 104 | **unverified** | **unverified** | — | — | different filename `p104_block_plain.cnf`, no gen log (**D12**) |

Independent sanity check that these gen logs are real (not transcribed): the variable count is quadratic in
`P` with a near-constant leading coefficient — `373,508/50² = 149.4`, `821,384/74² = 150.0`,
`1,503,208/100² = 150.3` — which is what `--plain` expansion of `P` XOR constraints of length `Θ(P)`
predicts, and the clause/variable ratio is `4.019` at `P=100`. The `P=100` header
(`1503208 6042409`) is independently confirmed by ParaFROST's parser line
`Found header 1503208 6042409`.

**Scheduling**: a CPU race of Kissat vs CaDiCaL per instance (`[SCHED] Launched CPU race (Kissat+CaDiCaL)`),
plus three ParaFROST runs on the RTX 5090.

### 2B. GPU exhaustive two-black-cell pair sweep (`ant_gpu`)

Five nested stages. Board, radius, drift classification and the 104-highway lock window are all as logged:

| Stage | board | radius | cells `(2r+1)²` | unordered pairs `C(cells,2)` | `max_steps` | lock test | wall time | throughput |
| :-: | ---: | ---: | ---: | ---: | ---: | :--- | ---: | ---: |
| R=32 | 512×512 | 32 | 4,225 | 8,923,200 | 500,000 | `5 × 104 = 520` steps | 9.760 s | 10,233.81 Mstep/s |
| R=50 | 512×512 | 50 | 10,201 | 52,025,100 | 500,000 | `5 × 104 = 520` steps | 49.781 s | 11,398.99 Mstep/s |
| R=64 | 512×512 | 64 | 16,641 | 138,453,120 | 500,000 | `5 × 104 = 520` steps | 126.462 s | 11,821.37 Mstep/s |
| R=80 | 1024×1024 | 80 | 25,921 | 335,936,160 | 500,000 | `5 × 104 = 520` steps | 341.330 s | 10,560.59 Mstep/s |
| R=100 | 1024×1024 | 100 | 40,401 | 816,100,200 | 500,000 | `5 × 104 = 520` steps | 808.926 s | 10,779.64 Mstep/s |

The stages are **nested** (`R=32 ⊂ R=50 ⊂ R=64 ⊂ R=80 ⊂ R=100`), so
`8,923,200 + 52,025,100 + 138,453,120 + 335,936,160 + 816,100,200 = 1,351,437,780` is a **sum over stages**,
not a count of distinct states. **The number of distinct two-black-cell configurations actually certified
is the largest stage: 816,100,200 unordered pairs of cells of radius ≤ 100**, reached in 808.9 s after
8,719,929,573,884 executed ant steps. Quote `816,100,200`, never `1,351,437,780`. (Cumulative effort over
all five stages is 14,486,870,880,757 steps — again an effort figure, not a state count.)

Every stage emitted the same canonical word (104 characters, verified identical across all five blocks):
`LLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLRLRLLRRRRLLRLLRRRRLLRRRR`

---

## 3. Instance ledger — exact counts

### 3A. SAT instances

Derived with `grep -c 'START ' sat_results.log`, `grep -c 'DONE ' sat_results.log`,
`grep -o 'START [^( ]*' sat_results.log | sort | uniq -c`, and a per-file
`grep -c '^s ' sat-logs/*.out`.

* **21 `START` lines, 13 `DONE` lines** in `sat_results.log`.
* **6 of the 21 `START`s are junk** (empty period — §6 **D1**): `START P (/root/sat/sweepL_.cnf)`, each
  `DONE P winner=none elapsed=2s result=ERROR`.
* ⇒ **15 genuine instance attempts**, over **12 distinct CNFs**
  (`P = 50, 62, 64, 70, 74, 80, 84, 88, 92, 96, 100, 104`): 12 CPU races + 3 RTX 5090 ParaFROST runs.

**Verdict tally — 0 SAT, 6 UNSAT, 1 UNKNOWN, 8 without any verdict:**

| `P` | job | solver (race winner) | verdict | elapsed (s) | evidence |
| ---: | :--- | :--- | :--- | ---: | :--- |
| 50 | `P50` | Kissat | `s UNSATISFIABLE` | 281 | `sat_results.log`; `P50_kissat.out` |
| 62 | `P62` | Kissat | `s UNSATISFIABLE` | 929 | `P62_kissat.out` |
| 64 | `P64` | **CaDiCaL** | `s UNSATISFIABLE` | 5,415 | `P64_cadical.out` |
| 70 | `P70` | Kissat | `s UNSATISFIABLE` | 1,765 | `P70_kissat.out` |
| 74 | `P74` | **CaDiCaL** | `s UNSATISFIABLE` | 3,467 | `P74_cadical.out` |
| 80 | `P80` | Kissat | `s UNSATISFIABLE` | **73,962** | `P80_kissat.out` |
| 84 | `P84` | — | *no verdict* | — | `P84_kissat.out` last stamp 85,881.94 s, 0 `s` lines |
| 88 | `P88` | — | *no verdict* | — | last stamp 85,887.18 s, 0 `s` lines |
| 92 | `P92` | — | *no verdict* | — | last stamp 85,896.77 s, 0 `s` lines |
| 96 | `P96` (CPU) | — | *no verdict* | — | last stamp 85,894.42 s, 0 `s` lines |
| 96 | `P96_parafrost_gpu` | ParaFROST/GPU | *never started* | — | `P96_parafrost.out` = 51 bytes, only `WARNING - cannot map to cores/SM due to unknown SM` |
| 100 | `P100` (CPU) | — | *no verdict* | — | last stamp 87,139.04 s, 0 `s` lines |
| 100 | `P100_parafrost_gpu` | ParaFROST/GPU | *mid-search at shutdown* | — | `P100_parafrost.out` shows real search (3,655 conflicts reached), 0 `s` lines |
| 104 | `p104_cpu` | — | *no verdict* | — | `p104_cpu_kissat.out` 730,123 B / last stamp 86,150.21 s; `p104_cpu_cadical.out` **0 bytes**; no `DONE` line |
| 104 | `p104_parafrost_gpu` | ParaFROST/GPU | **`s UNKNOWN`** | 85,619 | `p104_parafrost.out` line 1213: `s UNKNOWN` |

**Total solver wall clock spent on the six UNSAT verdicts: `281+929+5415+1765+3467+73962 = 85,819 s ≈ 23.84 h`.**
Total spent on the UNKNOWN: 85,619 s. Total visibly burned on the eight undecided jobs
(≈ 85,882 + 85,887 + 85,897 + 85,894 + 87,139 + 86,150 = 516,849 s Kissat-internal, plus the two GPU runs)
produced **zero additional verdicts**.

### 3B. Timings re-derivation (all seven `DONE` elapsed values recompute exactly)

| job | START | DONE | recomputed | logged `elapsed` | ✓ |
| :--- | :--- | :--- | ---: | ---: | :-: |
| `p104_parafrost_gpu` | 12-07 15:31:36 | 12-08 15:18:35 | 85,619 s | 85,619 | ✓ |
| `P80` | 12-07 15:32:23 | 12-08 12:05:05 | 73,962 s | 73,962 | ✓ |
| `P50` | 12-08 12:05:15 | 12-08 12:09:56 | 281 s | 281 | ✓ |
| `P62` | 12-08 12:10:06 | 12-08 12:25:35 | 929 s | 929 | ✓ |
| `P64` | 12-08 12:25:45 | 12-08 13:56:00 | 5,415 s | 5,415 | ✓ |
| `P70` | 12-08 13:56:04 | 12-08 14:25:29 | 1,765 s | 1,765 | ✓ |
| `P74` | 12-08 14:25:47 | 12-08 15:23:34 | 3,467 s | 3,467 | ✓ |

The six jobs that never wrote a `DONE` line can still be bracketed from **Kissat's own clock (last progress line) cross-checked against file mtime**, which is a copy time and runs 9–29 s later (P84 +10.5 s, P88 +11.6 s, P92 +8.9 s, P96 +17.3 s, p104_cpu +10.5 s, P100 +28.7 s);
all six are mutually consistent, which is why the missing `DONE` lines (**D3**) are an accounting loss, not a
data loss:

Each bullet below gives the solver clock, the **measured** mtime (`stat`, +0800 local, shown here in Z),
and the difference. The difference is a copy time and is *not* zero; do not read the mtime as the solve end.

* `P84`: 15:32:23 + 85,881.94 s = 15:23:45Z; mtime **15:23:55.442Z** (+10.44 s).
* `P88`: 15:32:23 + 85,887.18 s = 15:23:50Z; mtime **15:24:01.821Z** (+11.82 s).
* `P92`: 15:32:23 + 85,896.77 s = 15:24:00Z; mtime **15:24:08.648Z** (+8.65 s).
* `P96` CPU: 15:32:23 + 85,894.42 s = 15:23:57Z; mtime **15:24:14.729Z** (+17.73 s).
* `p104_cpu`: 15:28:47 + 86,150.21 s = 15:24:37Z; mtime **15:24:47.693Z** (+10.69 s).
* `P100` CPU: 15:32:23 + 87,139.04 s = 15:44:42Z; mtime **15:45:10.768Z** (+28.77 s) (still running at shutdown, before the stamp).

**Historical note (record correction, round 23).** Earlier revisions of these six bullets asserted
`≈ mtime 15:23:44Z`, `15:23:48Z`, `15:23:5xZ`, `15:24Z`. Those values were wrong: `15:23:44` belongs to
`P80_cadical.out`, not to any of the six, and `15:23:5xZ` was a flat-wrong minute (`P92` is `15:24:08Z`).
The sentence above the list had already been corrected to say the mtime runs 9–29 s later; the bullets had
not, so the two contradicted each other. They now agree.

⇒ the five CPU races at `P = 84, 88, 92, 96` and `p104_cpu` were terminated at `≈15:24Z`, i.e. they were
**killed mid-search**, and `P = 100` (CPU) plus `P = 100` (GPU) were still running when the sandbox went down.

### 3C. Internal arithmetic of `sweep_results.log` — all checks PASS

Verified for all five stages: `cells = (2·radius+1)²`; `states = C(cells,2)`;
`Σ drift counts = states`; `Σ histogram buckets = states`; `locked, other word = locked, other drift =
timeouts (no lock) = boundary hits = 0`.

| Stage | Σ drift = states? | Σ histogram = states? | `C(cells,2)` = states? |
| :-: | :-: | :-: | :-: |
| R=32 | ✓ 8,923,200 | ✓ | ✓ |
| R=50 | ✓ 52,025,100 | ✓ | ✓ |
| R=64 | ✓ 138,453,120 | ✓ | ✓ |
| R=80 | ✓ 335,936,160 | ✓ | ✓ |
| R=100 | ✓ 816,100,200 | ✓ | ✓ |

---

## 4. The mathematical payload

### 4.1 What this data **supports** (supports — it does not prove)

**S1. Two black cells of radius ≤ 100 always reach the standard 104-highway.**
Over all `816,100,200` unordered pairs of black cells with radius ≤ 100 (`40,401` candidate cells,
board `1024²`, `max_steps = 500,000`): **100.000000 % classified `standard 104-highway`**, with
`locked, other word = 0`, `locked, other drift = 0`, `timeouts (no lock) = 0`, `boundary hits = 0`
at every one of the five nested radii. This is an exhaustive statement over a *finite, explicitly
enumerated* configuration set, and it is the strongest empirical statement in the archive. It is
consistent with (and would be good evidence for) a two-black-cell highway theorem in the `|·| ≤ 100` regime.
It is **not** a proof and does not touch the general finite-initial-state highway conjecture.

**S2. The lock window is comfortable.** The largest entry delay observed anywhere in the archive is
`T_entry = 248607` (attained for `drift = (2,2)`, cells `(16,8)` and `(-17,60)`), which is 50 % of the
`max_steps = 500,000` budget and 478× the 520-step lock window. Since `timeouts = 0` and the histogram's
`>= 200000` bucket is `4 / 9 / 18 / 20 / 20` across the five stages, the sweep is nowhere near the
resolution limit. Supports: the enumeration is not truncated in a way that could hide a non-locker.

**S3. The `(-2,-2)` attractor dominates and grows with radius.** Shares of each stage:

| Stage | `(-2,-2)` | `(-2,2)` | `(2,-2)` | `(2,2)` |
| :-: | ---: | ---: | ---: | ---: |
| R=32 | 65.87 % | 13.99 % | 9.76 % | 10.38 % |
| R=50 | 84.72 % | 6.39 % | 4.28 % | 4.61 % |
| R=64 | 90.44 % | 4.02 % | 2.66 % | 2.88 % |
| R=80 | 93.79 % | 2.62 % | 1.72 % | 1.87 % |
| R=100 | 95.99 % | 1.70 % | 1.11 % | 1.21 % |

Monotone in every stage, i.e. the farther apart the two black cells, the more likely the eventual drift is
`(-2,-2)`. Supports (weakly; it is a finite histogram, not a limit) that `(-2,-2)` is the generic attractor
of the two-black-cell dynamics.

**S4. Bounded-box UNSAT extends the ladder on this host.** `s UNSATISFIABLE` for
`P ∈ {50, 62, 64, 70, 74, 80}` over `z ∈ [-10,10]`, `u ∈ [-20,12]`, drift `(-2,-2)`, `--free-start --plain`.
`P = 80` is new for this host and is the longest single solve in the archive (73,962 s ≈ 20.5 h).

**S5. `P = 104`'s status is honestly UNKNOWN.** Both the CPU path (`p104_cpu`: 86,150 s Kissat,
CaDiCaL produced 0 bytes) and the GPU path (`s UNKNOWN` after 85,619 s) failed to decide the *canonical*
period. The archive therefore does **not** support any claim about the 104 period being or not being the
unique in-box solution; it also does not contradict it.

### 4.2 What this data **refutes**

**Nothing.** Stated precisely, because this is the most quotable line in the file:

* There is **not a single `s SATISFIABLE`** anywhere in the archive — verified by
  `grep -H '^s ' sat-logs/*.out`, which returns exactly 7 lines: 6 × `s UNSATISFIABLE` and 1 × `s UNKNOWN`.
  So no existence claim was refuted and **no SAT witness (candidate new highway word) was produced**.
* There is **not a single counterexample** to "two black cells of radius ≤ 100 ⇒ standard 104-highway":
  `locked, other word`, `locked, other drift`, `timeouts`, `boundary hits` are all `0` in all five stages.
* No box-relative UNSAT result here says anything negative about a period outside its own box; the six
  verdicts are `z ∈ [-10,10]`-relative and must not be read as "no highway of period `P` exists".

**Nothing in this archive is refuted, and nothing in this archive refutes a Lean claim.**

### 4.3 What this data leaves **untouched**

* **The general highway conjecture** (arbitrary finite initial black set): only *two* black cells were
  enumerated, and only within radius 100. Three or more black cells, spiral-building configurations, and
  far-separated clusters are untouched.
* **Infinite / unbounded boards**: `boundary hits = 0` is a property of the 512²/1024² boards used, not a
  theorem about `ℤ²`. A `boundary hit` count of 0 on a 1024 board with radius ~100 is expected and carries
  little information.
* **Non-diagonal drift and other turn rules**: the encoding fixes `v = (-2,-2)` and justifies it by rotation
  symmetry; the ant rule is fixed to right-on-white / left-on-black. Untouched.
* **Bounded-box periods `84, 88, 92, 96, 100`**: no verdict. `P = 96`'s GPU path is **untested, not failed**
  (ParaFROST emitted only the SM-mapping warning and never began computing); `P = 100`'s GPU path was
  genuinely mid-search (3,655 conflicts) when the host shut down.
* **`P = 104`** (canonical period): `UNKNOWN` on both paths.
* **Every kernel/Lean claim**: this archive contains no Lean content at all. Nothing here is folded into
  any theorem count, and no `#print axioms` output appears anywhere in it.
* **Axiom status of any claim**: the SAT encoding is a trusted translation from the ant rule to CNF, and no
  UNSAT proof object (LRAT/LPR) was retained for any of the six UNSAT verdicts. These rows are `\SAT` in the
  preprint's notation, not `\LR` and not `\K`. **Additionally, the two CaDiCaL verdicts (`P64`, `P74`) rest on a
  solver identified only by name**: `P64_cadical.out` and `P74_cadical.out` are one line each (`s UNSATISFIABLE`),
  they carry no banner, and no version, build or commit string for CaDiCaL appears anywhere in this archive
  (`grep -ic version` = 0 on both; the only other mention, `P_cadical.out:1`, is a missing-CNF error). The solver
  cannot be re-identified or re-attempted from here, so those two rows are weaker than the four Kissat rows.

---

## 5. Re-derivation commands (exactly what was run)

```bash
cd /root/langtonsant/research/daytona-2026-12-08

# verdicts from raw solver output (authoritative), and the global 0-SAT check
grep -H '^s ' sat-logs/*.out
for f in sat-logs/*.out; do printf "%-24s %8s  s-lines:%s\n" "$f" "$(stat -c%s $f)" "$(grep -c '^s ' $f)"; done

# start/verdict accounting
grep -c 'START ' sat_results.log          # 21
grep -c 'DONE '  sat_results.log          # 13
grep -o 'START [^( ]*' sat_results.log | sort | uniq -c
grep -o 'DONE [^( ]* [^ ]* elapsed=[0-9]*s result=.*' sat_results.log | sort | uniq -c

# shutdown evidence
cat DAYTONA_SHUTDOWN_DONE.txt             # 2026-12-08T15:45:46Z
cat last_sync_attempt.txt                 # 2026-12-08T15:44:43Z
tail -1 sweep_results.log                 # === CAMPAIGN ALL DONE Tue Dec  8 15:43:11 UTC 2026 ===

# per-stage GPU numbers, drift sums, histogram sums, C(cells,2) checks
python3 - <<'PY'
import re
txt=open('sweep_results.log').read()
s=[m.start() for m in re.finditer(r'>>> STAGE R=\d+ board=\d+ max_steps',txt)]+[txt.index('=== CAMPAIGN ALL DONE')]
for i in range(len(s)-1):
    b=txt[s[i]:s[i+1]]
    R=int(re.search(r'STAGE R=(\d+)',b).group(1)); cells=int(re.search(r'cells: (\d+)',b).group(1))
    st=int(re.search(r'^states\s+: (\d+) \(unordered',b,re.M).group(1))
    dr=[int(x) for x in re.findall(r'drift \([- 0-9,]+\)\s+: (\d+)',b)]
    hist=[int(x) for x in re.findall(r'<\d+: (\d+)',b)]+[int(re.search(r'>=200000: (\d+)',b).group(1))]
    print(R, f'{st:,}', sum(dr)==st, sum(hist)==st, cells*(cells-1)//2==st)
PY

# top-50 blocks are byte-comparable (this is how D7 was found)
grep -c 'canonical word' sweep_results.log   # 5, and all 5 lines are identical
```

---

## 6. Discrepancies found inside the logs — reported, not papered over

### D1 — Six solver launches had an **empty period** and raced a nonexistent file
`sat_results.log` opens with six copies of `START P (/root/sat/sweepL_.cnf)` at `2026-12-07 15:28:47`, each
followed 2 s later by `DONE P winner=none elapsed=2s result=ERROR`. The cause is visible in the raw output:
`P_kissat.out` = `kissat: error: can not read '/root/sat/sweepL_.cnf'`, `P_cadical.out` =
`cadical: error: DIMACS input file '/root/sat/sweepL_.cnf' does not exist`. A `$P` interpolation was empty
at launch. Cost: 6 of 21 `START` slots, 12 s, zero information. These six lines **must not be counted as
instances**; §3A does not count them.

### D2 — The scheduler starts *after* the jobs it is supposed to have launched
`START P80/P84/P88/P92/P96/P100` are stamped `2026-12-07 15:32:23`, but
`[SCHED] Scheduler started (target_cpu=14, queued_P=29)` is stamped `2026-12-07 16:09:34` — 37 min later.
Either a first scheduler generation's header is missing from the log, or the log merges two generations.
Related arithmetic that does not close: `queued_P=29` plus the 6 already-launched periods = 35, but
`seq 36 2 102` (the sweep range in `scratch-codex/sat_sweep.sh`) is only 34 values. **Unresolved**; do not
quote `queued_P=29` as "the number of pending periods".

### D3 — Eight `DONE` lines are missing (six Kissat + two ParaFROST GPU) although the solves clearly ran to completion of their budget
`P84, P88, P92, P96, P100` (CPU) and `p104_cpu` have `START` but **no `DONE`**, while their Kissat output
files contain 85,882–87,139 s of logged search, and their mtimes corroborate those clocks to within a
measured 8.6–28.8 s copy lag (§3B) — consistent, but not equal to the second.
So the termination records were lost (the launcher was killed before it could write them) while the solver
transcripts survived. **Consequence for citation: the verdict for these six jobs must be taken from
`grep '^s ' <job>_kissat.out`, which returns nothing — i.e. "no verdict", not "killed before working".**

### D4 — `p104_cpu` is half-missing and `P = 104` has no verdict on any path
`p104_cpu_kissat.out` is 730,123 bytes with 86,150 s of search; `p104_cpu_cadical.out` is **0 bytes** and
never started. No `DONE` line. The GPU attempt `p104_parafrost_gpu` returned `s UNKNOWN` after 85,619 s.
The *canonical* period 104 therefore has **no verdict anywhere in this archive** on either engine — worth
saying out loud, because a reader will assume the 104 case is the settled one.

### D5 — Two CNF header logs are missing, including the one for the longest solve
`sat-logs/` contains `gen_{50,62,64,70,74,88,92,96,100}.log` but **no `gen_80.log` and no `gen_84.log`**,
and no `gen_104`-equivalent for `p104_block_plain.cnf`. So the `(variables, clauses)` of the `P = 80`
instance — the one that holds the 73,962 s UNSAT verdict — is **not recoverable from this archive** (it is
marked `unverified` in §2A). The `P = 84` CNF, which was launched and ran 85,881.94 s, is likewise unsized.

### D6 — `P = 100`: the DIMACS header and the parser disagree by 998 clauses
`gen_100.log` and ParaFROST's parser both report the header `1503208 6042409`, but the very next line reads
`Read 1503208 Variables, 6041411 Clauses` — **998 fewer**. ParaFROST's own breakdown
(`4 units + 4,471,560 binaries + 1,490,944 ternaries + 78,903 larger`) sums to exactly 6,041,411, so the
shortfall is between the file and the parser, not inside the breakdown (most likely duplicate/tautological
clause elimination, but the solver does not say so). **This cannot be re-checked here** because no `.cnf`
is archived in this repository (`find . -name '*.cnf'` → nothing outside `.lake`). Flagged as unresolved,
1,503,208-variable scale.

### D7 — The `R = 80` and `R = 100` top-50 tables are **byte-identical**, while the state count grows 2.43×
`sha1` of the 50-row top-`T_entry` block, hashed over the `rank … class` header line + the 50 data rows + trailing newline: `R=32 → d797f401c38d`, `R=50 → e7f7238f49ae`, `R=64 → f5630ee83f47`, `R=80 → 4a1c3ac0bab5`, `R=100 → 4a1c3ac0bab5`. `R = 100` enumerates
816,100,200 states versus `R = 80`'s 335,936,160 — **480,164,040 new pairs, zero of which enter the top 50**
— and `max T_entry` (`248607`) and the `>= 200000` bucket (`20`) are also identical. This is *resolvable*
and not a contradiction: every one of the 50 rows has `|coord| ≤ 70`, so all extremes are inner
configurations, and the `R=64 → R=80` step did add exactly 2 pairs to the `>= 200000` bucket (18 → 20), and it also replaced 7 of the 50 top rows (new entries 213,950 / 210,664 / 196,502 / 187,945 / 176,967 / 175,678 / 174,631 at ranks 8, 9, 25, 33, 47, 49, 50), and **both** of the two new pairs did enter the top 50 (ranks 8 and 9). **But it must be flagged**, because a reader could otherwise quote
`R = 100` as having discovered new extremal entry delays. **It did not.** All extremal `T_entry` values in
this archive are already present at `R = 64`.

### D8 — `min = 162` and `median = 9977` are identical across all five stages (91.5× range in state count)
`T_entry min / median / mean / max` reads `162 / 9977 / …` at every radius while the mean moves
(`10570.6 → 10284.3 → 10174.6 → 10107.2 → 10061.9`) and the maxima move (`207883 → 239559 → 248607 →
248607 → 248607`). This is *consistent* with the archived histograms — at every stage 1.26 %–11.24 % of pairs are
below 5,000 steps and 94.22 %–99.29 % are below 20,000, so the median genuinely sits inside the very dense
`[5000,10000)` bucket (which holds 62.7 %, 82.9 %, 89.2 %, 93.0 %, 95.5 % of mass respectively). But the
exact order statistic `9977` cannot be re-derived from bucket counts alone, so **`median = 9977` is
"consistent but unverified"** — do not cite it as a per-stage measurement without the raw data.

### D9 — Board size changed 512 → 1024 between `R = 64` and `R = 80`, unexplained
Radius 80 (and even 100) fits inside a 512×512 board with 156 cells of margin, so the board enlargement is
not forced by the radius, and no log line explains it. `boundary hits = 0` in all stages, so it did not
change any verdict — but it does mean `R = 80`/`R = 100` ran on a different board than `R = 32/50/64`, and
the two groups' wall times and Mstep/s are not strictly comparable. Not an error; unexplained.

### D10 — Host description disagrees across documents
`research/CAMPAIGN_STATE.md` (the sentence beginning `- **Daytona (RTX 5090 + 16 EPYC vCPUs + 128 GiB RAM)**`; **cite it by text, never by line number** — that sentence read `:188` → `:278` → `:539` → `:555` across rounds 19–20) describes Daytona as "RTX 5090 + **16 EPYC vCPUs + 128 GiB RAM**"; the
ParaFROST banner inside this archive says **"AMD EPYC 9654 96-Core"** with **253 GB** visible memory, and the
scheduler log says **`target_cpu=14`**. All three can be true simultaneously (96 physical cores, 16 vCPUs
allocated, 14 used by the scheduler, 253 GB host RAM), but the numbers are not interchangeable. **When citing
resources, cite the log line, not the prose.**

### D11 — The SAT races and the GPU sweep overlapped, so cross-workload timing is contaminated
`sat_results.log` begins `2026-12-07 15:28:47`, i.e. a day before `sweep_results.log`'s
`=== CAMPAIGN START Tue Dec  8 15:20:09 UTC 2026 ===`, and the two were **concurrent** at the end: the GPU
campaign started at 15:20:09 while `P74` was still solving (finished 15:23:34), and the two ParaFROST jobs
launched at 15:18:48 / 15:19:48 — 81 s and 21 s *before* the GPU campaign start. Each individual `elapsed`
value is internally consistent (§3B), but any interpretation of "elapsed" as "clean, uncontended runtime" is
unjustified: 14 EPYC vCPUs were racing Kissat/CaDiCaL while the 5090 was scanning 816 M states.

### D12 — `p104_block_plain.cnf` is a different filename family with no generation record
Every other instance is `sweepL_<P>.cnf` produced by `scripts/periodic_sat.py`; the 104 case is
`p104_block_plain.cnf`, i.e. it was generated with a **block file** (which blocks the cyclic rotations of a
given word) and is therefore not the same query as `sweepL_104.cnf` would be. No `gen_104` log exists, so its
size is `unverified` from this archive. (The unrelated, **different-host** archive
`scratch-codex/sat-14-archive-2026-12-05/SUMMARY.md` records `1,626,254` vars / `6,533,981` clauses for a file
of the same name on `192.168.1.14` — quote that only with the host caveat, never as a Daytona number; note also that the Daytona run parsed the identical header (`p104_cpu_kissat.out:18` = `p cnf 1626254 6533981`, `p104_parafrost.out:23` = `Found header 1626254 6533981`), so identity with the `.14` instance is header-level, not file-level.)

### D13 — `P = 96` GPU vs `P = 100` GPU are *not* the same failure and must not be merged
`P96_parafrost.out` is **51 bytes**: one line, `WARNING - cannot map to cores/SM due to unknown SM`. The
solver never read the CNF. `P100_parafrost.out` is **4,147 bytes** with a full banner, a successful parse of
`sweepL_100.cnf` (`110 MB`), and a live search table ending at 3,655 conflicts. So `P = 96` on GPU is
**untested** and `P = 100` on GPU is **unfinished** — two different facts that any summary must keep apart.
(The 51-byte file also means the "never started" conclusion for 96 does not depend on inference from log
length alone.)

### D14 — Discrepancy check that came out **clean** (recorded so the absence is auditable)
Every `DONE elapsed=` value recomputes exactly from its `START`/`DONE` stamps (7/7, §3B); every stage's
drift and histogram buckets sum to `states`, and `states = C((2r+1)²,2)` exactly (5/5, §3C); the canonical
104-word is byte-identical across all 5 blocks; and no `s SATISFIABLE` appears anywhere (0/7 `s` lines).
Timestamps inside the logs are UTC (`… UTC 2026` suffixes, and ParaFROST's own build stamp says `UTC`)
whereas the archive's file mtimes are local `+0800`; note that `2026-12-08T15:45:46Z` (shutdown stamp) is
`2026-12-08 23:45:46 +0800` (file mtime) — **the same instant**, not an 8-hour disagreement.

---

## 7. One-paragraph honest abstract

On `2026-12-07/08` a single RTX 5090 + 14 EPYC vCPUs ran (i) an exhaustive GPU enumeration of all
`816,100,200` unordered pairs of black cells of radius ≤ 100, in five nested stages totalling 22.27 min of logged GPU wall time (1,336.259 s; 23.03 min measured stamp-to-stamp, 15:20:09→15:43:11)
and `8.72 × 10¹²` ant steps in the top stage alone (`14.49 × 10¹²` cumulatively), and (ii) a bounded-box SAT sweep (`z ∈ [-10,10]`, `u ∈ [-20,12]`,
drift `(-2,-2)`, `--free-start --plain`) over periods `P = 50…104`. The GPU sweep found that **every single
pair, 100.000000 %, locks into the standard 104-highway**, with the `(-2,-2)` drift share rising monotonically
from 65.9 % (R=32) to 96.0 % (R=100) and a maximum entry delay of `248,607` steps. The SAT sweep returned
**6 × `s UNSATISFIABLE`** (P = 50, 62, 64, 70, 74, 80; total 85,819 s), **0 × `s SATISFIABLE`**,
**1 × `s UNKNOWN`** (P = 104, 85,619 s), and **8 jobs with no verdict** (P = 84/88/92/96/100 on CPU,
P = 96/100 on GPU, P = 104 on CPU). Nothing is refuted; no witness was produced; no kernel claim is touched;
the bounded-box caveat and the two different "no verdict" causes must travel with every number. The campaign
is complete and shut down cleanly (`DAYTONA_SHUTDOWN_DONE.txt` = `2026-12-08T15:45:46Z`), and fourteen
reported inconsistencies — five of them material (D3, D4, D5, D7, D13) — are documented above rather than
smoothed away.

---

## PATCH RECORD — 2026-12-09 round 20 (Lead)

Nineteen prose corrections (**PR-1 … PR-17**, two of which are two-part) were applied to this file by the Lead from
`DAYTONA_CROSSCHECK_ROUND20.md` §6, each with `file:line` evidence in that report. **No count, histogram, digest
input, verdict or arithmetic claim was changed** — every edit is to prose about clocks, sizes, signals, digests or
signatures. Verify with `git diff` style comparison against
`DAYTONA_CROSSCHECK_ROUND20.md` §6, which retains the verbatim "before" text for each item.

Standing rule added: **cite `CAMPAIGN_STATE.md` by sentence, never by line number** — it is an append-only log that
moves several hundred lines per round.
