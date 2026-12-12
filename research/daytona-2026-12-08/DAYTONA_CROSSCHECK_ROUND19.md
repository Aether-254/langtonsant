# Daytona RTX 5090 archive — cross-check ROUND 19 (deep re-verification)

**Auditor**: research sub-agent, 2026-12-09. **Target**: `research/daytona-2026-12-08/SUMMARY.md` (462 lines, mtime `2026-12-09 17:01 +0800`).
**Predecessor**: `DAYTONA_CROSSCHECK_2026-12-09.md` (21/21 headline AGREE, 8 DIFFER, 4 material).
**Method**: every number below was re-derived from the raw bytes of the archive with `grep`/`awk`/`python3`/`stat`. **Nothing is copied from `SUMMARY.md` or from the previous cross-check.** `SUMMARY.md` values appear only in the right-hand columns of the comparison tables, for contrast.
**Scope**: read-only. No `.lean`, no `lake`, no build, no git write. The only file created is this one.
**Clock conventions**: in-log stamps are UTC; `mtime`s are local `+0800`. `15:45:46Z == 23:45:46 +0800` (same instant). Sub-second precision is taken from `st_mtime` floats, not from integer `stat %Y` (the previous cross-check used integers; see §5).

**This round's verdict: 80 checks — 50 AGREE, 16 DIFFER, 3 UNREPRODUCIBLE, 11 NEW facts.**

The three questions this round was asked to go deeper on:

1. **D-9 (host description) — re-attempted. Still NOT ADJUDICABLE**, for a now-stated reason, and the *citation* it rests on is wrong (§1).
2. **Per-stage ant-step / pair-count recomputation — full table given (§2.1–§2.3); 5/5 pair counts and 5/5 throughputs AGREE, and the per-stage ant-step figures that `SUMMARY.md` never printed are supplied.** Independently, the SAT-side effort (`*.out` conflicts/decisions/propagations) is tabulated for the first time (§2.4).
3. **Chronological timeline of the 42 files from in-log DONE stamps (§3): 30 of 42 can be placed, 12 cannot.** GPU stage ordering is internally consistent; the first-generation SAT cohort has two ordering anomalies, one of them material.

Three findings are material and new: the **P=80, P=84 and P=104 CNF sizes are all recoverable from this archive** (`SUMMARY.md` D5/D12 declare them "not recoverable" / "never a Daytona number"); the **race winners are independently recorded inside the solver logs** (`exit 20` vs `raising signal 15` vs CaDiCaL `10 B`/`16 B`); and the **anti-contention caveat is bigger than D11 says** (a live ParaFROST search was resident on the 5090 for the *entire* 23 min of the `ant_gpu` campaign).

---

## 1. D-9 re-attempted — the host description

**The claim under test** (`SUMMARY.md` §6 D10, lines 408–411): `research/CAMPAIGN_STATE.md` "line 188" describes Daytona as "RTX 5090 + **16 EPYC vCPUs + 128 GiB RAM**"; the archive says "AMD EPYC 9654 96-Core" with 253 GB and `target_cpu=14`; "All three can be true simultaneously (96 physical cores, 16 vCPUs allocated, 14 used by the scheduler, 253 GB host RAM)".

### 1.1 What the raw logs actually contain (exhaustive grep)

| Quantity | Is it in the archive? | Exact evidence |
| :--- | :--- | :--- |
| CPU **model string** | yes | `P100_parafrost.out:13` `c  Available CPU: AMD EPYC 9654 96-Core Processor`. The "96-Core" is part of the marketing model name, **not a measured count**. |
| Memory **total visible to a process** | yes | `P100_parafrost.out:14` `c  Available system memory: 253 GB`; identical line in `p104_parafrost.out:14`. |
| Number of **online CPUs** | **no** | no `nproc`, no `lscpu`, no `processor` count, no `/proc/cpuinfo` dump anywhere in the 42 files. |
| **cgroup CPU quota** | **no** | no `/sys/fs/cgroup/**` read is archived. |
| **cgroup memory limit** | **no** | as above. |
| Scheduler's **configured** CPU budget | yes | `sat_results.log:21` `[SCHED] Scheduler started (target_cpu=14, queued_P=29)`. |
| GPU inventory | yes, twice, independently | `sweep_results.log:6` `NVIDIA GeForce RTX 5090 (sm_120, 170 SMs, 31.4 GiB)`; `P100_parafrost.out:18` `1 x NVIDIA GeForce RTX 5090 @ 2.48GHz (compute cap: 12.0)` + `:20` `31 GB`. |
| Kernel / host id | yes | Kissat banner `P50_kissat.out:10` and ParaFROST `:15`: `Linux 9d97475f-2b0d-4407-bec0-9ac995435c6c 6.8.0-78-generic x86_64`. |

### 1.2 Adjudication

* **The substantive question (how many vCPUs / how much RAM the container had) remains NOT ADJUDICABLE from this archive**, and *why* is now explicit: the two numbers that are in the archive are both **host-level readings that a container cannot restrict**. `AMD EPYC 9654 96-Core` is a vendor model string baked into the binary's `cpuid` path; `253 GB` is what `/proc/meminfo` reports, and `meminfo` is **not namespaced**, so it reports host memory even inside a 128 GiB cgroup. Therefore **`253 GB` cannot refute "128 GiB"** and does not support 253 GiB of usable RAM either. Symmetrically, `target_cpu=14` is an **input parameter of the scheduler**, not a measurement — it is evidence of what the operator told the scheduler, not of what the machine had.
* **One sub-claim is adjudicable and is wrong: the line number.** The Daytona resource sentence is at `research/CAMPAIGN_STATE.md:278` — `- **Daytona (RTX 5090 + 16 EPYC vCPUs + 128 GiB RAM)** — **CAMPAIGN COMPLETE & SHUT DOWN CLEANLY …**`. Line 188 of that file is a `Round76Rank3Excursion.lean` entry. `SUMMARY.md:408` and the previous cross-check both propagate `188`. **DIFFER** (citation only; the quoted text is verbatim correct).
* **A second sub-claim is weakened, not refuted:** `SUMMARY.md:450` ("a single RTX 5090 + 14 EPYC vCPUs ran …") states the scheduler *parameter* as hardware. The archive supports "a scheduler configured with `target_cpu=14`", nothing more.
* Consistent with the "narrow" reading: the archive's own concurrency never needs more than 14 CPUs, and may need exactly 14 — see §3.4 (7 live Kissat processes, ≤14 CPU-bound solver processes, during `15:20:09–15:23:34`). That is *weak* evidence for ≥14 available CPUs; it cannot distinguish 14, 16 or 96.

### 1.3 Exactly what data would settle it (1 command, ~1 s, on the sandbox)

```
nproc; getconf _NPROCESSORS_ONLN; grep -c ^processor /proc/cpuinfo
cat /sys/fs/cgroup/cpu.max 2>/dev/null || cat /sys/fs/cgroup/cpu/cpu.cfs_quota_us
cat /sys/fs/cgroup/memory.max 2>/dev/null || cat /sys/fs/cgroup/memory/memory.limit_in_bytes
free -b; lscpu | head -20; nvidia-smi -L
```

`cpu.max` of `1600000 100000` would prove 16 CPUs; `1400000 100000` would prove 14. None of this exists in the archive, and no Daytona sandbox is running, so **no re-attempt can close it from here**. The provider's own sandbox-creation record (spec JSON) would be the authoritative source; it is not archived either.

---

## 2. Per-stage recomputation from the raw logs

> **Note on file families.** The five GPU stages live in `sweep_results.log` (a 417-line, 21,300-byte top-level file), **not** in `sat-logs/*.out`. The 29 `sat-logs/*.out` solver transcripts contain **no ant-step and no pair-count data at all** — their effort columns are conflicts / decisions / propagations. Both families are recomputed below: §2.1–§2.3 the ant/pair data, §2.4–§2.5 the SAT effort and CNF sizes.

### 2.1 Master table — pairs and ant steps, SUMMARY vs recomputed

Column keys: `cells` recomputed as `(2r+1)²`; `pairs` recomputed as `C(cells,2) = cells·(cells−1)/2`; `steps` and `wall` transcribed from the log and then re-checked against the throughput field; `rec. Mstep/s = steps / wall`.

| Stage | SUMMARY cells | rec. cells | SUMMARY pairs | rec. `C(cells,2)` | SUMMARY ant steps | **rec. ant steps** | SUMMARY wall | rec. wall | SUMMARY Mstep/s | **rec. Mstep/s** | Δ (ppm) | Verdict |
| :-: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :-: |
| R=32 | 4,225 | **4,225** | 8,923,200 | **8,923,200** | *not stated* | **99,882,778,835** | 9.760 s | 9.760 | 10,233.81 | **10,233.89** | +7.9 | AGREE (cells/pairs/throughput) |
| R=50 | 10,201 | **10,201** | 52,025,100 | **52,025,100** | *not stated* | **567,451,716,669** | 49.781 s | 49.781 | 11,398.99 | **11,398.96** | −2.5 | AGREE |
| R=64 | 16,641 | **16,641** | 138,453,120 | **138,453,120** | *not stated* | **1,494,957,211,843** | 126.462 s | 126.462 | 11,821.37 | **11,821.39** | +2.1 | AGREE |
| R=80 | 25,921 | **25,921** | 335,936,160 | **335,936,160** | *not stated* | **3,604,649,599,526** | 341.330 s | 341.330 | 10,560.59 | **10,560.60** | +0.9 | AGREE |
| R=100 | 40,401 | **40,401** | 816,100,200 | **816,100,200** | 8,719,929,573,884 | **8,719,929,573,884** | 808.926 s | 808.926 | 10,779.64 | **10,779.64** | −0.2 | AGREE |
| **Σ** | — | — | 1,351,437,780 | **1,351,437,780** | 14,486,870,880,757 (cumulative) | **14,486,870,880,757** | — | — | — | — | — | AGREE |

Reading notes, all recomputed:

* `cells = (2r+1)²` holds **5/5** exactly: `65²=4225`, `101²=10201`, `129²=16641`, `161²=25921`, `201²=40401`.
* `pairs = C(cells,2)` holds **5/5** exactly, and `pairs` equals the `states` field printed twice per block (header line and summary line) at **10/10** occurrences.
* The five per-stage `steps executed` values above are **new data**: `SUMMARY.md` prints only the top-stage and the cumulative figure. Their sum reproduces the cumulative figure **exactly** (`14,486,870,880,757`), which is the check that makes the five individually trustworthy.
* `Σ pairs = 8,923,200 + 52,025,100 + 138,453,120 + 335,936,160 + 816,100,200 = 1,351,437,780` — **AGREE**, and it is correctly *not* a state count: the stages are nested squares, so the union is the largest stage, `816,100,200`. **AGREE**.
* **Throughput**: recomputing `steps/wall` from the *printed* 3-decimal wall time reproduces the printed Mstep/s to within **±8 ppm** at all five stages. The residual is the wall-time rounding (the kernel divided by the unrounded float). **AGREE (rounding-level)**. Do not treat the ±8 ppm as a discrepancy; treat it as the precision of the printed field.
* Average steps per enumerated pair is **not** in `SUMMARY.md` and falls monotonically: `11,193.61 / 10,907.27 / 10,797.57 / 10,730.16 / 10,684.88`. **NEW**.

### 2.2 Per-stage internal arithmetic (all recomputed, all 5/5)

| Stage | Σ drift counts = `states` | Σ histogram = `states` | `standard 104-highway` = `states` | Σ of the 4 zero counters | `T_entry` rank-1 = printed `max` | top-50 rows non-increasing | top-50 rows with `T ≥ 200000` = `>=200000` bucket |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| R=32 | ✓ 8,923,200 | ✓ | ✓ 8,923,200 | 0+0+0+0 | ✓ 207,883 | ✓ 50/50 | 4 = 4 ✓ |
| R=50 | ✓ 52,025,100 | ✓ | ✓ | 0 | ✓ 239,559 | ✓ | 9 = 9 ✓ |
| R=64 | ✓ 138,453,120 | ✓ | ✓ | 0 | ✓ 248,607 | ✓ | 18 = 18 ✓ |
| R=80 | ✓ 335,936,160 | ✓ | ✓ | 0 | ✓ 248,607 | ✓ | 20 = 20 ✓ |
| R=100 | ✓ 816,100,200 | ✓ | ✓ | 0 | ✓ 248,607 | ✓ | 20 = 20 ✓ |

Drift shares, recomputed from the four `drift (...)` lines divided by `states` — **AGREE with the SUMMARY S3 table to the quoted 2 dp at 20/20 cells**:

| Stage | `(-2,-2)` | `(-2,2)` | `(2,-2)` | `(2,2)` | Σ |
| :-: | ---: | ---: | ---: | ---: | :-: |
| R=32 | 65.87 % | 13.99 % | 9.76 % | 10.38 % | 100 % |
| R=50 | 84.72 % | 6.39 % | 4.28 % | 4.61 % | 100 % |
| R=64 | 90.44 % | 4.02 % | 2.66 % | 2.88 % | 100 % |
| R=80 | 93.79 % | 2.62 % | 1.72 % | 1.87 % | 100 % |
| R=100 | 95.99 % | 1.70 % | 1.11 % | 1.21 % | 100 % |

Canonical word: 5 occurrences, all length **104**, all byte-identical (`sha1 61b8026d40d3…` over the word alone), **46 `L` / 58 `R`**. **AGREE**. (The L/R split is new but not load-bearing; it is a cheap future drift check.)

### 2.3 `T_entry` order statistics — what is and is not reproducible

The histogram is `<1000 <2000 <5000 <10000 <20000 <50000 <100000 <200000 >=200000`. Recomputing cumulative mass:

| Stage | `<5000` | `<10000` | `<20000` | `>=200000` (count) |
| :-: | ---: | ---: | ---: | ---: |
| R=32 | **11.24 %** | 73.98 % | **94.22 %** | 4 |
| R=50 | **4.88 %** | 87.76 % | **97.32 %** | 9 |
| R=64 | **3.03 %** | 92.26 % | **98.32 %** | 18 |
| R=80 | **1.96 %** | 94.94 % | **98.91 %** | 20 |
| R=100 | **1.26 %** | 96.72 % | **99.29 %** | 20 |

* `min = 162` at all five stages: **AGREE** (and consistent — the `<1000` bucket is non-empty at every stage).
* `max = 207,883 / 239,559 / 248,607 / 248,607 / 248,607`: **AGREE** (equals rank-1 of each top-50 table, 5/5).
* `mean = 10570.6 / 10284.3 / 10174.6 / 10107.2 / 10061.9`: these are **consistent but not exactly reproducible**. Bucket-only bounds on the mean, `Σ lo·n / N … Σ hi·n / N`, are `[6589, 13814] / [5759, 11811] / [5482, 11147] / [5315, 10750] / [5205, 10486]`; every printed mean lies inside its interval (**AGREE, admissible**). The intervals are wide — the widest spans `5,205 … 10,486` around a printed `10,061.9` — so the printed means are corroborated only to one significant figure.
* `median = 9977` at all five stages: the histograms pin the median to the **half-open bucket `[5000, 10000)` at 5/5 stages** (cumulative `<5000` is 1.26–11.24 %, i.e. < 50 %; cumulative `<10000` is 73.98–96.72 %, i.e. > 50 %). **`9977` is admissible but 5,000 and 9,999 are equally admissible. `median = 9977` is therefore UNREPRODUCIBLE from this archive** — every bucket-level statistic agrees with it, and nothing in the archive can distinguish it from any other value in `[5000, 10000)`. Reproducing it needs the per-pair `T_entry` dump (or the GPU kernel's sort), neither of which is archived.

### 2.4 SAT effort per job, recomputed from `sat-logs/*.out` (new table)

Kissat's periodic line format was **verified by column-matching**, not assumed: with `time` counted as the 1st number after the `-`/`i`/`u`/`e` flag, the **6th is `restarts`** and the **8th is `conflicts`**, because on every completed run they reproduce the final statistics block (P50: `37983` / `509,790` vs final `37983` / `509,882`; P80: `6393521` / `150,935,095` vs final `6393521` / `150,935,218`).

| job | CNF header `vars / clauses` | bytes read | terminal marker | elapsed (s) | conflicts reached | decisions | propagations |
| :--- | ---: | ---: | :--- | ---: | ---: | ---: | ---: |
| P50 | 373,508 / 1,520,334 | 27,758,969 | `c exit 20` | 280.18 | 509,882 | 4,447,688 | 5,244,535,355 |
| P62 | 575,666 / 2,331,804 | 43,018,872 | `c exit 20` | 928.62 | 1,219,659 | 10,105,046 | 13,786,042,232 |
| P64 | 613,594 / 2,483,863 | 45,879,625 | `c raising signal 15 (SIGTERM)` | 5,414.51 | 17,386,839 | 62,930,286 | 32,513,045,966 |
| P70 | 734,638 / 2,968,864 | 55,005,671 | `c exit 20` | 1,763.40 | 2,821,677 | 16,938,371 | 21,859,584,178 |
| P74 | 821,384 / 3,316,218 | 61,543,376 | `c raising signal 15 (SIGTERM)` | 3,466.92 | 4,497,786 | 26,159,006 | 35,069,218,817 |
| P80 | **960,578 / 3,873,279** | 72,029,751 | `c exit 20` | 73,958.48 | 150,935,218 | 449,819,779 | 208,141,051,979 |
| P84 | **1,059,424 / 4,268,673** | 79,883,076 | *none* | 85,881.94 † | 152,942,269 ‡ | — | — |
| P88 | 1,163,110 / 4,683,283 | 88,319,976 | *none* | 85,887.18 † | 136,602,965 ‡ | — | — |
| P92 | 1,271,636 / 5,117,109 | 97,148,988 | *none* | 85,896.77 † | 125,665,051 ‡ | — | — |
| P96 (CPU) | 1,385,002 / 5,570,151 | 106,370,040 | *none* | 85,894.42 † | 117,275,370 ‡ | — | — |
| P100 (CPU) | 1,503,208 / 6,042,409 | 115,982,952 | *none* | 87,139.04 † | 96,490,550 ‡ | — | — |
| p104_cpu | **1,626,254 / 6,533,981** | 126,025,077 | *none* | 86,150.21 † | 104,087,944 ‡ | — | — |

† last progress-line clock, **not** a completion time (no `process-time` line was ever printed).
‡ the 8th number of the **last progress line** — a lower bound on the conflicts actually burned, because the line is written only every 14–21 s (median) and up to 172 s apart (max).

Two first-time aggregates from these columns:

* The **12 Kissat processes that ran** burned **910,435,210 conflicts**; the **six that returned no verdict** account for **733,064,149 = 80.52 %** of that, for zero verdicts. `SUMMARY.md` reports the wasted *time* (516,849 s) but has no effort figure.
* The four Kissat-won UNSAT verdicts cost `281+929+1765+73962 = 76,937 s`; the two CaDiCaL-won ones cost `5415+3467 = 8,882 s`; total **85,819 s** — **AGREE**.

`DONE elapsed` vs the winning solver's own clock, 6/6 recomputed: `281 vs 280.18 (+0.82)`, `929 vs 928.62 (+0.38)`, `5415 vs 5414.51 (+0.49)`, `1765 vs 1763.40 (+1.60)`, `3467 vs 3466.92 (+0.08)`, `73962 vs 73958.48 (+3.52)`. So `DONE elapsed` is stamp-to-stamp wall time and is always slightly **larger** than the solver's process time — consistent with launch/exec overhead. **AGREE**, and it means the `elapsed` column is not contaminated by the clock being CPU-time.

ParaFROST, `p104_parafrost.out`: `DONE … elapsed=85619 s` vs `c Solver time : 85591.180 sec` (`:1229`) — a **27.82 s** residual, consistent with banner + `Parsing … in 0.94 seconds` + CNF read. `c Conflicts : 54293170` (`:1245`). **AGREE**.

### 2.5 CNF size ledger — now complete for all 12 instances

`SUMMARY.md` §2A marks `P = 80`, `P = 84` and `P = 104` as `unverified`, and D5/D12 assert the sizes are **not recoverable from this archive**. That is false. Every Kissat transcript prints the DIMACS header it parsed, and ParaFROST prints it too:

| `P` | vars | clauses | **source of the size** | `gen_<P>.log` present? | agrees with `gen` log? |
| ---: | ---: | ---: | :--- | :-: | :-: |
| 50 | 373,508 | 1,520,334 | `gen_50.log`; `P50_kissat.out:18` | yes | ✓ |
| 62 | 575,666 | 2,331,804 | `gen_62.log`; `P62_kissat.out:18` | yes | ✓ |
| 64 | 613,594 | 2,483,863 | `gen_64.log`; `P64_kissat.out:18` | yes | ✓ |
| 70 | 734,638 | 2,968,864 | `gen_70.log`; `P70_kissat.out:18` | yes | ✓ |
| 74 | 821,384 | 3,316,218 | `gen_74.log`; `P74_kissat.out:18` | yes | ✓ |
| **80** | **960,578** | **3,873,279** | **`P80_kissat.out:18`** `c parsed 'p cnf 960578 3873279' header`; 72,029,751 B | **no** | n/a |
| **84** | **1,059,424** | **4,268,673** | **`P84_kissat.out:18`** `c parsed 'p cnf 1059424 4268673' header`; 79,883,076 B | **no** | n/a |
| 88 | 1,163,110 | 4,683,283 | `gen_88.log`; `P88_kissat.out:18` | yes | ✓ |
| 92 | 1,271,636 | 5,117,109 | `gen_92.log`; `P92_kissat.out:18` | yes | ✓ |
| 96 | 1,385,002 | 5,570,151 | `gen_96.log`; `P96_kissat.out:18` | yes | ✓ |
| 100 | 1,503,208 | 6,042,409 | `gen_100.log`; `P100_kissat.out:18`; `P100_parafrost.out:23` | yes | ✓ |
| **104** | **1,626,254** | **6,533,981** | **`p104_cpu_kissat.out:18`** *and* **`p104_parafrost.out:23`** (`Found header 1626254 6533981`); 126,025,077 B | **no** | n/a |

Independent consistency checks on the two newly recovered rows and the disputed one:

* The variance-per-`P`² ratio, `vars/P²`, is monotone and tight across the whole family, in `P` order: `149.403 (50), 149.757 (62), 149.803 (64), 149.926 (70), 149.997 (74), 150.090 (80), 150.145 (84), 150.195 (88), 150.241 (92), 150.282 (96), 150.321 (100), 150.356 (104)`. The two recovered rows (`P=80` at `150.090`, `P=104` at `150.356`) sit exactly where the nine gen-logged points interpolate, so they are not transcription artefacts.
* `clauses/vars` falls monotonically across the family from **4.0704** (`P=50`) to **4.0178** (`P=104`), with `P=80` at `4.0322` and `P=100` at `4.0197` (which is `SUMMARY.md` §2A's quoted `4.019`, **AGREE**).
* **Unit trap, resolved:** ParaFROST prints `Size: 120.187 MB` for the P=104 CNF while Kissat read `126,025,077 bytes`. These are the same file: `126,025,077 / 2²⁰ = 120.187`. Likewise `115,982,952 / 2²⁰ = 110.610` = ParaFROST's `110 MB`. **AGREE (MiB vs MB).**
* `gen_*.log` honesty: all **9/9** archived gen logs agree with the corresponding solver parse header, so the gen logs are genuine generator output, not hand-written summaries. **AGREE**.

**D6 generalises (new):** the P=100 "header − parser" gap (6,042,409 − 6,041,411 = **998**) is not a one-off. P=104 shows **4,032** (6,533,981 − 6,529,949), and in both cases ParaFROST's own clause-class breakdown sums to **exactly** the read count (P=104: `1,038 units + 4,832,149 binaries + 1,611,271 ternaries + 85,491 larger = 6,529,949`). The gap is therefore inside the parser (duplicate/tautological elimination), identically on two instances. The *cause* is still not stated by the solver → **cause UNREPRODUCIBLE**, arithmetic **AGREE**.

**CaDiCaL's identity is UNREPRODUCIBLE.** The two CaDiCaL files that matter are **16 bytes** (`s UNSATISFIABLE\n`) and the four losers are **10 bytes** (`c UNKNOWN\n`). No CaDiCaL banner, version, build date or commit is archived anywhere. Two of the six UNSAT verdicts therefore name a solver whose version cannot be recovered — a real (small) hole in the trust chain that `SUMMARY.md` does not flag, while it *does* record Kissat 4.0.4 (`8af8e56f…`, built `Mon Dec 7 15:26:59 UTC 2026`) and ParaFROST v4.1.1.

---

## 3. Chronological timeline of the 42 files from in-log DONE stamps

Method: each file is keyed to the **last timestamp printed inside a log**, never to its mtime. Three grades:

* **EXACT** — an explicit `DONE`/`STAGE DONE`/file-content stamp exists.
* **DERIVED** — no explicit end stamp; obtained as `START + last Kissat progress clock`, or from a `[SCHED] Generating …` line.
* **NONE** — no in-log timestamp of any kind; the file cannot be placed (its mtime is a *copy* time, see §3.3).

### 3.1 The 30 placeable files (UTC)

| # | file | in-log time | grade | provenance |
| -: | :--- | :--- | :-: | :--- |
| 1 | `sat-logs/P_kissat.out` | 12-07 15:28:49 | EXACT | `DONE P winner=none elapsed=2s result=ERROR` (`sat_results.log:8-13`) |
| 2 | `sat-logs/P_cadical.out` | 12-07 15:28:49 | EXACT | same |
| 3 | `sat-logs/P84_kissat.out` | 12-08 **15:23:44.94** | DERIVED | `15:32:23` + `85,881.94` |
| 4 | `sat-logs/P88_kissat.out` | 12-08 **15:23:50.18** | DERIVED | `15:32:23` + `85,887.18` |
| 5 | `sat-logs/P96_kissat.out` | 12-08 **15:23:57.42** | DERIVED | `15:32:23` + `85,894.42` |
| 6 | `sat-logs/P92_kissat.out` | 12-08 **15:23:59.77** | DERIVED | `15:32:23` + `85,896.77` |
| 7 | `sat-logs/p104_cpu_kissat.out` | 12-08 **15:24:37.21** | DERIVED | `15:28:47` + `86,150.21` |
| 8 | `sat-logs/P80_kissat.out` | 12-08 12:05:05 | EXACT | `sat_results.log:22` |
| 9 | `sat-logs/P80_cadical.out` | 12-08 12:05:05 | EXACT | same (content: `c UNKNOWN`) |
| 10 | `sat-logs/gen_50.log` | 12-08 12:05:14 | DERIVED | `[SCHED] Generating sweepL_50.cnf` (`:23`) |
| 11 | `sat-logs/P50_kissat.out` | 12-08 12:09:56 | EXACT | `:26` |
| 12 | `sat-logs/P50_cadical.out` | 12-08 12:09:56 | EXACT | same |
| 13 | `sat-logs/gen_62.log` | 12-08 12:10:04 | DERIVED | `:27` |
| 14 | `sat-logs/P62_kissat.out` | 12-08 12:25:35 | EXACT | `:30` |
| 15 | `sat-logs/P62_cadical.out` | 12-08 12:25:35 | EXACT | same |
| 16 | `sat-logs/gen_64.log` | 12-08 12:25:42 | DERIVED | `:31` |
| 17 | `sat-logs/P64_cadical.out` | 12-08 13:56:00 | EXACT | `:34` |
| 18 | `sat-logs/P64_kissat.out` | 12-08 13:56:00 | EXACT | `:34` **plus** in-log `c raising signal 15 (SIGTERM)` at `5,414.51 s` → `13:55:59.51` |
| 19 | `sat-logs/gen_70.log` | 12-08 13:56:01 | DERIVED | `:35` |
| 20 | `sat-logs/P70_kissat.out` | 12-08 14:25:29 | EXACT | `:38` |
| 21 | `sat-logs/P70_cadical.out` | 12-08 14:25:29 | EXACT | same |
| 22 | `sat-logs/gen_74.log` | 12-08 14:25:44 | DERIVED | `:39` |
| 23 | `sat-logs/p104_parafrost.out` | 12-08 **15:18:35** | EXACT | `DONE p104_parafrost_gpu rc=0 elapsed=85619s result=s UNKNOWN` (`:42`) |
| 24 | `sweep_results.log` | 12-08 15:20:09 → **15:43:11** | EXACT | `CAMPAIGN START` `:1`, `CAMPAIGN ALL DONE` `:417` |
| 25 | `sat-logs/P74_cadical.out` | 12-08 15:23:34 | EXACT | `:47` |
| 26 | `sat-logs/P74_kissat.out` | 12-08 15:23:34 | EXACT | `:47` **plus** in-log `SIGTERM` at `3,466.92 s` → `15:23:33.92` |
| 27 | `sat_results.log` | 12-08 15:23:34 | EXACT | own last line (`:47`) |
| 28 | `sat-logs/P100_kissat.out` | 12-08 **15:44:42.04** | DERIVED | `15:32:23` + `87,139.04` |
| 29 | `last_sync_attempt.txt` | 12-08 15:44:43.11 | EXACT | file content `2026-12-08T15:44:43Z` |
| 30 | `DAYTONA_SHUTDOWN_DONE.txt` | 12-08 15:45:46.59 | EXACT | file content `2026-12-08T15:45:46Z`; mtime identical to the millisecond |

Stage markers (from `sweep_results.log`, for the ordering check, not separate files): `R=32` `15:20:19` (`:84`), `R=50` `15:21:11` (`:167`), `R=64` `15:23:22` (`:250`), `R=80` `15:29:15` (`:333`), `R=100` `15:43:11` (`:416`).

### 3.2 The 12 files that cannot be placed (UNREPRODUCIBLE)

| # | file | bytes | why it cannot be placed |
| -: | :--- | ---: | :--- |
| 1–6 | `P84_cadical.out`, `P88_cadical.out`, `P92_cadical.out`, `P96_cadical.out`, `P100_cadical.out`, `p104_cpu_cadical.out` | **0** | empty. The four CaDiCaL losers that *did* write anything produced exactly **10 bytes** (`c UNKNOWN`), i.e. a final status line and no banner/progress at all — consistent with a quiet (`-q`) invocation, which is not itself archived. So for these six there is no timestamp, and 0 B also means the process was killed before flushing. |
| 7 | `P96_parafrost.out` | 51 | one line, `WARNING - cannot map to cores/SM due to unknown SM`; no banner, no clock. |
| 8 | `P100_parafrost.out` | 4,147 | a full banner and 11 search rows, but **the ParaFROST search table has no time column at all**, and the run never reached its statistics block. So the *only* time facts are "started 15:18:48" and "was mid-search when the host went down"; the end is unknown to ±minutes and the elapsed is unrecoverable. **This is the file `SUMMARY.md` calls "the newest artifact … written 5 s before the shutdown stamp"** — it has no in-log timestamp whatsoever. |
| 9–12 | `gen_88.log`, `gen_92.log`, `gen_96.log`, `gen_100.log` | 49/49/49/50 | no internal stamp, and — unlike `gen_50/62/64/70/74` — **no `[SCHED] Generating …` line**: the scheduler's log has generation events only for P = 50, 62, 64, 70, 74. Content proves only "generated before 12-07 15:32:23" (the START of those six jobs). |

So: **30/42 placeable** (19 EXACT + 11 DERIVED), **12/42 UNREPRODUCIBLE** from in-log data.

### 3.3 Why mtimes may not be substituted (measured, not asserted)

Every one of the 13 `DONE`-stamped jobs has a mtime far *after* its own `DONE`:

| file | in-log end | mtime (UTC, sub-second) | gap |
| :--- | :--- | :--- | ---: |
| `P_cadical.out` | 12-07 15:28:49 | 12-08 15:24:19.552 | **23.925 h** |
| `P_kissat.out` | 12-07 15:28:49 | 12-08 15:24:21.705 | **23.926 h** |
| `p104_parafrost.out` | 12-08 15:18:35 | 12-08 15:24:51.199 | 0.104 h |
| `P80_cadical.out` | 12-08 12:05:05 | 12-08 15:23:44.122 | 3.311 h |
| `P80_kissat.out` | 12-08 12:05:05 | 12-08 15:23:48.769 | **3.312 h** |
| `P50_cadical.out` | 12-08 12:09:56 | 12-08 15:45:14.969 | 3.589 h |
| `P50_kissat.out` | 12-08 12:09:56 | 12-08 15:45:17.800 | 3.589 h |
| `P62_cadical.out` | 12-08 12:25:35 | 12-08 15:45:19.902 | 3.329 h |
| `P62_kissat.out` | 12-08 12:25:35 | 12-08 15:45:23.515 | 3.330 h |
| `P64_cadical.out` | 12-08 13:56:00 | 12-08 15:45:25.626 | 1.824 h |
| `P64_kissat.out` | 12-08 13:56:00 | 12-08 15:45:29.991 | 1.825 h |
| `P70_cadical.out` | 12-08 14:25:29 | 12-08 15:45:32.091 | 1.334 h |
| `P70_kissat.out` | 12-08 14:25:29 | 12-08 15:45:35.951 | 1.335 h |
| `P74_cadical.out` | 12-08 15:23:34 | 12-08 15:45:38.053 | 0.368 h |
| `P74_kissat.out` | 12-08 15:23:34 | 12-08 15:45:41.895 | 0.369 h |

The gaps span **0.104 h to 23.926 h** and are *not* a constant offset, so no "copy lag" can be subtracted. `SUMMARY.md` D-4's conclusion (all 42 mtimes are copy times) is **AGREE**; its "to the second" corroboration is not (§4).

### 3.4 Ordering consistency — four findings

**(a) GPU stages — consistent.** `15:20:09 → 15:20:19 → 15:21:11 → 15:23:22 → 15:29:15 → 15:43:11` with radius increasing `32 < 50 < 64 < 80 < 100`. Each stage's `start=` is byte-identical to the previous stage's `end=` (zero gap, to the second), and the board changes exactly once (`512 → 1024`) between `R=64` and `R=80`. **The claimed stage ordering is exactly what the stamps say. AGREE.**

**(b) Second-generation SAT chain — consistent, with measured gaps.** `P80 DONE 12:05:05 → P50 START (+10 s) → P50 DONE → P62 START (+10 s) → P62 DONE → P64 START (+10 s) → P64 DONE → P70 START (+4 s) → P70 DONE → P74 START (+18 s)`. Strictly serial, single slot, each START after the previous DONE. **NEW (gaps never printed before).**

**(c) First-generation cohort — two anomalies, one material.**

* Six races were launched in the *first* generation, before that chain: `p104_cpu` at `12-07 15:28:47` and `P80/P84/P88/P92/P96/P100` at `12-07 15:32:23`. Their derived ends are `P84 15:23:44.94`, `P88 15:23:50.18`, **`P96 15:23:57.42`**, **`P92 15:23:59.77`**, `p104_cpu 15:24:37.21`, `P100 15:44:42.04`. The `P96 < P92` inversion is **2.35 s inside a 19.1 s median progress cadence**, so it is *not* evidence of a real ordering — the five `≈15:24` deaths span 52.3 s and all five uncertainties (`15.6, 17.9, 19.1, 17.2, 20.6 s` median; max `123, 121, 172, 119, 120 s`) admit **one simultaneous kill at ≈15:24:0x**. Consistent with the single cleanup event `SUMMARY.md` D3 hypothesises.
* **Material anomaly:** `P100` (CPU) has the *same* START second (`12-07 15:32:23`) as `P84/88/92/96` yet outlives them by **20.1 min** (derived end `15:44:42.04` vs `15:23:44.94…15:23:59.77`). No line in the archive explains the split. `SUMMARY.md` does report this correctly ("P = 100 (CPU) plus P = 100 (GPU) were still running when the sandbox went down", line 199), so this is **AGREE**, but the *cause* is **UNREPRODUCIBLE**: candidates (kill-list asymmetry in a launcher that is not archived; `SIGSTOP`-then-resume, which would preserve a process-time clock; OOM victim selection) are indistinguishable from these logs. Settling it needs the launcher script and `dmesg`/`journalctl` from the sandbox.

**(d) Concurrent load during the `ant_gpu` campaign — a new contamination number.** Between `15:20:09` and `15:23:34` the stamps place **7 live Kissat processes** on the box (`P74`, `P84`, `P88`, `P92`, `P96`, `P100`, `p104_cpu`), plus `P74`'s CaDiCaL for certain and up to six more unflushed CaDiCaL partners — i.e. **8 to 14 CPU-bound solver processes against `target_cpu=14`** — *while* the 5090 was enumerating. And `P100_parafrost_gpu` started at `15:18:48`, **81 s before** `CAMPAIGN START 15:20:09`, and never terminated, so a ParaFROST search was resident for the **entire 1,382 s** of the campaign. `SUMMARY.md` D11 quantifies the CPU side only and mis-states the lead time as 85 s (§4).

---

## 4. Verification ledger — 80 checks

### A. GPU stages (24 rows)

| # | Check | Verdict |
| -: | :--- | :-: |
| A1 | 5 stages, radii 32/50/64/80/100 | AGREE |
| A2 | `cells = (2r+1)²`, 5/5 | AGREE |
| A3 | `states` = SUMMARY values, 5/5 (10/10 occurrences) | AGREE |
| A4 | `states = C(cells,2)`, 5/5 | AGREE |
| A5 | Σ drift counts = `states`, 5/5 | AGREE |
| A6 | Σ histogram buckets = `states`, 5/5 | AGREE |
| A7 | 4 zero counters = 0, 20/20 | AGREE |
| A8 | `standard 104-highway` = `states`, 5/5 | AGREE |
| A9 | `wall time`, 5/5 | AGREE |
| A10 | throughput = steps/wall, 5/5 (Δ ≤ 8 ppm) | AGREE |
| A11 | Σ pairs = 1,351,437,780 | AGREE |
| A12 | top-stage steps 8,719,929,573,884 | AGREE |
| A13 | cumulative steps 14,486,870,880,757 | AGREE |
| A14 | drift shares table, 20/20 | AGREE |
| A15 | `>= 200000` bucket = 4/9/18/20/20 | AGREE |
| A16 | `T_entry` min 162 / max 207,883–248,607, 10/10 | AGREE |
| A17 | `T_entry` mean inside histogram bounds, 5/5 | AGREE |
| A18 | `T_entry` median = 9977, 5/5 | **UNREPRODUCIBLE** (pinned only to `[5000,10000)`) |
| A19 | top-50 sorted desc and rank-1 = printed max, 5/5 | AGREE |
| A20 | `R=80` and `R=100` top-50 blocks identical | AGREE |
| A21 | `R=64 → R=80` adds exactly 2 to `>=200000` (18→20) | AGREE |
| A22 | canonical 104-word identical in all 5 blocks, len 104 | AGREE |
| A23 | per-stage ant steps R=32/50/64/80 | **NEW** (never printed by SUMMARY) |
| A24 | D7 "every one of the 50 rows has `abs(coord) ≤ 62`" | **DIFFER** → max is **70** |

### B. SAT ledger and CNF sizes (33 rows)

| # | Check | Verdict |
| -: | :--- | :-: |
| B1 | 21 `START` lines | AGREE |
| B2 | 13 `DONE` lines (12 with `winner=`, 1 with `rc=0`) | AGREE |
| B3 | 6 junk starts, each `ERROR` after 2 s | AGREE |
| B4 | 15 genuine attempts = 12 CPU races + 3 ParaFROST | AGREE |
| B5 | 12 distinct CNFs (11 `sweepL_*` + `p104_block_plain`) | AGREE |
| B6 | 6 × `s UNSATISFIABLE` | AGREE |
| B7 | 0 × `s SATISFIABLE` | AGREE |
| B8 | 1 × `s UNKNOWN` | AGREE |
| B9 | 7 `^s ` lines total across 29 `.out` files | AGREE |
| B10 | all 13 `DONE elapsed` recompute from stamps | AGREE (13/13) |
| B11 | Σ 6 UNSAT elapsed = 85,819 s | AGREE |
| B12 | Σ 6 undecided clocks = 516,849 s | AGREE |
| B13 | the 6 exact last clocks (85,881.94 / 85,887.18 / 85,896.77 / 85,894.42 / 87,139.04 / 86,150.21) | AGREE (6/6) |
| B14 | mtimes are copy times, not write times | AGREE (gaps 0.10–23.93 h) |
| B15 | winner tally Kissat 4 / CaDiCaL 2 | AGREE |
| B16 | same tally re-derived from `.out` markers alone | **NEW** (`exit 20` ×4 / `raising signal 15` ×2 / CaDiCaL 16 B ×2, 10 B ×4) |
| B17 | `DONE elapsed` ≥ winning solver's process time, 6/6 (+0.08…+3.52 s) | **NEW** |
| B18 | `p104_parafrost` 85,619 s, `s UNKNOWN` at line 1213 | AGREE |
| B19 | `p104_parafrost` Solver time 85,591.180 s (Δ 27.82 s) | **NEW** |
| B20 | `P100_parafrost` 3,655 conflicts at the cut | AGREE |
| B21 | `P96_parafrost` = 51 B SM warning only | AGREE |
| B22 | `P100_parafrost` = 4,147 B, 0 `s` lines | AGREE (but see §5 E-1: **42** lines, not 1311) |
| B23 | `p104_cpu_kissat` 730,123 B / `p104_cpu_cadical` 0 B | AGREE |
| B24 | gen-log CNF sizes, 9/9 vs solver headers | AGREE |
| B25 | D5: `P=80` vars/clauses | **DIFFER** (recoverable: 960,578 / 3,873,279) |
| B26 | D5: `P=84` vars/clauses | **DIFFER** (recoverable: 1,059,424 / 4,268,673) |
| B27 | D5: "The `P = 84` CNF … ran 85,887 s" | **DIFFER** → 85,881.94 s (85,887.18 is P88) |
| B28 | D12: `P=104` size, "never as a Daytona number" | **DIFFER** (1,626,254 / 6,533,981 printed twice *inside* Daytona) |
| B29 | D6: P=100 header − parser = 998 | AGREE |
| B30 | same gap on P=104 = 4,032, breakdown sums to the read count | **NEW** |
| B31 | undecided conflict total 733,064,149 = 80.52 % of 910,435,210 | **NEW** |
| B32 | LaTeX-free unit check: 120.187 MB ≡ 126,025,077 B; 110 MB ≡ 115,982,952 B | **NEW** (AGREE) |
| B33 | CaDiCaL version/build recorded anywhere | **UNREPRODUCIBLE** (only 16 B / 10 B files exist) |

### C. Stamps, timeline, prose figures (23 rows)

| # | Check | Verdict |
| -: | :--- | :-: |
| C1 | shutdown stamp content = mtime instant | AGREE |
| C2 | `last_sync_attempt` 63 s before the stamp | AGREE (63.48 s) |
| C3 | `CAMPAIGN ALL DONE` 155 s before the stamp | AGREE (155.59 s) |
| C4 | campaign window `12-07T15:28:47Z → 12-08T15:45:46Z` | AGREE |
| C5 | §1 "every archived file carries a local mtime of `23:44:36 … 23:45:46`" | **DIFFER** → `23:23:44.122 … 23:45:46.591`; **25 of 42** files outside |
| C6 | §1 "the newest artifact (`P100_parafrost.out`) was written 5 s before the stamp" | **DIFFER** → newest is `P74_kissat.out`, **4.695 s**; `P100_parafrost.out` is **33.721 s** and has *no in-log timestamp* |
| C7 | §3B "all four agree to the second" | **DIFFER** → 6 jobs, **+8.878 … +28.728 s**, and structurally impossible (§4 note) |
| C8 | 5-stage ordering monotone, gapless, radii increasing | AGREE |
| C9 | `P80→P50→P62→P64→P70→P74` chain gaps 10/10/10/4/18 s | **NEW** |
| C10 | 5 same-cohort races killed ≈15:24Z, `P100` CPU still live at shutdown | AGREE |
| C11 | §7 "totalling 15 min of GPU time" | **DIFFER** → **22.271 min** (Σ wall) / **23.033 min** (stamps) |
| C12 | §1 gen logs "48–51 each" | **DIFFER** → **48–50** |
| C13 | D8 "< 1.3 % below 5,000 and 96.7 %–99.7 % below 20,000" | **DIFFER** → 11.24/4.88/3.03/1.96/**1.26** % and 94.22/97.32/98.32/98.91/**99.29** % |
| C14 | D7 quoted `sha1`s `c5e06dd647ba …` | **DIFFER** → reproducible digests are `d797f401c38d / e7f7238f49ae / f5630ee83f47 / 4a1c3ac0bab5 / 4a1c3ac0bab5` (header+rows+trailing NL) |
| C15 | §3B "`P100` CPU … killed at shutdown, 3 s before the stamp" | **DIFFER** → **64.551 s** (in-log) / **35.822 s** (mtime) |
| C16 | D11 "the two ParaFROST jobs launched … 85 s and 21 s before" | **DIFFER** → **81 s** and 21 s |
| C17 | D2 "`seq 36 2 102` (the sweep range in `scratch-codex/sat_sweep.sh`)" | **DIFFER** → that file cannot have produced this log (§6 N-7) |
| C18 | D10 "`research/CAMPAIGN_STATE.md` line 188" | **DIFFER** → **line 278** |
| C19 | D9/D10 host CPU & RAM counts | **UNREPRODUCIBLE** (see §1) |
| C20 | 42 files = 38 in `sat-logs/` + 4 top-level | AGREE |
| C21 | the 6 missing-`DONE` jobs died from an uncatchable signal | **NEW** (no `exit`, no `raising signal`, vs both present on the race losers) |
| C22 | 7 live Kissat + 1…7 CaDiCaL vs `target_cpu=14`, `15:20:09–15:23:34` | **NEW** |
| C23 | the same 5 stages' `wall time` ≠ their stamp spans (excess 0.240 / 2.219 / 4.538 / 11.670 / 27.074 s = 45.741 s) | **NEW** |

**Totals: 50 AGREE · 16 DIFFER · 3 UNREPRODUCIBLE · 11 NEW** (80 rows: 24 + 33 + 23).

Note on C7 being "structurally impossible", not merely off: Kissat writes its progress line only every **14–21 s** (median, per file; max gaps 88–172 s). A termination time inferred from "START + last line" therefore has a lower-bound error of up to one cadence. The six measured offsets (`+8.878 … +28.728 s`) all fall inside that band, so they are **neither corroboration nor refutation** of anything — which is the real defect in §3B, independent of the copy-time point.

---

## 5. Errata in the previous cross-check (2026-12-09)

Recorded so this file is not read as endorsing them.

| # | Previous statement | Recomputed |
| -: | :--- | :--- |
| E-1 | "`P100_parafrost.out` = 4,147 B, **1311 lines**, 0 `s` lines" | 4,147 B is right; the file has **42 lines**. `1311` lines is `p104_parafrost.out`. |
| E-2 | "All 42 mtimes form an **alphabetical**, 2–4 s-spaced copy sequence" | alphabetical only *within* `sat-logs/`. The top-level sequence is `sweep_results.log` (23:44:36) → `sat_results.log` (:42) → `last_sync_attempt.txt` (:43) → then the `P*` files → `DAYTONA_SHUTDOWN_DONE.txt` last (:45:46). Gaps: **40 of the 41 intervals are 0.86–7.00 s** (median **2.123 s**), plus one 22.59 s (`last_sync_attempt` → `P100_cadical`) and the 1,185 s batch boundary (`p104_parafrost` → `sweep_results.log`). So "2–4 s" is the median, not the range. |
| E-3 | "`P74_kissat.out` … **4.11 s**"; "`P100_parafrost.out` … **33.13 s**"; "`P100_kissat` … **35.2 s**" | those use integer truncation of the epoch. Sub-second-correct: **4.695 s / 33.721 s / 35.822 s**. |
| E-4 | D-9 "no numeric disagreement found in the archive itself … the only conflict is with `CAMPAIGN_STATE.md:188`" | the line number is **278**; the cross-check propagated `SUMMARY.md`'s wrong citation without opening the file. |

The previous cross-check's four material findings (D-1 22.27 min, D-2 mtime range, D-3 newest artifact, D-4 mtime copy-times) are all **independently confirmed here** (C5, C6, C7, C11, B14).

---

## 6. CORRECTIONS THE SUMMARY PROSE STILL NEEDS

Only items re-verified this round. "New" = not previously reported in `SUMMARY.md` or the 2026-12-09 cross-check; "carried" = already in that cross-check but **still uncorrected in the prose bodies** of `SUMMARY.md` (its audit banner mentions some of them, its text does not).

### Material — new

**N-1. §2A + §6 D5: the `P = 80` and `P = 84` CNF sizes are recoverable, and D5's central sentence is false.**
D5 says the `(variables, clauses)` of `P = 80` is "**not recoverable from this archive**" and that the `P = 84` CNF "is likewise unsized". Both are printed by the Kissat transcripts:
`P80_kissat.out:18` → `c parsed 'p cnf 960578 3873279' header` (72,029,751 bytes read);
`P84_kissat.out:18` → `c parsed 'p cnf 1059424 4268673' header` (79,883,076 bytes read).
Fill the two `unverified` rows of the §2A table. D5 should be re-scoped to "the two *gen logs* are missing; the instance sizes are recoverable from the solver headers". **Also** D5's "The `P = 84` CNF, which was launched and ran **85,887 s**" is the wrong job: P84 ran **85,881.94 s**; 85,887.18 s is P88's clock (B27).

**N-2. §2A + §6 D12: the `P = 104` CNF size is a Daytona number, printed twice inside this archive.**
`p104_cpu_kissat.out:18` → `c parsed 'p cnf 1626254 6533981' header`;
`p104_parafrost.out:23` → `c  Found header 1626254 6533981` (+ `:24` `Read 1626254 Variables, 6529949 Clauses`, 126,025,077 bytes).
D12's parenthetical — "quote that only with the host caveat, **never as a Daytona number**" — must be deleted or inverted: 1,626,254 / 6,533,981 **is** what the Daytona run parsed. What remains true is that no `gen_104` log exists and that the identical header appears in the `192.168.1.14` archive, so the Daytona CNF is at best *header-identical* to the 2026-11-28 `.14` instance — an inference, not a measurement.

**N-3. §2B + §7: the 5090 was not exclusive, for the whole campaign.**
`sat_results.log:44` `START P100_parafrost_gpu` at `15:18:48` — **81 s before** `=== CAMPAIGN START 15:20:09 ===` — and there is **no `DONE`** for it; `P100_parafrost.out` ends mid search-table. So a ParaFROST GPU search was resident on the same RTX 5090 for all **1,382 s** of the `ant_gpu` campaign. In addition, 7 Kissat processes (possibly +7 CaDiCaL) were live against `target_cpu=14` between `15:20:09` and `15:23:34`. Consequence: the per-stage `Mstep/s` values (10,233–11,821) and the "GPU time" figure are **contended** measurements. `SUMMARY.md` D11 makes the CPU point but not the GPU-sharing point, and never connects either to the throughput column. One extra sentence in §2B fixes it.

**N-4. §6 D7: two supporting figures are wrong, and one conclusion is too strong.**
(i) "every one of the 50 rows has `|coord| ≤ 62`" → the real bound is **70**: rank 50 is `(16,8)–(-28,70)` and rank 49 is `(16,8)–(-29,69)`; `R=80` and `R=100` each contain **7** top-50 rows with a coordinate outside `r ≤ 64`. (ii) "All extremal `T_entry` values in this archive are already present at `R = 64`" is true **only for the single maximum** `248,607`. The `R=64 → R=80` step replaces **7 of 50** rows (new: `213,950 / 210,664 / 196,502 / 187,945 / 176,967 / 175,678 / 174,631`, live at ranks 8, 9, 25, 33, 47, 49, 50). What *is* exactly right — and worth keeping — is that `R=80 ≡ R=100` (0 of 50 rows change) and that the `>= 200000` bucket goes 18 → 20 at `R=80`, not at `R=100`.

**N-5. §6 D10: the `CAMPAIGN_STATE.md` citation is off by 90 lines.**
The Daytona sentence is `research/CAMPAIGN_STATE.md:278`, not `:188` (`:188` is a `Round76Rank3Excursion.lean` entry). Also worth rewording §7's "a single RTX 5090 + **14 EPYC vCPUs** ran …": 14 is the scheduler's configured `target_cpu`, not a measured CPU count (§1).

**N-6. §6 D11: "85 s" → 81 s.**
`15:20:09 − 15:18:48 = 81 s`; the second job is `15:20:09 − 15:19:48 = 21 s` (this one is right).

**N-7. §6 D2: the `seq 36 2 102` comparison is against the wrong script.**
The only `sat_sweep.sh` in the repo (`scratch-codex/sat_sweep.sh`, 14 lines) drives **`cryptominisat5` with `timeout 7200`** on files named `sweep_$P.cnf`, and never writes `[SCHED]`/`START`/`DONE` lines. It cannot have produced `sweepL_<P>.cnf` names or `sat_results.log`. So "`queued_P=29` + 6 = 35 vs 34 values of `seq 36 2 102`" measures nothing. D2's real content — the `[SCHED] Scheduler started` line at `16:09:34` post-dates the `15:32:23` STARTs by **37 min 11 s** — stands on its own; drop the `seq` argument, and state that `queued_P=29` cannot be adjudicated because the actual launcher is not archived.

**N-8. §3A: the winner column now has an independent source — use it.**
The `.out` files alone reproduce `winner=` exactly: winning Kissat ends `c exit 20` (P50, P62, P70, P80); losing Kissat ends `c raising signal 15 (SIGTERM)` (P64, P74); losing CaDiCaL is exactly **10 bytes** `c UNKNOWN` (P50, P62, P70, P80); winning CaDiCaL is exactly **16 bytes** `s UNSATISFIABLE` (P64, P74). Tally **Kissat 4 : CaDiCaL 2**. This is stronger evidence than the scheduler's own `winner=` field, and it is free.

**N-9. §6 D3: the missing `DONE` records have *positive* in-log evidence, and it also names the signal.**
The six undecided Kissat runs (`P84/88/92/96/100`, `p104_cpu`) end with a bare progress line — **no `c exit`, no `c raising signal`**. Since Kissat demonstrably catches `SIGTERM` and prints `c raising signal 15 (SIGTERM)` within half a second (proven twice in this very archive, on `P64`/`P74`), the absence of that line means the six were **SIGKILLed (or lost with the host), not SIGTERMed**. All six also have a **0-byte** `_cadical.out`, a 1-to-1 match with the six missing `DONE`s. Upgrade D3 from inference to evidence.

**N-10. §3A: add an effort column; 80.52 % of all Kissat conflicts produced nothing.**
Per-job conflicts from the `.out` transcripts (§2.4): the 12 Kissat processes that ran burned **910,435,210** conflicts; the six without a verdict burned **733,064,149** (80.52 %). Also worth one line: `DONE elapsed` is stamp-wall and exceeds the winner's own process time by only **0.08–3.52 s** (6/6), which is a cheap sanity check that the `elapsed` column is wall, not CPU.

**N-11. §6 D6: the 998-clause header/parser gap is not a `P=100` peculiarity.**
`P=104` shows **4,032** (6,533,981 → 6,529,949) and, exactly as at `P=100`, ParaFROST's breakdown (`1,038 + 4,832,149 + 1,611,271 + 85,491`) sums to the read count. Two independent instances with the same signature make "in-parser clause elimination" the natural reading, and make "possibly a transcription error" less likely. Keep the caveat that the solver never states the cause.

**N-12. §1/§4: record that the CaDiCaL version is unrecoverable.**
Two of the six UNSAT verdicts (P64, P74) rest on a solver whose version, build date and commit appear **nowhere** in the archive — only a 16-byte `s UNSATISFIABLE`. Kissat (4.0.4, `8af8e56f…`, built `Mon Dec 7 15:26:59 UTC 2026`) and ParaFROST (v4.1.1, built `Mon Dec 7 15:28:12 UTC 2026`) are both fully identified. Since `SUMMARY.md` §4.3 is careful about the trust base, this asymmetry belongs there.

### Carried over — already reported on 2026-12-09, still uncorrected in the prose

| # | Location | Says | Recomputed |
| -: | :--- | :--- | :--- |
| C-1 | §7 (`:451`) | "totalling **15 min** of GPU time" | **22.271 min** (Σ logged wall = 1,336.259 s) / **23.033 min** (stamp span = 1,382 s) |
| C-2 | §1 (`:24`) | mtimes "`23:44:36 … 23:45:46`" | `23:23:44.122 … 23:45:46.591`; **25 of 42** files outside the quoted window |
| C-3 | §1 (`:26`) | "newest artifact (`P100_parafrost.out`) … 5 s before the shutdown stamp" | newest by mtime is `P74_kissat.out`, **4.695 s**; `P100_parafrost.out` is **33.721 s** older *and has no in-log timestamp at all* |
| C-4 | §3B (`:188`) | "all four agree **to the second**" | 6 jobs, **+8.878 … +28.728 s**; and a Kissat-last-line end time cannot be better than its 14–21 s progress cadence |
| C-5 | §1 (`:54`) | `gen_<P>.log` sizes "**48–51** each" | **48–50** (`48,48,48,48,48,48,49,49,50`) |
| C-6 | §6 D8 (`:395`) | "< 1.3 % below 5,000 … 96.7 %–99.7 % below 20,000" | `11.24 / 4.88 / 3.03 / 1.96 / 1.26` % and `94.22 / 97.32 / 98.32 / 98.91 / 99.29` % |
| C-7 | §6 D7 (`:382`) | `sha1`s `c5e06dd647ba / 5b617c70c44e / f73956fbc45d / b88f81b4a4db / b88f81b4a4db` | not reproducible under any of three natural byte ranges. Reproducible set (50 data rows **plus the `rank T_entry …` header line**, trailing newline included): `d797f401c38d / e7f7238f49ae / f5630ee83f47 / 4a1c3ac0bab5 / 4a1c3ac0bab5`. The `R=80 ≡ R=100` equality **is** confirmed. |
| C-8 | §3B (`:196`) | "`P100` CPU … (killed at shutdown, **3 s before** the stamp)" | **64.551 s** (in-log: `15:44:42.040`) or **35.822 s** (mtime `15:45:10.769`). No reading gives 3 s. |

### What remains genuinely open after this round

1. **Host CPU/RAM (D-9).** Not adjudicable — needs `nproc` / `cpu.max` / `memory.max` / the Daytona spec record (§1.3).
2. **The `15:24` cluster and why `P100` survived it.** Needs the launcher script and `dmesg`/`journalctl`.
3. **`median = 9977`, `mean = 10xxx`.** Bucket-level only; needs the per-pair `T_entry` dump.
4. **CaDiCaL version.** Needs a CaDiCaL banner; the archived outputs contain only a final status line (10 B or 16 B), so no banner was ever written.
5. **`queued_P=29`.** Needs the real launcher; the cited `sat_sweep.sh` is unrelated (N-7).

None of the above touches any mathematical conclusion: the exhaustive-enumeration claim (100.000000 % of `816,100,200` pairs lock into the standard 104-highway) and the six box-relative UNSAT verdicts are **arithmetic inside the archive**, not independently re-derived here, exactly as `SUMMARY.md` §4.1 says. No Lean claim is touched by anything in this file.
