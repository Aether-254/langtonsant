# Daytona RTX 5090 archive — cross-check ROUND 20 (prose-patch audit + job ledger)

**Auditor**: research sub-agent, 2026-12-09. **Target**: `research/daytona-2026-12-08/SUMMARY.md`
(462 lines, 31,727 B, mtime `2026-12-09 17:01:16.916 +0800` = `09:01:16.916Z`).
**Predecessor**: `DAYTONA_CROSSCHECK_ROUND19.md` (467 lines, 80 checks: 50 AGREE / 16 DIFFER / 3 UNREPRODUCIBLE / 11 NEW).
**Owned file**: this one only; `SUMMARY.md`, `sat_results.log`, `CAMPAIGN_STATE.md`, `sweep_results.log` and all of
`sat-logs/` were read-only. No `.lean`, no `lake`, no git write.

**Method.** Every number was recomputed from raw bytes with `python3`/`grep`/`stat`/`xxd`. Round 19's claims are treated
as *hypotheses to be re-tested*, never as premises. Where the archive says nothing, the entry reads `NOT IN ARCHIVE`.
In-log stamps are UTC; all `mtime`s here are printed in UTC, from `st_mtime` floats. `SUMMARY.md`'s mtime predates round
19's own report, so it has not been touched since that audit — but every "STILL-WRONG" below was still verified
independently.

**This round's verdict: 58 checks — 22 AGREE, 21 DIFFER, 3 UNREPRODUCIBLE, 12 NEW.** Of the 21 DIFFER, **8 are the
carried-over prose items** (`PR-1…PR-8`, all still unfixed); the other 13 are new or newly-sharpened, and 4 of the 13
are *errors in round 19 itself* (§5).

---

## 1. The 8 carried-over prose items — verified one by one

Round 19 (`DAYTONA_CROSSCHECK_ROUND19.md` §6, "Carried over") listed exactly eight items, `C-1 … C-8`, all re-checked
here. **Result: 0 of 8 fixed.** Each gives the quoted current line, the verdict and patch-ready replacement text.
**I did not edit `SUMMARY.md`.**

### PR-1 — §7 `:451`: "15 min of GPU time"

> `451: `816,100,200` unordered pairs of black cells of radius ≤ 100, in five nested stages totalling 15 min of GPU`

**STILL-WRONG.** Σ of the five logged `wall time` fields = `9.760 + 49.781 + 126.462 + 341.330 + 808.926 = 1,336.259 s
= 22.271 min` (`sweep_results.log:27,110,193,276,359`); stamp span `15:20:09 → 15:43:11` = `1,382 s = 23.033 min`
(`sweep_results.log:1,417`). Neither reading gives 15 min: the error is **−48.5 %** (or −53.5 % against the stamp span).
The audit banner at `:11` already carries the correct figure, so banner and body of the same document disagree.
**Required text** (replace `totalling 15 min of GPU time`):
`totalling 22.27 min of logged GPU wall time (1,336.259 s; 23.03 min measured stamp-to-stamp, 15:20:09→15:43:11)`

### PR-2 — §1 `:24` (audit-banner block): the mtime window

> `24: > file carries a local mtime of `2026-12-08 23:44:36 … 23:45:46 +0800` = `15:44:36 … 15:45:46Z`, so the archive`

**STILL-WRONG.** Measured over all 42 archived files, `mtime` spans `2026-12-08 23:23:44.122 … 23:45:46.591 +0800`
= `15:23:44.122 … 15:45:46.591Z` — **0.366 h**, not 70 s. The quoted window contains only **17 of 42** files; **25 of 42
lie outside it** (earliest `sat-logs/P80_cadical.out` `15:23:44.122`, then the whole copy batch ending
`sat-logs/p104_parafrost.out` `15:24:51.199`). The corpus is **two copy batches**, not one: `15:23:44–15:24:51`
(25 files) and `15:44:36–15:45:46` (17 files).

**Required text:** `file carries a local mtime between `2026-12-08 23:23:44.122` and `23:45:46.591 +0800` (= `15:23:44…15:45:46Z`), in two copy batches (25 files at `23:23:44–23:24:51`, 17 files at `23:44:36–23:45:46`), so the archive`

### PR-3 — §1 `:25–26`: "Nothing was left running" and the "5 s" artifact

> `25: > was pulled off the host during the shutdown window itself. Nothing was left running: the newest artifact in`
> `26: > the tree (`P100_parafrost.out`) was written 5 s before the shutdown stamp.`

**STILL-WRONG, on three counts.**
(i) The newest *log* file by `mtime` is `sat-logs/P74_kissat.out` at `15:45:41.895Z` — **4.104 s** before the stamp's
content second (`15:45:46Z`), **4.695 s** before its `mtime` (`15:45:46.591`). `P100_parafrost.out` is `15:45:12.870Z`,
**33.721 s / 33.129 s** earlier: not the newest artifact of anything.
(ii) `P100_parafrost.out` carries **no in-log timestamp at all** (all 43 lines scanned; its search table has no time
column, `sat-logs/P100_parafrost.out:28-43`), so "written N s before" can only come from its `mtime` — which the same
document's §6 D-4 correctly calls a *copy* time. The sentence refutes D-4.
(iii) "Nothing was left running" **contradicts `:199` of the same document** ("`P = 100` (CPU) plus `P = 100` (GPU) were
still running when the sandbox went down"). The archive supports `:199`: `P100` CPU's last in-log clock is
`15:44:42.040Z`, and `sat_results.log:44` has `START P100_parafrost_gpu` with **no matching `DONE` anywhere** (§2.3).

**Required text:** `was pulled off the host during the shutdown window itself. Two jobs were still live at the cut (`P100` CPU, last Kissat clock `15:44:42.040Z`; `P100_parafrost_gpu`, started `15:18:48Z`, never terminated). The newest logged artifact in the tree is `sat-logs/P74_kissat.out` (`mtime 15:45:41.895Z`, 4.1 s before the stamp); `P100_parafrost.out` is 33.7 s older and carries no in-log timestamp.`

### PR-4 — §3B `:187–188`: "The four jobs … all four agree to the second"

> `187: The four jobs that never wrote a `DONE` line can still be timed from **file mtime + Kissat's own clock**;`
> `188: all four agree to the second, which is why the missing `DONE` lines (**D3**) are an accounting loss, not a`

**STILL-WRONG — twice.** (a) There are **six** such jobs, not four: `P84`, `P88`, `P92`, `P96`, `P100` (CPU) and
`p104_cpu` — as the six bullets at `:191–196` themselves show, and as `sat_results.log` confirms (21 `START`, 13 `DONE`,
§3.1). (b) The six do **not** agree to the second; `mtime` is *always later* than the derived end, by
`+8.878 … +28.729 s`:

| job | derived end (`START +` last Kissat clock) | `mtime` (UTC) | offset |
| :--- | :--- | :--- | ---: |
| `P84` | 15:23:44.940 | 15:23:55.442 | **+10.502 s** |
| `P88` | 15:23:50.180 | 15:24:01.821 | +11.641 s |
| `P92` | 15:23:59.770 | 15:24:08.648 | **+8.878 s** |
| `P96` | 15:23:57.420 | 15:24:14.729 | +17.309 s |
| `p104_cpu` | 15:24:37.210 | 15:24:47.693 | +10.484 s |
| `P100` | 15:44:42.040 | 15:45:10.768 | **+28.729 s** |

Structurally, "to the second" is impossible: Kissat writes a progress line every 16–23 s (median) with gaps up to 172 s,
so a last-line end time carries up to one cadence of error; and `mtime` is a copy time (D-4), not a write time, so the
agreement claimed here is agreement between two quantities that measure different things.

**Required text:** `The six jobs that never wrote a `DONE` line can still be bracketed from Kissat's own clock (the last progress line) and cross-checked against file mtime, which is a copy time and runs 9–29 s later (P84 +10.5 s, P88 +11.6 s, P92 +8.9 s, P96 +17.3 s, p104_cpu +10.5 s, P100 +28.7 s); that bracket is what makes the missing `DONE` lines (**D3**) an accounting loss, not a`

### PR-5 — §1 `:54`: `gen_<P>.log` sizes "48–51 each"

> `54: | `sat-logs/gen_<P>.log` | 48–51 each | 9 files | CNF generation header (`vars / clauses / xors / W-vars`) |`

**STILL-WRONG.** Measured: `gen_100` = 50 B, `gen_{50,62,64,70,74}` = 48 B each, `gen_{88,92,96}` = 49 B each. Range
is **48–50**, and no file is 51 B. (The 51-byte file in the tree is `P96_parafrost.out`, not a `gen` log.)

**Required text:** `| `sat-logs/gen_<P>.log` | 48–50 each | 9 files | CNF generation header (`vars / clauses / xors / W-vars`) |`

### PR-6 — §6 D8 `:395–396`: the histogram percentages

> `395: 248607 → 248607`). This is *consistent* with the archived histograms — at every stage < 1.3 % of pairs are`
> `396: below 5,000 steps and 96.7 %–99.7 % are below 20,000, so the median genuinely sits inside the very dense`

**STILL-WRONG.** The histogram buckets are disjoint ranges labelled by upper bound (their sum equals `states` exactly,
5/5), so *cumulative* mass below a bound is the sum of that bucket and all smaller ones. Recomputed from
`sweep_results.log:25,108,191,274,357`:

| stage | below 5,000 | below 20,000 |
| :-: | ---: | ---: |
| R=32 | **11.24 %** | **94.22 %** |
| R=50 | **4.88 %** | **97.32 %** |
| R=64 | **3.03 %** | **98.32 %** |
| R=80 | **1.96 %** | **98.91 %** |
| R=100 | **1.26 %** | **99.29 %** |

So "< 1.3 % below 5,000" holds only at R=100 (R=32 is **11.24 %**, ~9× the quoted bound) and "96.7 %–99.7 % below
20,000" is actually **94.22 %–99.29 %**. Both endpoints of both quoted ranges are wrong. (D8's *other* number, the
`[5000,10000)` bucket masses 62.7 / 82.9 / 89.2 / 93.0 / 95.5 %, **is** correct — recomputed 62.74 / 82.88 / 89.23 /
92.98 / 95.46 %, check OT-7.)

**Required text:** `below 5,000 steps (1.26 %–11.24 % across the five stages) and 94.22 %–99.29 % are below 20,000, so the median genuinely sits inside the very dense`

### PR-7 — §6 D7 `:382–383`: the `sha1` digests

> `382: `sha1` of the 50-row top-`T_entry` block: `R=32 → c5e06dd647ba`, `R=50 → 5b617c70c44e`,`
> `383: `R=64 → f73956fbc45d`, `R=80 → b88f81b4a4db`, `R=100 → b88f81b4a4db`. `R = 100` enumerates`

**STILL-WRONG.** Three natural byte ranges were tried (50 data rows only; header+rows; header+rows without trailing
newline). **None** reproduces `c5e06dd647ba / 5b617c70c44e / f73956fbc45d / b88f81b4a4db`. One range *is* reproducible
and is therefore the one to publish — the `rank    T_entry    drift    cell1    cell2  class` header line **plus** the
50 data rows **plus** the trailing newline (`sweep_results.log:30–80, 113–163, 196–246, 279–329, 362–412`) — giving
`d797f401c38d / e7f7238f49ae / f5630ee83f47 / 4a1c3ac0bab5 / 4a1c3ac0bab5` for `R=32/50/64/80/100`. The *conclusion*
D7 draws, `R=80 ≡ R=100`, **is** confirmed (identical digest; 0 of 50 `T_entry` values differ positionally). Only the
digests are wrong.

**Required text:** ``sha1` of the 50-row top-`T_entry` block including its `rank … class` header line and trailing newline (`sweep_results.log:30-80, 113-163, 196-246, 279-329, 362-412`): `R=32 → d797f401c38d`, `R=50 → e7f7238f49ae`, `R=64 → f5630ee83f47`, `R=80 → 4a1c3ac0bab5`, `R=100 → 4a1c3ac0bab5`.`

### PR-8 — §3B `:196`: "`P100` CPU … 3 s before the stamp"

> `196: * `P100` CPU: 15:32:23 + 87,139.04 s = 15:44:42Z ≈ mtime 15:45Z (killed **at shutdown**, 3 s before the stamp).`

**STILL-WRONG.** `P100` CPU's last Kissat clock is `87,139.04 s` (`sat-logs/P100_kissat.out`, last line
`c i 87139.04 …`), so its derived end is `15:44:42.040Z`. Against the shutdown stamp that is **63.96 s**, or
**64.551 s** against the stamp file's `mtime` `15:45:46.591Z`. Neither reading gives 3 s; the true value is ~21× the
quoted one. (The "≈ mtime 15:45Z" half is right: `P100_kissat.out` mtime is `15:45:10.768Z`.)

**Required text:** `* `P100` CPU: 15:32:23 + 87,139.04 s = 15:44:42.04Z ≈ mtime 15:45:10.77Z (still running at shutdown, 64 s before the stamp).`

**Summary for §1: 8 quoted items, 8 STILL-WRONG, 0 FIXED.** Patch-ready replacements for all eight are in the final
table (§7). Three wrong *counts* ride along with the same sentences and are also patched there: "four jobs" (`:187`) →
six (PR-4), "Nothing was left running" (`:25`) → contradicted by `:199` (PR-3), and `D3`'s heading "Five `DONE` lines
are missing" (`:353`) → eight jobs, six of them Kissat (PR-9).

---

## 2. Independent re-verification of the five named round-19 findings

### 2.1 `P80_kissat.out` / `P84_kissat.out` CNF headers — **CONFIRMED**

| item | value | evidence |
| :--- | :--- | :--- |
| P=80 header / bytes read | `p cnf 960578 3873279` / 72,029,751 B | `sat-logs/P80_kissat.out:18`, `:19` (`closing input after reading 72029751 bytes (69 MB)`) |
| P=84 header / bytes read | `p cnf 1059424 4268673` / 79,883,076 B | `sat-logs/P84_kissat.out:18`, `:19` (`… 79883076 bytes (76 MB)`) |

Both are on **line 18**, as round 19 said, and its values are exact; `SUMMARY.md:98–99` ("`unverified`") is therefore
wrong. Cross-check: `vars/P²` = 150.090 (P=80) / 150.145 (P=84), monotone with the nine gen-logged instances
(149.403…150.356), so the two recovered rows are not transcription artefacts. Derived here from the two lines, not from
round 19.

### 2.2 `P100_parafrost.out` line count — **42 lines, CONFIRMED** (round 19 right; the 2026-12-09 cross-check wrong)

`stat` size **4,147 B**, `wc -l` = **42**. Not previously stated: the file does **not** end with a newline — byte 4,147
falls mid-row inside `sat-logs/P100_parafrost.out:43` (`c    1435002   5817408   15337910       3655      343`), i.e.
**42 complete lines plus one truncated 43rd**, itself kill evidence (the writer never flushed the row). The `1311`
figure is `sat-logs/p104_parafrost.out` (1311 lines, 119,375 B). `grep -c '^s '` on `P100_parafrost.out` = **0**.

### 2.3 `DONE P100_parafrost_gpu` in `sat_results.log` — **0 occurrences, CONFIRMED**

`grep -rn 'DONE P100_parafrost_gpu' .` over the whole archive returns **nothing** (exit 1); the only occurrence of the
string is `sat_results.log:44` `[2026-12-08 15:18:48] START P100_parafrost_gpu`. **The GPU job never completed and never
wrote a termination record.** Its liveness is provable only from `sat-logs/P100_parafrost.out`, whose `mtime`
`15:45:12.870Z` is 1,584.87 s after the start stamp.

### 2.4 The five stage sizes are perfect odd squares — **CONFIRMED, 5/5**

Recomputed from scratch, `cells = (2r+1)²`, `pairs = C(cells,2) = cells(cells−1)/2`:

| r | `2r+1` | cells = (2r+1)² | odd square? | `C(cells,2)` recomputed | `sweep_results.log` `states` | match |
| :-: | ---: | ---: | :-: | ---: | ---: | :-: |
| 32 | 65 | 4,225 | ✓ 65² | **8,923,200** | 8,923,200 (`:9,14`) | ✓ |
| 50 | 101 | 10,201 | ✓ 101² | **52,025,100** | 52,025,100 (`:92,97`) | ✓ |
| 64 | 129 | 16,641 | ✓ 129² | **138,453,120** | 138,453,120 (`:175,180`) | ✓ |
| 80 | 161 | 25,921 | ✓ 161² | **335,936,160** | 335,936,160 (`:258,263`) | ✓ |
| 100 | 201 | 40,401 | ✓ 201² | **816,100,200** | 816,100,200 (`:341,346`) | ✓ |
| Σ | — | — | — | **1,351,437,780** | (not printed) | ✓ |

All five `cells` are squares of odd numbers (`(2r+1)² ≡ 1 mod 8`), hence `cells(cells−1)/2` is always an exact integer
with no rounding case. `SUMMARY.md:59–72`'s five radii, five `cells` and five `pairs` are all exact, and no stage size is
a near-miss.

### 2.5 The shutdown timestamp — **CONFIRMED to the byte**

| quantity | value | evidence |
| :--- | :--- | :--- |
| content | `2026-12-08T15:45:46Z\n` (20 chars + `\n` = **21 bytes**, 1 line) | `xxd DAYTONA_SHUTDOWN_DONE.txt`; `DAYTONA_SHUTDOWN_DONE.txt:1` |
| `mtime` | `2026-12-08 15:45:46.591Z` = `23:45:46.591 +0800` | `stat` |
| content ≡ mtime | yes, to the second | above |
| `ALL DONE` → stamp | `15:43:11 → 15:45:46` = **155 s** | `sweep_results.log:417` |
| `last_sync` → stamp | `15:44:43.111Z → 15:45:46.591Z` = **63 s** | `last_sync_attempt.txt:1`, `stat` |

`SUMMARY.md:20–22` is exact on all four. The only shutdown-related error is the *resource* claim at `:25–26` (PR-3).

---

## 3. NEW — the full job ledger for `sat_results.log`

`sat_results.log` is 47 lines, 3,017 B, mtime `15:44:42.247Z`. It contains **21 `START`** and **13 `DONE`** lines.
The 21 `START`s decompose as **6 junk + 15 genuine** (12 CPU races + 3 GPU), matching `SUMMARY.md:151–156`.

### 3.1 Every job, with START, DONE-or-missing, and wall time

| # | job (as printed) | solver | START (`sat_results.log`) | DONE | wall time | source of wall time |
| -: | :--- | :--- | :--- | :--- | ---: | :--- |
| 1–6 | `P` × 6 (junk, empty `$P`) | Kissat + CaDiCaL | 12-07 `15:28:47` (`:1–6`) | `15:28:49` `winner=none … ERROR` (`:8–13`) | **2 s** ×6 | logged `elapsed=2s` (= span, ✓) |
| 7 | `p104_cpu` | Kissat + CaDiCaL | 12-07 `15:28:47` (`:7`) | **missing** | **86,150.21 s** † | last Kissat clock, `p104_cpu_kissat.out` |
| 8 | `p104_parafrost_gpu` | ParaFROST/GPU | 12-07 `15:31:36` (`:14`) | `12-08 15:18:35` `rc=0 … s UNKNOWN` (`:42`) | **85,619 s** | logged `elapsed=85619s` (= span, ✓) |
| 9 | `P80` | Kissat + CaDiCaL | 12-07 `15:32:23` (`:15`) | `12-08 12:05:05` `winner=kissat` (`:22`) | **73,962 s** | logged (= span, ✓) |
| 10 | `P84` | Kissat + CaDiCaL | 12-07 `15:32:23` (`:16`) | **missing** | **85,881.94 s** † | last clock |
| 11 | `P88` | Kissat + CaDiCaL | 12-07 `15:32:23` (`:17`) | **missing** | **85,887.18 s** † | last clock |
| 12 | `P100` | Kissat + CaDiCaL | 12-07 `15:32:23` (`:18`) | **missing** | **87,139.04 s** † | last clock |
| 13 | `P96` | Kissat + CaDiCaL | 12-07 `15:32:23` (`:19`) | **missing** | **85,894.42 s** † | last clock |
| 14 | `P92` | Kissat + CaDiCaL | 12-07 `15:32:23` (`:20`) | **missing** | **85,896.77 s** † | last clock |
| 15 | `P50` | Kissat + CaDiCaL | 12-08 `12:05:15` (`:25`) | `12:09:56` `winner=kissat` (`:26`) | **281 s** | logged (= span, ✓) |
| 16 | `P62` | Kissat + CaDiCaL | 12-08 `12:10:06` (`:29`) | `12:25:35` `winner=kissat` (`:30`) | **929 s** | logged (= span, ✓) |
| 17 | `P64` | Kissat + CaDiCaL | 12-08 `12:25:45` (`:33`) | `13:56:00` `winner=cadical` (`:34`) | **5,415 s** | logged (= span, ✓) |
| 18 | `P70` | Kissat + CaDiCaL | 12-08 `13:56:04` (`:37`) | `14:25:29` `winner=kissat` (`:38`) | **1,765 s** | logged (= span, ✓) |
| 19 | `P74` | Kissat + CaDiCaL | 12-08 `14:25:47` (`:41`) | `15:23:34` `winner=cadical` (`:47`) | **3,467 s** | logged (= span, ✓) |
| 20 | `P100_parafrost_gpu` | ParaFROST/GPU | 12-08 `15:18:48` (`:44`) | **missing** | **unknown**; ≤ 1,618 s ‡ | bounded by stamp |
| 21 | `P96_parafrost_gpu` | ParaFROST/GPU | 12-08 `15:19:48` (`:46`) | **missing** | **unknown**; ≤ 1,560 s ‡ | bounded by stamp |

† **not a completion time** — the last Kissat progress line; the file's own clock stops there and no `process-time`
line was ever printed for these six. Measured cadence in these six files: median inter-line gap **16.03 / 18.12 / 17.33 /
19.52 / 23.08 / 20.82 s** (P84/P88/P92/P96/P100/p104_cpu), maximum gap **119.19 / 121.23 / 119.19 / 171.59 / 127.16 /
120.14 s**. Each figure is therefore a lower bound with ≤1-cadence slack, and `mtime` is 8.9–28.7 s later still
(PR-4 table).
‡ upper bound only: from START to the shutdown stamp `15:45:46Z`. `P100_parafrost_gpu`'s file mtime `15:45:12.870Z`
implies ≥ 1,584.87 s lived; `P96_parafrost.out`'s mtime `15:24:16.824Z` says nothing about the process (51 B of warning
only — it may have died at once and been copied later).

**All 13 `DONE elapsed` values recompute exactly** from their own `START`/`DONE` stamps (Δ = `0.000 s`, 13/13);
21 − 13 = **8 jobs with no `DONE`**.

### 3.2 The SIGKILL signature: 8 jobs, and it is positive evidence, not inference

Row-by-row terminal-marker scan of all 29 solver transcripts (`grep -E '^(c exit|c raising signal|s |c UNKNOWN)'`):

| job | file | bytes | last line in file (no terminal marker) | reading |
| :--- | :--- | ---: | :--- | :--- |
| `p104_cpu` | `p104_cpu_kissat.out` | 730,123 | bare progress row `c - 86150.21 …` | SIGKILL / host loss |
| `P84` / `P88` / `P92` / `P96` | `P84/P88/P92/P96_kissat.out` | 859,636 / 791,937 / 776,685 / 715,768 | `c - 85881.94 …` / `c u 85887.18 …` / `c - 85896.77 …` / `c - 85894.42 …` | SIGKILL / host loss |
| `P100` | `P100_kissat.out` | 641,749 | `c i 87139.04 …` | SIGKILL / host loss |
| `P100_parafrost_gpu` | `P100_parafrost.out` | 4,147 | **truncated mid-row** at line 43 (`… 3655      343`) | SIGKILL / host loss |
| `P96_parafrost_gpu` | `P96_parafrost.out` | 51 | 1 line, `WARNING - cannot map to cores/SM` | never ran; no marker possible |

**Count = 8 of 8** no-`DONE` jobs carry no `exit`, no `raising signal`, no `s`, no `c UNKNOWN`, no `INTERRUPTED`. Since
Kissat demonstrably catches `SIGTERM` and prints `c raising signal 15 (SIGTERM)` within about half a second (proved
twice here), that absence is **positive evidence of an uncatchable signal** — `SIGKILL`, or the process dying with the
host. All six Kissat files end exactly on a whole progress line (never mid-row), i.e. the kernel lost them between two
flushes; `P100_parafrost.out` *is* truncated mid-row, consistent with a lost C++ stream buffer.

**Jobs with a `SIGTERM` line: exactly 2** — `sat-logs/P64_kissat.out:3917` and `sat-logs/P74_kissat.out:2470`, both
`c raising signal 15 (SIGTERM)`. Both are *race losers* won by CaDiCaL and both **do** have a scheduler `DONE` (`:34`,
`:47`): SIGTERM here means "the launcher reaped the loser after the winner reported", the opposite of the six
missing-`DONE` cases.

Complementary markers: `c exit 20` ×**4** (`P50/P62/P70/P80_kissat.out:1109/1655/2123/10445`) = Kissat UNSAT;
`s UNSATISFIABLE` 16 B ×**2** (`P64/P74_cadical.out`) = CaDiCaL won; `c UNKNOWN` 10 B ×**4**
(`P50/P62/P70/P80_cadical.out`) = CaDiCaL lost quietly; `c INTERRUPTED` + `s UNKNOWN` ×1
(`p104_parafrost.out:1210,1213`) = ParaFROST interrupted but reported; **0 B ×6**
(`P84/P88/P92/P96/P100/p104_cpu_cadical.out`) = CaDiCaL child killed before flushing.

The 6 zero-byte CaDiCaL files match **1-to-1** with the 6 Kissat no-`DONE` jobs — the strongest single argument that one
event took out both children of six races simultaneously (≈`15:24Z`, PR-4 table).

### 3.3 Solver version strings in the archive

| solver | version string | build | evidence | files |
| :--- | :--- | :--- | :--- | ---: |
| **Kissat** | `Version 4.0.4 8af8e56f174b778aef3aa45af9f739b2a5f492c2` | `Mon Dec 7 15:26:59 UTC 2026`, gcc 11.4.0 `-O3 -DNDEBUG` | `sat-logs/P80_kissat.out:8` (version), `:9` (gcc), `:10` (build) — identical in all 12 | **12** |
| **ParaFROST** | `v4.1.1` (Copyright Muhammad Osama Mahmoud) | `Mon Dec 7 15:28:12 UTC 2026`, g++ 11.4.0 + nvcc 12.8.93 | `sat-logs/p104_parafrost.out:10,15`; `sat-logs/P100_parafrost.out:10,15` | **2** |
| **CaDiCaL** | **NOT IN ARCHIVE** | **NOT IN ARCHIVE** | the only `cadical` string anywhere is an error line, `sat-logs/P_cadical.out:1` `cadical: error: DIMACS input file … does not exist` | 0 |

The 12 Kissat files are `P50/P62/P64/P70/P74/P80/P84/P88/P92/P96/P100/p104_cpu`_kissat.out. `P96_parafrost.out` (51 B)
never reached a banner, so even ParaFROST's self-identification is absent for that *job* (v4.1.1 there is inference
from the other two, not evidence).

**⇒ UNSAT verdicts with an unrecorded solver version: 2 of 6** — `P64` and `P74`, both `winner=cadical`
(`sat_results.log:34,47`), resting on 16-byte files containing only `s UNSATISFIABLE`. The four Kissat UNSAT verdicts
(`P50`, `P62`, `P70`, `P80`) are fully identified down to the commit hash. The one UNKNOWN verdict
(`p104_parafrost_gpu`) is identified as ParaFROST v4.1.1. This asymmetry is real and `SUMMARY.md` §4.3's trust-base
paragraph does not mention it.

---

## 4. NEW — quantifying the shared-GPU claim

### 4.1 What the archive establishes (all intervals recomputed to the second)

| fact | value | evidence |
| :--- | :--- | :--- |
| `P100_parafrost_gpu` started | `15:18:48` — **81 s before** `CAMPAIGN START 15:20:09` | `sat_results.log:44`; `sweep_results.log:1` |
| campaign window | `15:20:09 → 15:43:11` = **1,382 s** | `sweep_results.log:1,417` |
| `P100_parafrost_gpu` terminated | **never** (no `DONE` anywhere; file truncated mid-row) | §2.3, §3.2 |
| ⇒ ParaFROST GPU-resident fraction of the campaign | **100 %** (1,382 s / 1,382 s) | above |
| live Kissat at `15:20:09` | **7** (`P74`, `P84`, `P88`, `P92`, `P96`, `P100`, `p104_cpu`), for the window `15:20:09 → 15:23:33.92` = **205 s** | derived ends, PR-4 table + `:47`; `P74_kissat.out:2470` SIGTERM at 3,466.92 s |
| stage time under that load | `R=32`+`R=50`+`R=64` = **186.003 s = 13.9 %** of Σ wall (1,336.259 s) | `sweep_results.log:27,110,193` |
| `R=80` / `R=100` CPU load | R=80 opened with 6 Kissats still live (P84/P88/P92/P96 died 15:23:44–15:23:59, `p104_cpu` 15:24:37); from 15:24:37 only `P100` CPU was live, so **`R=100` (15:29:15→15:43:11) is the only stage with a single CPU solver**; CaDiCaL partners 0 B, liveness **NOT IN ARCHIVE** | `sat_results.log:47`; PR-4 table; §3.2 |
| scheduler budget | `target_cpu=14` | `sat_results.log:21` |

### 4.2 The throughput numbers that are contended, and by how much

**Contended (do not quote as clean):**

| `SUMMARY.md` number | where | contended by | admissible bound on the error |
| :--- | :--- | :--- | :--- |
| five `wall time` values 9.760 / 49.781 / 126.462 / 341.330 / 808.926 s | `:63–67` | resident ParaFROST search on the same 5090 for 100 % of the campaign; 7 live Kissat processes for the first 13.9 % | **NOT IN ARCHIVE** — see 4.3 |
| five `Mstep/s` 10,233.81 / 11,398.99 / 11,821.37 / 10,560.59 / 10,779.64 (and §7 `:452`'s "808.9 s") | `:63–67`, `:451–452` | same | **NOT IN ARCHIVE** — the rates are contended, the surrounding `8.72e12` step count is not |
| "15 min of GPU time" | `:451` | (a) contention, (b) already wrong: 22.271 min | contention part **NOT IN ARCHIVE**; the arithmetic error is exactly **−48.5 %** (PR-1) |
| six UNSAT `elapsed` 281/929/5415/1765/3467/73962 s, and the UNKNOWN's 85,619 s | `:161–171` | 6 further Kissat processes live throughout (their own files log 85,882–87,139 s of clock over the same interval), i.e. up to 7 Kissat + up to 7 CaDiCaL against `target_cpu=14` | **NOT IN ARCHIVE** (no uncontended re-run exists) |

**NOT contended — these are enumeration outputs, not timings, and must not be discounted with the rates:**
`4,225 / 10,201 / 16,641 / 25,921 / 40,401` cells; `8,923,200 / 52,025,100 / 138,453,120 / 335,936,160 / 816,100,200`
pairs and `Σ = 1,351,437,780`; the five `steps executed` `99,882,778,835 / 567,451,716,669 / 1,494,957,211,843 /
3,604,649,599,526 / 8,719,929,573,884` and `Σ = 14,486,870,880,757`; all drift/histogram buckets; all `T_entry`
statistics; the canonical word; the `100.000000 %` classification; and all seven `s` lines / six UNSAT verdicts.
Contention can make a *rate* wrong; it cannot change a count.

### 4.3 The bound, stated honestly

**Direction is one-sided and provable:** a shared GPU can only *slow* the enumeration, so
`measured Mstep/s ≤ uncontended Mstep/s` and `measured wall time ≥ uncontended wall time` — every throughput figure in
`SUMMARY.md` is a **lower bound**, never an upper bound.

**Magnitude is NOT IN ARCHIVE**, for a checkable reason: ParaFROST's progress table has **no time column**
(`sat-logs/P100_parafrost.out:28–43`, `sat-logs/p104_parafrost.out:28–38` print only
`V C L | Conflicts | Restarts | Learnt C L L/C | V(%) C(%)`); a clock appears **only** in the statistics block of the
*completed* run (`p104_parafrost.out:1229` `Solver time : 85591.180 sec`), which the killed P100 run never reached. Since
we cannot compute what fraction of the 5090 the resident ParaFROST held, no numeric bound on the contention error
exists, and any "off by at most X %" figure would be speculation.

**What *can* be bounded is the non-enumeration overhead inside the campaign window:**

| stage | stamp span | logged `wall time` | excess | ratio |
| :-: | ---: | ---: | ---: | ---: |
| R=32 | 10 s | 9.760 | +0.240 s | 1.025 |
| R=50 | 52 s | 49.781 | +2.219 s | 1.045 |
| R=64 | 131 s | 126.462 | +4.538 s | 1.036 |
| R=80 | 353 s | 341.330 | +11.670 s | 1.034 |
| R=100 | 836 s | 808.926 | +27.074 s | 1.033 |
| **Σ** | **1,382 s** | **1,336.259 s** | **+45.741 s = 3.31 %** | — |

The excess grows monotonically with stage length (+0.24 → +27.07 s) while the ratio stays flat at 1.025–1.045: the
signature of a **fixed per-stage setup/aggregation cost**, not of a rate penalty. This is the only quantitative
statement about overhead the archive supports.

**Two checks that argue *against* a large CPU-side effect (neither can test the GPU side):**

1. **No correlation between live-Kissat count and Mstep/s.** `R=64` ran with 7 Kissat processes resident and is the
   **fastest** stage (11,821.37 Mstep/s); `R=100` ran with one and is second slowest (10,779.64). A CPU-contention
   penalty would invert that ordering, so it is **undetectable** here and no CPU-side correction is supported.
2. **ParaFROST was itself starved — real sharing, but no direction for `ant_gpu`.** `P100_parafrost.out:43` had burned
   **3,655 conflicts** since `15:18:48` (**≤ 2.31 conflicts/s**), against **634.4/s** sustained by the same binary on
   the same CNF family on `p104` (`54,293,170 / 85,591.180`; `p104_parafrost.out:1245,1229`): **≥ 274×** degradation.
   It is confounded with ParaFROST's own simplification phase (still early search at 1,584 s) and cannot become an
   `ant_gpu` factor. Both directions are *evidenced* and *unquantified*.

**Patch-ready sentence for `SUMMARY.md` §2B (after the stage table):**
`Both workloads shared the single RTX 5090 for the whole campaign: `P100_parafrost_gpu` started 81 s before the first stage (`sat_results.log:44`) and never terminated, so a ParaFROST search was resident for all 1,382 s of `sweep_results.log`. The five `Mstep/s` figures are therefore *lower bounds* on an unshared GPU; no tighter bound is derivable, because ParaFROST's search table carries no time column and no uncontended re-run of any stage exists. The state/step/pair counts in this section are enumeration outputs and are unaffected.`

---

## 5. Errors found **in round 19 itself** (so this file is not read as endorsing them)

| # | round-19 statement | recomputed |
| -: | :--- | :--- |
| R20-E1 | `P100` CPU's "killed at shutdown, 3 s before the stamp" → "**64.551 s** (in-log: `15:44:42.040`)" (its C-8) | the two halves are mutually inconsistent: `15:45:46.591 − 15:44:42.040 = 64.551 s` uses the stamp **mtime**, while the parenthesised in-log value against the stamp **content** (`15:45:46Z`) is **63.96 s**. Both are admissible; the round should have said which. `SUMMARY.md`'s replacement text must pick one (PR-8 uses 64 s and names the clock). |
| R20-E2 | its §2.1 master table's header asserts "`SUMMARY.md` ant steps 14,486,870,880,757 (cumulative)" for the **Σ** row while the four per-stage cells say "*not stated*" | consistent in substance (only the top stage and the cumulative total are printed, `SUMMARY.md:73–75`), but the Σ row mixes a printed value with four derived ones without marking them. The five per-stage step counts are `NEW` data and are **correct** (my §2 is a different section). |
| R20-E3 | its §3.2 row 8 says `P100_parafrost.out` has "a full banner and 11 search rows" | it has a full banner (`:2–26`), 2 column headers (`:28–29`), a rule (`:30`), **12** complete data rows (`:31–42`) and one truncated row 43 — so 12, not 11. Cosmetic, but this file's line budget is load-bearing here (§2.2). |
| R20-E4 | The "50 AGREE / 16 DIFFER" tally treats `C-4` as one DIFFER while `SUMMARY.md` contains **two** distinct errors in that sentence ("four" vs six jobs; "to the second" vs +8.9…+28.7 s) | counted as 2 in this round (PR-4 covers both; `:187` and `:188`). |

None of these four changes any of round 19's material conclusions — all of which I re-derived independently in §2 and §3
and found correct.

---

## 6. Verification ledger — 58 checks

### A. The 8 carried-over prose items (8 rows)

| # | Check | Verdict |
| -: | :--- | :--- |
| PR-1 | §7 `:451` "15 min of GPU time" | **DIFFER** → 22.271 min / 23.033 min |
| PR-2 | §1 `:24` mtime window `23:44:36…23:45:46` | **DIFFER** → `23:23:44.122…23:45:46.591`, 25/42 outside |
| PR-3 | §1 `:25–26` "Nothing was left running" + "newest … 5 s" | **DIFFER** → 2 live jobs; newest is `P74_kissat.out`, 4.1 s |
| PR-4 | §3B `:187–188` "four jobs … agree to the second" | **DIFFER** → six jobs, +8.878…+28.729 s |
| PR-5 | §1 `:54` gen logs "48–51 each" | **DIFFER** → 48–50 |
| PR-6 | §6 D8 `:395–396` "< 1.3 % / 96.7–99.7 %" | **DIFFER** → 1.26–11.24 % / 94.22–99.29 % |
| PR-7 | §6 D7 `:382–383` the five `sha1`s | **DIFFER** → `d797f401c38d / e7f7238f49ae / f5630ee83f47 / 4a1c3ac0bab5 / 4a1c3ac0bab5` |
| PR-8 | §3B `:196` "3 s before the stamp" | **DIFFER** → 63.96 s (content) / 64.551 s (mtime) |

### B. Round-19 findings re-verified (14 rows)

| # | Check | Verdict |
| -: | :--- | :-: |
| RV-1 | `P80_kissat.out:18` = `p cnf 960578 3873279` | AGREE |
| RV-2 | `P84_kissat.out:18` = `p cnf 1059424 4268673` | AGREE |
| RV-3 | P=80 bytes read 72,029,751 | AGREE |
| RV-4 | P=84 bytes read 79,883,076 | AGREE |
| RV-5 | `P100_parafrost.out` = 4,147 B / 42 lines (+ truncated 43rd, no final NL) | AGREE |
| RV-6 | `DONE P100_parafrost_gpu` = 0 in the archive | AGREE |
| RV-7 | `P100_parafrost.out` has 0 `^s ` lines | AGREE |
| RV-8 | 5 stage `cells` are perfect odd squares (65²,101²,129²,161²,201²) | AGREE |
| RV-9 | `C(cells,2)` = the five `states`, 5/5 | AGREE |
| RV-10 | `Σ pairs` = 1,351,437,780 | AGREE |
| RV-11 | shutdown content `2026-12-08T15:45:46Z`, 21 B, mtime `15:45:46.591` | AGREE |
| RV-12 | `ALL DONE`→stamp = 155 s; `last_sync`→stamp = 63 s | AGREE |
| RV-13 | §6 D11 "85 s" lead for the first ParaFROST job | **DIFFER** → **81 s** |
| RV-14 | §6 D11 "21 s" lead for the second ParaFROST job | AGREE |

### C. Job ledger, signals, solver identity (11 rows)

| # | Check | Verdict |
| -: | :--- | :-: |
| JL-1 | 21 `START`, 13 `DONE` in a 47-line log | AGREE |
| JL-2 | 6 junk races, each `ERROR` after 2 s | AGREE |
| JL-3 | all 13 `DONE elapsed` recompute from stamps (Δ = 0.000 s, 13/13) | AGREE |
| JL-4 | `SUMMARY.md:353` D3 heading "**Five** `DONE` lines are missing" (+ `:187` "The four jobs") | **DIFFER** → 8 no-`DONE` jobs / 6 Kissat |
| JL-5 | jobs with no `DONE` **and** no `exit`/`raising signal`/`s`/`UNKNOWN`/`INTERRUPTED` = **8** (§3.2) | **NEW** |
| JL-6 | jobs with a `SIGTERM` line = **2** (`P64_kissat.out:3917`, `P74_kissat.out:2470`) | **NEW** |
| JL-7 | `c exit 20` = 4 (`P50:1109`, `P62:1655`, `P70:2123`, `P80:10445`) | **NEW** |
| JL-8 | CaDiCaL terminal markers: 16 B ×2, 10 B ×4, 0 B ×6 | **NEW** |
| JL-9 | Kissat version recorded: `4.0.4 8af8e56f…`, built `Mon Dec 7 15:26:59 UTC 2026`, in 12 files | **NEW** |
| JL-10 | CaDiCaL version / build / commit anywhere in the archive | **UNREPRODUCIBLE** (only a 10 B or 16 B status line, plus `P_cadical.out:1`) |
| JL-11 | UNSAT verdicts whose solver version is unrecorded = **2** (P64, P74) | **NEW** |

### D. Shared-GPU / throughput quantification (8 rows)

| # | Check | Verdict |
| -: | :--- | :-: |
| TH-1 | ParaFROST GPU-resident for 100 % of the 1,382 s campaign (start 81 s early, no `DONE`) | **NEW** |
| TH-2 | 7 live Kissat during R=32/50/64 = 186.003 s = 13.9 % of Σ wall | **NEW** |
| TH-3 | ParaFROST progress tables carry **no time column** | **NEW** |
| TH-4 | stage stamp span − logged wall = +0.240/2.219/4.538/11.670/27.074 s = **45.741 s = 3.31 %**, monotone | **NEW** |
| TH-5 | Σ logged wall = 1,336.259 s = 22.271 min vs "15 min" | **DIFFER** (= PR-1) |
| TH-6 | counts unaffected, rates contended, error one-sided (measured ≤ free) | **NEW** |
| TH-7 | a numeric bound on the GPU-sharing error | **UNREPRODUCIBLE** / `NOT IN ARCHIVE` |
| TH-8 | P100 ParaFROST ≤ 2.31 conflicts/s at the cut vs 634.4/s sustained on `p104` (≥ 274×) | **NEW** |

### E. Other independent re-derivations (17 rows)

| # | Check | Verdict |
| -: | :--- | :-: |
| OT-1 | mtime range `15:23:44.122…15:45:46.591Z`, 25/42 outside the quoted window | **DIFFER** (= PR-2) |
| OT-2 | newest log artifact = `P74_kissat.out`, 4.104 s / 4.695 s before the stamp | **DIFFER** (= PR-3) |
| OT-3 | `:25` "Nothing was left running" vs `:199` "still running when the sandbox went down" | **DIFFER** (internal contradiction; `:199` right) |
| OT-4 | `gen_<P>.log` sizes `50,48,48,48,48,48,49,49,49` | **DIFFER** (= PR-5) |
| OT-5 | below-5,000 mass 11.24 / 4.88 / 3.03 / 1.96 / 1.26 % | **DIFFER** (= PR-6) |
| OT-6 | below-20,000 mass 94.22 / 97.32 / 98.32 / 98.91 / 99.29 % | **DIFFER** (= PR-6) |
| OT-7 | D8's `[5000,10000)` masses 62.7/82.9/89.2/93.0/95.5 % (recomputed 62.74/82.88/89.23/92.98/95.46) | AGREE |
| OT-8 | `median = 9977` | **UNREPRODUCIBLE** — pinned only to `[5000,10000)` at 5/5 |
| OT-9 | D7's five `sha1`s | **DIFFER** (= PR-7) |
| OT-10 | `R=80 ≡ R=100` top-50 block (0 of 50 `T_entry` values differ) | AGREE |
| OT-11 | D7 "every one of the 50 rows has `|coord| ≤ 62`" | **DIFFER** → **70** (rank 50 = `(16,8)–(-28,70)`; 7 rows >64 at ranks 8,9,25,33,47,49,50) |
| OT-12 | D7 "`R=64 → R=80` did add exactly 2 pairs to `>= 200000` … neither entered the top 50" | **DIFFER** → **7 of 50** rows replaced (new: 213,950 / 210,664 / 196,502 / 187,945 / 176,967 / 175,678 / 174,631 at ranks 8, 9, 25, 33, 47, 49, 50) |
| OT-13 | drift shares 20/20 cells vs the S3 table | AGREE |
| OT-14 | `throughput = steps/wall` at 5/5, Δ ≤ 8 ppm | AGREE |
| OT-15 | `T_entry` min/median/mean/max, 5/5 (mean admissible inside bucket bounds) | AGREE |
| OT-16 | `:187` "The **four** jobs that never wrote a `DONE` line" | **DIFFER** → six |
| OT-17 | D6's 998-clause header/parser gap (P=100) | AGREE |

**Totals: 22 AGREE · 21 DIFFER · 3 UNREPRODUCIBLE · 12 NEW = 58 checks.** The 8 carried-over prose items are all
still unfixed. `TH-5` duplicates `PR-1`, and `OT-1/2/4/5/6/9` duplicate `PR-2/3/5/6/7` — deliberately: the PROSE half and
the DATA half of the same defect, counted separately so a patch to one cannot be mistaken for a fix of the other.

---

## 7. Correction table

`SUMMARY.md` is **not** edited by this round. "Required text" is literal replacement text for the quoted span.

| correction id | current text (`file:line`) | required text | evidence |
| :--- | :--- | :--- | :--- |
| **PR-1** | `SUMMARY.md:451` `totalling 15 min of GPU time` | `totalling 22.27 min of logged GPU wall time (1,336.259 s; 23.03 min measured stamp-to-stamp, 15:20:09→15:43:11)` | `sweep_results.log:27,110,193,276,359` (wall 9.760/49.781/126.462/341.330/808.926 s); `:1,417` (15:20:09→15:43:11 = 1,382 s) |
| **PR-2** | `SUMMARY.md:24` `` `2026-12-08 23:44:36 … 23:45:46 +0800` = `15:44:36 … 15:45:46Z` `` | `` `2026-12-08 23:23:44.122 … 23:45:46.591 +0800` = `15:23:44 … 15:45:46Z`, in two copy batches (25 files at `23:23:44–23:24:51`, 17 files at `23:44:36–23:45:46`) `` | `stat` on all 42 files: ear 15:23:44.122 (`P80_cadical.out`), late 15:45:46.591 (`DAYTONA_SHUTDOWN_DONE.txt`); 25 files < 15:44:36.449 |
| **PR-3** | `SUMMARY.md:25–26` `Nothing was left running: the newest artifact in the tree (`P100_parafrost.out`) was written 5 s before the shutdown stamp.` | `Two jobs were still live at the cut (`P100` CPU, last Kissat clock `15:44:42.040Z`; `P100_parafrost_gpu`, started `15:18:48Z`, never terminated). The newest logged artifact in the tree is `sat-logs/P74_kissat.out` (`mtime 15:45:41.895Z`, 4.1 s before the stamp); `P100_parafrost.out` is 33.7 s older and carries no in-log timestamp.` | `sat-logs/P100_kissat.out` last line `c i 87139.04`; `sat_results.log:44` (START, no DONE); `stat` (`P74_kissat.out` 15:45:41.895, `P100_parafrost.out` 15:45:12.870, stamp 15:45:46.591); `SUMMARY.md:199` |
| **PR-4** | `SUMMARY.md:187–188` `The four jobs … all four agree to the second` | `The six jobs that never wrote a `DONE` line can still be bracketed from Kissat's own clock (last progress line) and cross-checked against file mtime, which is a copy time and runs 9–29 s later (P84 +10.5 s, P88 +11.6 s, P92 +8.9 s, P96 +17.3 s, p104_cpu +10.5 s, P100 +28.7 s)` | six job ids from `sat_results.log:7,16,17,18,19,20` (all without `DONE`); offsets from `stat` vs `START +` last clock (table in PR-4) |
| **PR-5** | `SUMMARY.md:54` `48–51 each` | `48–50 each` | `sat-logs/gen_100.log` 50 B; `gen_{50,62,64,70,74}` 48 B; `gen_{88,92,96}` 49 B (`stat`) |
| **PR-6** | `SUMMARY.md:395–396` `at every stage < 1.3 % of pairs are below 5,000 steps and 96.7 %–99.7 % are below 20,000` | `below 5,000 steps (1.26 %–11.24 % across the five stages) and 94.22 %–99.29 % are below 20,000` | `sweep_results.log:25,108,191,274,357` cumulative sums over the disjoint buckets (Σ = `states`, 5/5) |
| **PR-7** | `SUMMARY.md:382–383` `` `R=32 → c5e06dd647ba`, `R=50 → 5b617c70c44e`, `R=64 → f73956fbc45d`, `R=80 → b88f81b4a4db`, `R=100 → b88f81b4a4db` `` | `` `R=32 → d797f401c38d`, `R=50 → e7f7238f49ae`, `R=64 → f5630ee83f47`, `R=80 → 4a1c3ac0bab5`, `R=100 → 4a1c3ac0bab5`, hashed over the `rank … class` header line + the 50 data rows + trailing newline `` | `sweep_results.log:30-80, 113-163, 196-246, 279-329, 362-412`; three alternative byte ranges do **not** give the printed digests |
| **PR-8** | `SUMMARY.md:196` `(killed **at shutdown**, 3 s before the stamp)` | `(still running at shutdown, 64 s before the stamp)` | `sat-logs/P100_kissat.out` last line `c i 87139.04`; `15:45:46Z − 15:44:42.040Z = 63.96 s` (64.551 s vs the stamp `mtime` 15:45:46.591) |
| PR-9 | `SUMMARY.md:353` `### D3 — Five `DONE` lines are missing` | `### D3 — Eight `DONE` lines are missing (six Kissat + two ParaFROST GPU)` | `sat_results.log`: 21 `START` (`grep -c 'START '`), 13 `DONE` (`grep -c 'DONE '`); no-`DONE` jobs = `p104_cpu, P84, P88, P92, P96, P100, P100_parafrost_gpu, P96_parafrost_gpu` |
| PR-10 | `SUMMARY.md:418` `launched at 15:18:48 / 15:19:48 — 85 s and 21 s` | `launched at 15:18:48 / 15:19:48 — 81 s and 21 s` | `sat_results.log:44,46` vs `sweep_results.log:1` (`15:20:09`): 15:20:09−15:18:48 = 81 s |
| PR-11 | `SUMMARY.md:386` `every one of the 50 rows has `|coord| ≤ 62`` | `every one of the 50 rows has `|coord| ≤ 70`` | `sweep_results.log:279-329, 362-412` rank 50 = `(16,8)–(-28,70)`; max over all 250 rows = 70 |
| PR-12 | `SUMMARY.md:387` `did add exactly 2 pairs to the `>= 200000` bucket (18 → 20) even though neither entered the top 50` | `did add exactly 2 pairs to the `>= 200000` bucket (18 → 20), and the step also replaced 7 of the 50 top rows (new: 213,950 / 210,664 / 196,502 / 187,945 / 176,967 / 175,678 / 174,631 at ranks 8, 9, 25, 33, 47, 49, 50)` | `sweep_results.log:191,196-246` vs `:274,279-329`; set difference of the 50 `(cell1,cell2)` pairs = 7 added / 7 removed |
| PR-13 | `SUMMARY.md:98–99` `| 80 | **unverified** | **unverified** |` and `| 84 | **unverified** | **unverified** |` | `| 80 | 960,578 | 3,873,279 |` and `| 84 | 1,059,424 | 4,268,673 |` (with the log column reading `gen logs absent; size from `P80_kissat.out:18` / `P84_kissat.out:18``) | `sat-logs/P80_kissat.out:18`; `sat-logs/P84_kissat.out:18`; bytes read `:19` (72,029,751 / 79,883,076) |
| PR-14 | `SUMMARY.md:370` `The `P = 84` CNF, which was launched and ran 85,887 s` | `The `P = 84` CNF, which was launched and ran 85,881.94 s` | `sat-logs/P84_kissat.out` last line `c - 85881.94 …`; `85,887.18 s` is `P88_kissat.out`'s clock |
| PR-15 | `SUMMARY.md:426–428` (D12's parenthetical) `… quote that only with the host caveat, never as a Daytona number.)` | `the Daytona run parsed the identical header: `p104_cpu_kissat.out:18` `p cnf 1626254 6533981` and `p104_parafrost.out:23` `Found header 1626254 6533981`; what is *not* archived is a `gen_104` log, so identity with the `.14` instance is header-level, not file-level` | `sat-logs/p104_cpu_kissat.out:18`; `sat-logs/p104_parafrost.out:23-24` (126,025,077 B = 120.187 MiB) |
| PR-16 | `SUMMARY.md:408` `research/CAMPAIGN_STATE.md` line 188` | `research/CAMPAIGN_STATE.md`, the sentence `- **Daytona (RTX 5090 + 16 EPYC vCPUs + 128 GiB RAM)** — **CAMPAIGN COMPLETE …**` (**`:555` as of `20:04:45`** — cite it by text, never by line number) | `research/CAMPAIGN_STATE.md:555` (verbatim, file now 3,416 lines / 504,677 B, mtime `20:04:45`). **No line number is stable in this file**: the same sentence read `:188` → `:278` (round 19, `19:05`) → `:539` (my own check, `19:55`) → `:555` (`20:04`). It is an append-only campaign log still being written by other agents; a line-number citation into it is stale within the hour. `:188` was never a Daytona line |
| PR-17 | `SUMMARY.md:43` (`CPU SAT solvers … and **CaDiCaL**`, sourced to "`P64_cadical.out` banners") and the trust-base bullet at `:289–291` — neither records a CaDiCaL version | `add: "CaDiCaL's version, build date and commit are **not in the archive**; `P64` and `P74` therefore rest on a solver identified only by name."` | `sat-logs/P64_cadical.out`/`P74_cadical.out` = 16 B (`s UNSATISFIABLE`); `sat-logs/P_cadical.out:1` is the only other mention |

---

## 8. What remains open after this round

1. **Host CPU/RAM (`D-9`)** — **NOT IN ARCHIVE**. Needs `nproc`/`cpu.max`/`memory.max`/the Daytona spec record.
   `253 GB` (`P100_parafrost.out:14`) is `/proc/meminfo`, which is not namespaced, and `AMD EPYC 9654 96-Core` (`:13`)
   is a vendor model string; neither measures the container.
2. **The ≈`15:24Z` cluster, and why `P100` CPU outlived it by 20.1 min** — needs the launcher script and
   `dmesg`/`journalctl`. The archive shows the *shape* precisely (8 no-`DONE` jobs, 6 with a 0-byte CaDiCaL twin, all
   six Kissat files ending on a whole progress line) but not the cause.
3. **`median = 9977` / `mean = 10xxx`** — bucket-level only; needs the per-pair `T_entry` dump.
4. **CaDiCaL identity** — no banner was ever written, and no re-attempt is possible from here.
5. **The magnitude of the GPU-sharing penalty on `ant_gpu`** — needs a ParaFROST build that timestamps its search rows,
   or one uncontended re-run of any single stage.
6. **`queued_P=29`** (`sat_results.log:21`) — the cited `scratch-codex/sat_sweep.sh` is `cryptominisat5`-based and
   cannot have produced this log; the real launcher is **NOT IN ARCHIVE**.

Nothing here touches any mathematical claim. The exhaustive-enumeration statement (100.000000 % of `816,100,200` pairs
lock into the standard 104-highway) and the six box-relative UNSAT verdicts are arithmetic inside the archive; every
correction above is to *prose about clocks, sizes, digests and signals*, and each one leaves the counts — and therefore
the payload of `SUMMARY.md` §4 — untouched. No Lean claim is touched by anything in this file.
