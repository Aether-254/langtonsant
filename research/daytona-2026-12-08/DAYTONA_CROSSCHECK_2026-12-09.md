# Daytona RTX 5090 archive — independent cross-check of `SUMMARY.md`

**Auditor**: data/paper delegate, 2026-12-09
**Target**: `research/daytona-2026-12-08/SUMMARY.md` (451 lines, mtime 2026-12-09 16:16:56 +0800)
**Method**: re-read every raw log with `grep`/`awk`/`python3`; no number below is copied from `SUMMARY.md`.
**Scope**: read-only. No `.lean` file, no build, no git operation was performed.
**Verification clock**: 2026-12-09 16:57 +0800. All `mtime` values are `+0800`; all in-log stamps are UTC, so a log stamp of `15:45:46Z` and an mtime of `23:45:46 +0800` are the same instant (checked: `TZ=Asia/Shanghai date -d 2026-12-08T15:45:46Z` → `2026-12-08 23:45:46 +0800`).

**Verdict: the headline claims hold 21/21. Eight secondary claims DIFFER (§3, D-1…D-8), plus one item (D-9) that is recorded as not adjudicable from this archive.**

Log line references are `file:line` against the files as they exist in this folder.

---

## 1. Headline claims — 21/21 AGREE

| # | Claim (as stated in SUMMARY) | SUMMARY value | Recomputed value | Verdict | Evidence |
| -: | :--- | :--- | :--- | :-: | :--- |
| 1 | Number of GPU stages | 5 | 5 blocks (`R=32,50,64,80,100`) | **AGREE** | `sweep_results.log:3,86,169,252,335` |
| 2 | `R=32` `states` | 8,923,200 | 8,923,200 | **AGREE** | `sweep_results.log:9` (header) and `:14` (summary, identical) |
| 3 | `R=32` elapsed (`wall time`) | 9.760 s | 9.760 s | **AGREE** | `sweep_results.log:27` |
| 4 | `R=50` `states` | 52,025,100 | 52,025,100 | **AGREE** | `sweep_results.log:92`, `:97` |
| 5 | `R=50` elapsed | 49.781 s | 49.781 s | **AGREE** | `sweep_results.log:110` |
| 6 | `R=64` `states` | 138,453,120 | 138,453,120 | **AGREE** | `sweep_results.log:175`, `:180` |
| 7 | `R=64` elapsed | 126.462 s | 126.462 s | **AGREE** | `sweep_results.log:193` |
| 8 | `R=80` `states` | 335,936,160 | 335,936,160 | **AGREE** | `sweep_results.log:258`, `:263` |
| 9 | `R=80` elapsed | 341.330 s | 341.330 s | **AGREE** | `sweep_results.log:276` |
| 10 | `R=100` `states` | 816,100,200 | 816,100,200 | **AGREE** | `sweep_results.log:341`, `:346` |
| 11 | `R=100` elapsed | 808.926 s | 808.926 s | **AGREE** | `sweep_results.log:359` |
| 12 | Σ `states` over stages (explicitly *not* a state count) | 1,351,437,780 | 1,351,437,780 | **AGREE** | sum of `:14,97,180,263,346` |
| 13 | Top-stage ant steps `8.72 × 10¹²` | 8,719,929,573,884 | 8,719,929,573,884 = 8.719930 × 10¹² | **AGREE** | `sweep_results.log:358` |
| 14 | Cumulative ant steps `14.49 × 10¹²` | 14,486,870,880,757 | 14,486,870,880,757 = 14.486871 × 10¹² | **AGREE** | Σ of `:26,109,192,275,358` |
| 15 | Candidate cells at `r = 100` = `(2r+1)²` | 40,401 | 40,401 = 201² | **AGREE** | `sweep_results.log:340` |
| 16 | Pair count via closed form `C((2r+1)², 2)` at `r = 100` | 816,100,200 | `C(40401,2) = 40401·40400/2 = 816,100,200` | **AGREE** | closed-form recompute; `sweep_results.log:340,346` |
| 17 | `s UNSATISFIABLE` tally | 6 | 6 | **AGREE** | `P50_kissat.out:1052`, `P62_kissat.out:1598`, `P64_cadical.out:1`, `P70_kissat.out:2066`, `P74_cadical.out:1`, `P80_kissat.out:10389` |
| 18 | `s SATISFIABLE` tally | 0 | 0 (`grep -l` returns nothing) | **AGREE** | `grep -H '^s ' sat-logs/*.out` |
| 19 | `s UNKNOWN` tally | 1 | 1 | **AGREE** | `p104_parafrost.out:1213` |
| 20 | Total `^s ` lines across `sat-logs/*.out` | 7 | 7 = 6 UNSAT + 0 SAT + 1 UNKNOWN | **AGREE** | `grep -c '^s '` summed over 29 `.out` files |
| 21 | Shutdown stamp equality | content `2026-12-08T15:45:46Z` == mtime `23:45:46 +0800` | content `2026-12-08T15:45:46Z` (21 B, 1 line); mtime `2026-12-08 23:45:46.591022705 +0800` = `15:45:46.591Z`; epoch `1796744746` | **AGREE** | `DAYTONA_SHUTDOWN_DONE.txt:1` + `stat` |

### 1b. Supporting claims also re-derived (all AGREE)

| Claim | Recomputed | Verdict |
| :--- | :--- | :-: |
| `states = C(cells,2)` at every stage | 5/5 exact (`4225→8,923,200`; `10201→52,025,100`; `16641→138,453,120`; `25921→335,936,160`; `40401→816,100,200`) | AGREE |
| `cells = (2r+1)²` at every stage | 5/5 exact | AGREE |
| Σ drift counts = `states` | 5/5 exact | AGREE |
| Σ histogram buckets = `states` | 5/5 exact | AGREE |
| `locked, other word` / `locked, other drift` / `timeouts (no lock)` / `boundary hits` = 0 | 20/20 zeros | AGREE |
| `standard 104-highway` = 100.000000 % at every stage | 5/5, `= states` | AGREE |
| Canonical word 104 chars, byte-identical in all 5 blocks | length 104, 5 identical lines | AGREE (`:11,94,177,260,343`) |
| 21 `START` / 13 `DONE` lines | 21 / 13 | AGREE |
| 6 junk `START P (` launches | 6, all `DONE … result=ERROR` 2 s later | AGREE (`sat_results.log:1-13`) |
| 15 genuine attempts = 12 CPU races + 3 ParaFROST | 12 + 3 = 15 | AGREE |
| 12 distinct CNFs | 11 × `sweepL_<P>.cnf` + `p104_block_plain.cnf` | AGREE |
| 7/7 `DONE elapsed` recompute from `START`/`DONE` stamps | 7/7 exact (incl. 6 junk @ 2 s), e.g. `P80` 73,962 s, `p104_parafrost_gpu` 85,619 s | AGREE (`sat_results.log:14,22,26,30,34,38,42,47`) |
| Σ six UNSAT `elapsed` = 85,819 s | 281+929+5415+1765+3467+73962 = 85,819 s = 23.839 h | AGREE |
| Σ eight undecided Kissat clocks = 516,849 s | 85,882+85,887+85,897+85,894+87,139+86,150 = 516,849 s | AGREE |
| Kissat internal last stamps quoted in §3B | 85,881.94 / 85,887.18 / 85,896.77 / 85,894.42 / 87,139.04 / 86,150.21 — all exact (`tail -3` of each `*_kissat.out`) | AGREE |
| `>= 200000` histogram bucket = 4/9/18/20/20 | exactly `4,9,18,20,20` | AGREE |
| `T_entry` max = 248,607, drift `(2,2)`, cells `(16,8)` & `(-17,60)` | `R=100` rank 1 row | AGREE (`sweep_results.log:362`) |
| `min = 162`, `median = 9977` at all 5 stages | 5/5 identical; means `10570.6→10284.3→10174.6→10107.2→10061.9`; maxima `207883→239559→248607→248607→248607` | AGREE |
| `(-2,-2)` share table 65.87/84.72/90.44/93.79/95.99 % | 65.87/84.72/90.44/93.79/95.99 % | AGREE |
| `sat-logs/` = 38 files; 29 solver `.out` (13 kissat + 13 cadical + 3 parafrost); 9 `gen_*.log`; 2 `P_*` junk | 38 = 29 + 9; 29 = 13+13+3 | AGREE |
| `P96_parafrost.out` = 51 B (SM-mapping warning only) | 51 B, 1 line | AGREE |
| `P100_parafrost.out` = 4,147 B, 3,655 conflicts, 0 `s` lines | 4,147 B, 1311 lines, 0 `s` lines | AGREE |
| `p104_cpu_kissat.out` = 730,123 B; `p104_cpu_cadical.out` = 0 B | 730,123 B / 0 B | AGREE |
| D6: header 6,042,409 vs parser 6,041,411 = 998 short | `gen_100.log`: `clauses 6042409`; `P100_parafrost.out:24`: `Read 1503208 Variables, 6041411 Clauses` → 998 | AGREE |
| `CAMPAIGN ALL DONE` 155 s before shutdown stamp | 15:43:11 → 15:45:46 = 155 s | AGREE (`sweep_results.log:417`) |
| `last_sync_attempt` 63 s before shutdown | 15:44:43 → 15:45:46 = 63 s | AGREE (`last_sync_attempt.txt:1`) |
| `R=80` and `R=100` top-50 blocks byte-identical | identical: both sha1 `4a1c3ac0bab5…` over the 50 data rows (see D-7 note in §3) | AGREE on the *claim* |
| `R=64 → R=80` added 2 pairs to `>= 200000` bucket (18 → 20) | 18 → 20 | AGREE |

---

## 2. Re-derivation commands used

```bash
cd research/daytona-2026-12-08
# stage blocks, states, steps, wall
grep -n 'STAGE R=\|^states\|^steps executed\|^wall time\|^black cells' sweep_results.log
# closed form + per-stage internal arithmetic (drift/hist sums, C(cells,2))
python3 - <<'PY'   # splits on r'>>> STAGE R=\d+ board=' — NOTE: r'>>> STAGE R=\d+\'
                   # alone also matches the '... DONE end=' lines and yields broken blocks
...PY
# verdict tally
grep -H '^s ' sat-logs/*.out ; grep -c '^s ' sat-logs/*.out | awk -F: '{s+=$2} END{print s}'
# shutdown stamp vs mtime
cat DAYTONA_SHUTDOWN_DONE.txt ; stat -c '%n mtime=%y epoch=%Y' DAYTONA_SHUTDOWN_DONE.txt
TZ=Asia/Shanghai date -d '2026-12-08T15:45:46Z' +'%Y-%m-%d %H:%M:%S %z'
# archive-wide mtime census (this is how D-2 below was found)
find . -type f ! -name SUMMARY.md -printf '%TH:%TM:%TS %10s %p\n' | sort -k3
```

---

## 3. DIFFER list — 8 secondary claims, reported not smoothed (plus D-9, recorded)

None of these touches the 21 headline numbers. They are stated here because `SUMMARY.md` presents them as facts and a reader will quote them.

### D-1 (material) — §7 "totalling **15 min** of GPU time"

* SUMMARY: five nested stages total *15 min* of GPU time.
* Recomputed: Σ logged `wall time` = `9.760 + 49.781 + 126.462 + 341.330 + 808.926 = 1336.259 s = **22.27 min**`. Campaign wall clock `15:20:09 → 15:43:11 = **23 min 02 s**`.
* **DIFFER** (15 vs 22.3 / 23.0). Evidence: `sweep_results.log:27,110,193,276,359` and `:1,417`. "15 min" understates the GPU cost by ~48 %.

### D-2 (material) — §1 "every archived file carries a local mtime of `2026-12-08 23:44:36 … 23:45:46 +0800`"

* Recomputed full census (42 archive files; `SUMMARY.md` excluded because it was written the next day, and this cross-check file excluded because it is evidence *about* the archive, not part of it): mtimes fall into **two** batches:
  * `23:23:44 – 23:24:51 +0800` — **25 files** (`P80_*`, `P84_*`, `P88_*`, `P92_*`, `P96_*`, `p104_cpu_*`, `p104_parafrost.out`, `P_*`, all 9 `gen_*.log`) = `15:23:44 – 15:24:51Z`;
  * `23:44:36 – 23:45:46 +0800` — **17 files** (`sweep_results.log`, `sat_results.log`, `last_sync_attempt.txt`, `P50/P62/P64/P70/P74/P100_*`, `DAYTONA_SHUTDOWN_DONE.txt`).
* Real range is `23:23:44 … 23:45:46 +0800`, not `23:44:36 … 23:45:46`.
* **DIFFER** — 25 of 42 files (60 %) are excluded by the quoted interval.

### D-3 (material) — §1 "the newest artifact in the tree (`P100_parafrost.out`) was written 5 s before the shutdown stamp"

* Recomputed (UTC): stamp `15:45:46.591`. `sat-logs/P74_kissat.out` mtime `15:45:41.895` → **4.11 s** before the stamp. `sat-logs/P100_parafrost.out` mtime `15:45:12.870` → **33.13 s** before the stamp. `P100_kissat.out` `15:45:10.768` → 35.2 s.
* So the "5 s" figure belongs to `P74_kissat.out`, and `P100_parafrost.out` is neither the newest artifact nor 5 s before the stamp.
* **DIFFER** (wrong file + wrong interval). Evidence: `stat` on `sat-logs/P74_kissat.out`, `sat-logs/P100_parafrost.out`, `DAYTONA_SHUTDOWN_DONE.txt`.

### D-4 (material) — §3B "all four agree **to the second**, which is why the missing `DONE` lines are an accounting loss, not a data loss"

* Kissat-clock end vs file mtime, recomputed (`START + last stamp`, all UTC):

  | job | `START + Kissat clock` | file mtime | Δ |
  | :--- | ---: | ---: | ---: |
  | `P84` | 15:23:44.940 | 15:23:55.442 | **+10.50 s** |
  | `P88` | 15:23:50.180 | 15:24:01.821 | **+11.64 s** |
  | `P92` | 15:23:59.770 | 15:24:08.648 | **+8.88 s** |
  | `P96` (CPU) | 15:23:57.420 | 15:24:14.729 | **+17.31 s** |
  | `p104_cpu` | 15:24:37.210 | 15:24:47.693 | **+10.48 s** |
  | `P100` (CPU) | 15:44:42.040 | 15:45:10.768 | **+28.73 s** |

* Agreement is within 9–29 s, **not to the second**.
* Stronger objection: **these mtimes are archive-copy times, not solver write times.** Proof from inside the same archive: `P80_kissat.out`'s own `DONE` line is `2026-12-08 12:05:05` (`sat_results.log:22`), but its mtime is `15:23:48.769Z` — a **3 h 18 m** gap. All 42 mtimes form an alphabetical, 2–4 s-spaced copy sequence (`P80_cadical` :44, `P80_kissat` :48, `P84_cadical` :50, `P84_kissat` :55, `P88_cadical` :57, … `gen_100` :24:24, `gen_50` :24:26 …). The §3B corroboration therefore works numerically only by coincidence: the copy ran at the very moment the remaining CPU jobs were being killed.
* **Consequence**: the *conclusion* of §3B (the six jobs ran to ~85 k s and were killed mid-search, no verdict) is still correct, because it rests on the Kissat clocks and the missing `s` lines, both of which reproduce exactly. Only the mtime corroboration is invalid.
* **DIFFER** on "to the second"; conclusion unaffected.

### D-5 (minor) — §1 `gen_<P>.log` sizes "48–51 each"

* Recomputed `wc -c`: `48,48,48,48,48,48,49,49,50` → range **48–50**. No `gen` log is 51 B (the 51-byte file in this archive is `P96_parafrost.out`).
* **DIFFER** (off-by-one range). Evidence: `wc -c sat-logs/gen_*.log`.

### D-6 (minor) — D7 "every one of the 50 rows has `|coord| ≤ 62`"

* Recomputed `max |coordinate|` over each top-50 block: `R=32 → 32`, `R=50 → 50`, `R=64 → 64`, `R=80 → 70`, `R=100 → 70`.
* The identical `R=80`/`R=100` table contains `(-28, 70)` at rank 50 and `(-29, 69)` at rank 49 (`sweep_results.log:410,411`), so the bound is **70**, not 62.
* D7's *conclusion* survives: the maximum entry delay `248,607` is attained at `(16,8)` / `(-17,60)`, both inside `r ≤ 64`, so all extremal `T_entry` values really are already present at `R = 64`. Only the supporting bound is wrong.
* **DIFFER** (supporting figure only).

### D-7 (minor) — D7's quoted `sha1` digests are not reproducible

* SUMMARY quotes `c5e06dd647ba / 5b617c70c44e / f73956fbc45d / b88f81b4a4db / b88f81b4a4db`.
* Recomputing `sha1` over the 50 data rows (header line excluded, trailing newline included) gives `d797f401c38d / e7f7238f49ae / f5630ee83f47 / 4a1c3ac0bab5 / 4a1c3ac0bab5`.
* The **equality pattern is confirmed** (`R=80 ≡ R=100`, all others distinct), so D7's substance is AGREE; only the digest bytes are unreproducible without knowing the exact byte range hashed.
* **DIFFER** (cited digest values not verifiable as stated).

### D-8 (minor) — D8 "at every stage < 1.3 % of pairs are below 5,000 steps and 96.7 %–99.7 % are below 20,000"

* Recomputed from the archived histograms:

  | stage | below 5,000 | below 20,000 |
  | :-: | ---: | ---: |
  | R=32 | **11.24 %** | **94.22 %** |
  | R=50 | 4.88 % | 97.32 % |
  | R=64 | 3.03 % | 98.32 % |
  | R=80 | 1.96 % | 98.91 % |
  | R=100 | 1.26 % | 99.29 % |

* "`< 1.3 %`" holds **only at `R = 100`** (the other four stages are 1.96 %, 3.03 %, 4.88 %, 11.24 %). "`96.7 %–99.7 %`" is also wrong: the true range is **94.2 %–99.3 %**.
* **DIFFER** (both halves). D8's *conclusion* — that the median sits in the dense `[5000,10000)` bucket, whose shares recompute to 62.7 / 82.9 / 89.2 / 93.0 / 95.5 % exactly as quoted — is unaffected.

### D-9 (recorded, **no** numeric DIFFER) — host description vs `CAMPAIGN_STATE.md` prose

* Log agrees with the summary (`sat_results.log:21`: `target_cpu=14`), and the ParaFROST banner does say `AMD EPYC 9654 96-Core` with 253 GB. Recorded only because D10 discusses it; **no numeric disagreement found in the archive itself** — the only conflict is with `research/CAMPAIGN_STATE.md:188` prose ("16 EPYC vCPUs + 128 GiB RAM"), which is outside this archive.
* Listed here only so the count is complete: inside this archive there is **nothing to disagree with**; the conflict is with `research/CAMPAIGN_STATE.md:188`, which is outside the archive and therefore outside this audit's scope.

---

## 4. What this cross-check does **not** claim

* It does not re-verify any *mathematical* conclusion. "100.000000 % of 816,100,200 pairs lock into the standard 104-highway" is *arithmetic inside the archive*, not an independent enumeration: no `.cnf`, no per-pair dump and no GPU kernel source is archived here, so the sweep itself was not re-run. `SUMMARY.md` already says this ("supports — it does not prove").
* It does not re-verify the SAT verdicts. The six `s UNSATISFIABLE` lines are counted, not proved; no LRAT/LPR proof object is archived, so these remain `\SAT`-grade (trusted encoding + trusted solver), never `\LR`/`\K`.
* It does not re-verify D6's "998 missing clauses" cause, only its arithmetic (998 confirmed).
* It does not touch any Lean claim — this archive contains no Lean content.

---

## 5. Bottom line

* Headline set (5 stage `states`, 5 stage `elapsed`, Σ `states`, both `× 10¹²` ant-step figures, candidate-cell/pair closed form, the four `s`-line tallies, and the shutdown-stamp/mtime equality): **21/21 AGREE**.
* Secondary claims: **8 DIFFER** — D-1 (15 min vs 22.3 min), D-2 (mtime range excludes 25 of 42 files), D-3 (5 s interval attributed to the wrong file), D-4 ("to the second" mtime agreement; mtimes are copy times), D-5 (gen log size range), D-6 (`|coord| ≤ 62` vs 70), D-7 (unreproducible digests), D-8 (histogram-tail percentages) — plus D-9, recorded as not adjudicable here.
* Nothing here is a data loss: every DIFFER is a *statement about* the logs, not a corrupted log line. The archive's auditable core (stamps, counters, solver verdicts, `START`/`DONE` arithmetic, stage internal sums) re-derives cleanly and independently of `SUMMARY.md`.
