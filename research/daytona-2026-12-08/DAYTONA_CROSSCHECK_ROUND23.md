# Daytona RTX 5090 archive — cross-check ROUND 23 (patch-application audit of PR-1 … PR-17)

**NO LEAN CLAIM DEPENDS ON ANYTHING IN THIS FILE.** Every statement below is a statement about prose,
timestamps, byte counts, digests and log bookkeeping. Nothing here is folded into any theorem count, and
nothing here is `sorry`-free or otherwise relevant to `LangtonsAnt.lean`, `PeriodicWords` or any
`SingleBlack*` target. This file is an audit of an audit; it carries no mathematical content at all.

**Auditor**: research sub-agent, 2026-12-09. **Target**: `research/daytona-2026-12-08/SUMMARY.md`
(473 lines, 34,044 B, `sha1 db12c080fb4958bac851f851ceabc563b54fa7c0`, mtime
`2026-12-09 22:09:16.010 +0800`). **Predecessor**: `DAYTONA_CROSSCHECK_ROUND20.md` (534 lines, 58 checks:
22 AGREE / 21 DIFFER / 3 UNREPRODUCIBLE / 12 NEW).
**Owned file**: this one only. `SUMMARY.md`, `sat-logs/`, `sweep_results.log`, `sat_results.log`,
`DAYTONA_SHUTDOWN_DONE.txt`, `last_sync_attempt.txt` and `research/CAMPAIGN_STATE.md` were read-only.
No `.lean` file, no `lake build`, no git write, no archive edit. Commands used: `stat`, `wc`, `grep`,
`sha1sum`, `xxd`, `sed -n`, `python3` (pure read + hash + arithmetic).

**Purpose.** Round 20 published 17 patch items (`PR-1 … PR-17`, two of them two-part) and the Lead applied
them. Round 21 and round 22 are separate reports and were **not** used as evidence here: every verdict below
was recomputed from the raw archive bytes. This round asks only one question per item: *is the patched
sentence present, is it the text round 20 asked for, and is it true?*

**Verdict for this round: 13 APPLIED · 3 APPLIED-BUT-WRONG · 1 NOT APPLIED (2nd site) = 17 of 17 audited.**
No patch was skipped, and no count, histogram, digest input, verdict or arithmetic claim was disturbed.
But **five of the patched sentences now contradict other sentences in the same document** (see §5, `R23-1 … R23-6`),
three of them because the patch fixed one line and left its immediate neighbours untouched.

> **`CAMPAIGN_STATE.md` rule compliance.** This file cites `research/CAMPAIGN_STATE.md` **only by quoted
> sentence**, never by line number. For the record: the file is now **4,078 lines** (`wc -l`), up from
> 3,416 at round 20 — which is exactly why no line number into it may be trusted.

---

## 1. Method and the byte-level baseline

`SUMMARY.md` grew **462 → 473 lines** and **31,727 → 34,044 B** since round 20 (`+11 lines, +2,317 B`), which is
the right order of magnitude for 17 prose patches (`stat -c '%s %y' SUMMARY.md` →
`34044 2026-12-09 22:09:16.009713955 +0800`). The archive itself is unchanged: **42 raw artifacts**,
`sat-logs/` holding **38** entries, exactly as round 20 measured.

```
$ cd research/daytona-2026-12-08 && ls -1 sat-logs | wc -l
38
$ find . -maxdepth 2 -type f \( -path './sat-logs/*' -o -name 'sweep_results.log' \
    -o -name 'sat_results.log' -o -name 'DAYTONA_SHUTDOWN_DONE.txt' \
    -o -name 'last_sync_attempt.txt' \) | wc -l
42
$ wc -l SUMMARY.md && stat -c '%s' SUMMARY.md
473 SUMMARY.md
34044
$ sha1sum SUMMARY.md
db12c080fb4958bac851f851ceabc563b54fa7c0  SUMMARY.md
```

Line numbers quoted below are **as of this read** (`SUMMARY.md` @ 473 lines). Every one of them shifted by
−2 … +3 relative to round 20's citations, because the patches changed line lengths.

---

## 2. The 17 patches, one by one

Format: **verbatim current sentence** → `SUMMARY.md:<line>` as of this read → the raw command → raw output →
verdict.

### PR-1 — §7 abstract, "15 min of GPU time" → measured wall time — **APPLIED**

> `449: `816,100,200` unordered pairs of black cells of radius ≤ 100, in five nested stages totalling 22.27 min of logged GPU wall time (1,336.259 s; 23.03 min measured stamp-to-stamp, 15:20:09→15:43:11)`

```
$ grep -n 'wall time' sweep_results.log
27:wall time              : 9.760 s  (10233.81 Mstep/s)
110:wall time              : 49.781 s  (11398.99 Mstep/s)
193:wall time              : 126.462 s  (11821.37 Mstep/s)
276:wall time              : 341.330 s  (10560.59 Mstep/s)
359:wall time              : 808.926 s  (10779.64 Mstep/s)
$ sed -n '1p;417p' sweep_results.log
=== CAMPAIGN START Tue Dec  8 15:20:09 UTC 2026 ===
=== CAMPAIGN ALL DONE Tue Dec  8 15:43:11 UTC 2026 ===
```

Recomputation: `9.760+49.781+126.462+341.330+808.926 = 1,336.259 s = 22.27098 min` → `22.27 min` ✓;
`15:43:11 − 15:20:09 = 1,382 s = 23.0333 min` → `23.03 min` ✓. The retracted string `totalling 15 min of GPU
time` survives **once** in the file, at `:11`, inside the audit banner where it is quoted in order to be
refuted — correct usage, not a leak (`grep -c -F '15 min of GPU' SUMMARY.md` → `1`).

### PR-2 — §1 audit banner, the mtime window — **APPLIED**

> `24: > file carries a local mtime of `2026-12-08 23:23:44.122 … 23:45:46.591 +0800` = `15:23:44 … 15:45:46Z` (two copy batches: 25 files at `23:23:44–23:24:51`, 17 files at `23:44:36–23:45:46`), so the archive`

```
$ stat -c '%y %n' sat-logs/P80_cadical.out DAYTONA_SHUTDOWN_DONE.txt
2026-12-08 23:23:44.122445381 +0800 sat-logs/P80_cadical.out
2026-12-08 23:45:46.591022705 +0800 DAYTONA_SHUTDOWN_DONE.txt
$ python3 (all 42 mtimes, split at 15:44:36Z)
n files: 42
earliest 15:23:44.122 sat-logs/P80_cadical.out
latest   15:45:46.591 DAYTONA_SHUTDOWN_DONE.txt
batch1: 25 15:23:44.122 -> 15:24:51.199
batch2: 17 15:44:36.449 -> 15:45:46.591
```

Both endpoints, both batch counts and both batch ranges reproduce exactly. Local→UTC is `−8 h`, so
`23:23:44.122 +0800 = 15:23:44.122Z` ✓. The retracted string `14:44:36` no longer occurs (`grep -c` → `0`).

### PR-3 — §1 audit banner, "Nothing was left running" / "5 s" — **APPLIED-BUT-WRONG**

> `25: > was pulled off the host during the shutdown window itself. Two jobs were still live at the cut (`P100` CPU, last Kissat clock `15:44:42.040Z`; `P100_parafrost_gpu`, started `15:18:48Z`, never terminated). The newest logged artifact in`
> `26: > the tree is `sat-logs/P74_kissat.out` (`mtime 15:45:41.895Z`, 4.1 s before the stamp); `P100_parafrost.out` is 33.7 s older and carries no in-log timestamp.`

```
$ tail -1 sat-logs/P100_kissat.out
c i 87139.04 421 26 0 2757 4120028 3 96490550 146557 3.2 40 12 1 3 70% 91488 353580 31065 2%
$ sed -n '44p' sat_results.log
[2026-12-08 15:18:48] START P100_parafrost_gpu
$ stat -c '%y %s' sat-logs/P74_kissat.out sat-logs/P100_parafrost.out
2026-12-08 23:45:41.895971649 +0800 194130    (P74_kissat.out)
2026-12-08 23:45:12.870656772 +0800   4147    (P100_parafrost.out)
$ python3  # deltas against the stamp content (15:45:46Z) and the stamp mtime (15:45:46.591)
P74    4.104 s (content) / 4.695 s (mtime)
P100g 33.129 s (content) / 33.720 s (mtime)
```

* `15:32:23 + 87,139.04 s = 15:44:42.040` ✓ (`datetime` exact to the millisecond).
* `P74_kissat.out` is the newest logged artifact, `4.1 s` before the stamp ✓ (`4.104 s`).
* `START P100_parafrost_gpu` with **no `DONE` anywhere** ✓ (`grep -rn 'DONE P100_parafrost_gpu' .` → empty).
* `P100_parafrost.out` carries no in-log timestamp ✓ (its search table has no time column, `:28–29`).
* **WRONG: `33.7 s older`.** Against the stamp the sentence itself names (`15:45:46Z`, content) the answer is
  **32.9–33.1 s**, not 33.7. `33.720 s` is the delta against the stamp's **`mtime`** `15:45:46.591Z`, i.e. the
  very quantity that `:14` of the same document tells readers never to use ("all 42 mtimes are archive-copy
  times, not solver write times"). **The document's own banner already prints the correct figure**:

  > `11: > **D-3** the "5 s before stamp" artifact is `P74_kissat.out` (4.11 s), not `P100_parafrost.out` (33.13 s);`

  So `:26` says 33.7 s and `:11` says 33.13 s for the same interval — an internal disagreement of `0.591 s`,
  which is *exactly* the stamp's `mtime − content` offset (`15:45:46.591 − 15:45:46.000 = 0.591`). The pair
  `4.1` / `33.7` mixes two clocks: `4.1` is content-referenced, `33.7` is mtime-referenced.

**Required text (v2):** `… (`mtime 15:45:41.895Z`, 4.1 s before the stamp); `P100_parafrost.out` is 33.1 s older and carries no in-log timestamp.`

### PR-4 — §3B, "The four jobs … all four agree to the second" — **APPLIED** (patch text correct; see `R23-1`, `R23-2`)

> `187: The six jobs that never wrote a `DONE` line can still be bracketed from **Kissat's own clock (last progress line) cross-checked against file mtime**, which is a copy time and runs 9–29 s later (P84 +10.5 s, P88 +11.6 s, P92 +8.9 s, P96 +17.3 s, p104_cpu +10.5 s, P100 +28.7 s);`
> `188: all six are mutually consistent, which is why the missing `DONE` lines (**D3**) are an accounting loss, not a`

```
$ python3  # derived_end = START + last Kissat clock; offset = mtime - derived_end
P84       derived_end 15:23:44.940  mtime 15:23:55.442  offset +10.502 s
P88       derived_end 15:23:50.180  mtime 15:24:01.821  offset +11.641 s
P92       derived_end 15:23:59.770  mtime 15:24:08.648  offset  +8.878 s
P96       derived_end 15:23:57.420  mtime 15:24:14.729  offset +17.309 s
p104_cpu  derived_end 15:24:37.210  mtime 15:24:47.693  offset +10.484 s
P100      derived_end 15:44:42.040  mtime 15:45:10.768  offset +28.729 s
```

All six offsets reproduce to the hundredth of a second, and the six job ids / last clocks are the six
`tail -1` rows of the six `*_kissat.out` files. The retracted count word is gone (`grep -c 'the four jobs'` → `0`)
and so is `all four agree` (`grep -c` → `0`). **The patch text is right — but the six bullets 4 lines below it
still say the opposite; see `R23-1`.**

### PR-5 — §1 file-inventory row, `gen_<P>.log` sizes — **APPLIED**

> `54: | `sat-logs/gen_<P>.log` | 48–50 each | 9 files | CNF generation header (`vars / clauses / xors / W-vars`) |`

```
$ stat -c '%s %n' sat-logs/gen_*.log | sort -n
48 sat-logs/gen_50.log
48 sat-logs/gen_62.log
48 sat-logs/gen_64.log
48 sat-logs/gen_70.log
48 sat-logs/gen_74.log
49 sat-logs/gen_88.log
49 sat-logs/gen_92.log
49 sat-logs/gen_96.log
50 sat-logs/gen_100.log
$ ls sat-logs/gen_*.log | wc -l
9
```

Range is `48–50`, 9 files ✓. The 51-byte file in the tree is `sat-logs/P96_parafrost.out`, not a `gen` log ✓
(`find sat-logs -type f -size -60c` lists it). Retracted string `48–51` → `0` hits.

### PR-6 — §6 D8, histogram percentages — **APPLIED**

> `393: 248607 → 248607`). This is *consistent* with the archived histograms — at every stage 1.26 %–11.24 % of pairs are`
> `394: below 5,000 steps and 94.22 %–99.29 % are below 20,000, so the median genuinely sits inside the very dense`

```
$ python3  # cumulative over the disjoint buckets (<1000+<2000+<5000) and (+<10000+<20000)
states=   8,923,200  <5000= 1,002,655 ( 11.24%)  <20000=  8,407,378 ( 94.22%)  [5k,10k)= 62.74%  sumhist=8,923,200 ok=True
states=  52,025,100  <5000= 2,537,392 (  4.88%)  <20000= 50,631,123 ( 97.32%)  [5k,10k)= 82.88%  sumhist=52,025,100 ok=True
states= 138,453,120  <5000= 4,192,472 (  3.03%)  <20000=136,124,820 ( 98.32%)  [5k,10k)= 89.23%  sumhist=138,453,120 ok=True
states= 335,936,160  <5000= 6,577,432 (  1.96%)  <20000=332,262,260 ( 98.91%)  [5k,10k)= 92.98%  sumhist=335,936,160 ok=True
states= 816,100,200  <5000=10,298,792 (  1.26%)  <20000=810,326,700 ( 99.29%)  [5k,10k)= 95.46%  sumhist=816,100,200 ok=True
```

Endpoints `1.26` / `11.24` and `94.22` / `99.29` are exact ✓, and the untouched bracket masses
`62.7 / 82.9 / 89.2 / 93.0 / 95.5` remain correct (`62.74 / 82.88 / 89.23 / 92.98 / 95.46`) ✓. Retracted
string `96.7 %` → 0 hits. Minor wording nit: "at every stage 1.26 %–11.24 %" reads as if every stage spans
that range; only R=32 is 11.24 % and only R=100 is 1.26 %. Round 20's required text had the same wording.

### PR-7 — §6 D7, the five `sha1` digests — **APPLIED**

> `382: `sha1` of the 50-row top-`T_entry` block, hashed over the `rank … class` header line + the 50 data rows + trailing newline: `R=32 → d797f401c38d`, `R=50 → e7f7238f49ae`, `R=64 → f5630ee83f47`, `R=80 → 4a1c3ac0bab5`, `R=100 → 4a1c3ac0bab5`. `R = 100` enumerates`

```
$ python3  # header line + 50 rows + '\n', per block
header lines at 1-based: [30, 113, 196, 279, 362]
line 30: d797f401c38d  rows=50
line 113: e7f7238f49ae  rows=50
line 196: f5630ee83f47  rows=50
line 279: 4a1c3ac0bab5  rows=50
line 362: 4a1c3ac0bab5  rows=50
```

All five digests re-hashed directly from `sweep_results.log` and **identical to the published strings**, in
order. The four retracted digests (`c5e06dd647ba`, `5b617c70c44e`, `f73956fbc45d`, `b88f81b4a4db`) → 0 hits
each. The `R=80 ≡ R=100` conclusion is confirmed twice over: identical digest, and set-equality of the 50
`(cell1,cell2)` pairs.

### PR-8 — §3B, `P100` CPU "3 s before the stamp" — **APPLIED**

> `196: * `P100` CPU: 15:32:23 + 87,139.04 s = 15:44:42Z ≈ mtime 15:45Z (still running at shutdown, 64 s before the stamp).`

`15:45:46.000 − 15:44:42.040 = 63.960 s` → `64 s` ✓. Against the stamp `mtime` the figure is `64.551 s`; the
sentence names one clock ("the stamp" = `15:45:46Z`) and uses it consistently, which is the fix round 20's
`R20-E1` asked for. Retracted phrase `3 s before the stamp` → 0 hits.

### PR-9 — §6 D3 heading, "Five `DONE` lines are missing" — **APPLIED-BUT-WRONG**

> `353: ### D3 — Eight `DONE` lines are missing (six Kissat + two ParaFROST GPU) although the solves clearly ran to completion of their budget`

```
$ grep -c 'START ' sat_results.log; grep -c 'DONE ' sat_results.log
21
13
$ grep -o 'START [^(]*' sat_results.log | sed 's/ *$//' | tail -8
START P92 ... START P50 ... START P62 ... START P64 ... START P70 ... START P74
START P100_parafrost_gpu
START P96_parafrost_gpu
$ grep -o 'DONE [^(]*' sat_results.log | sed 's/ *$//' | wc -l
13
```

`21 − 13 = 8` ✓ and the parenthetical "(six Kissat + two ParaFROST GPU)" is exactly the right decomposition ✓.
Retracted `Five `DONE`` → 0 hits. **But the retained tail clause is false.** The heading still claims all eight
"solves clearly ran to completion of their budget", while `P96_parafrost_gpu` never read a CNF at all:

```
$ cat -A sat-logs/P96_parafrost.out
WARNING - cannot map to cores/SM due to unknown SM$
$ stat -c '%s' sat-logs/P96_parafrost.out
51
```

and the same document says so twice —

> `283: * **Bounded-box periods `84, 88, 92, 96, 100`**: no verdict. `P = 96`'s GPU path is **untested, not failed**`
> `432: **untested** and `P = 100` on GPU is **unfinished** — two different facts that any summary must keep apart.`

so `D3`'s heading now contradicts `D13`'s body and `§4.3` inside the same file. Round 20's required text
stopped at the parenthetical; the Lead kept the old tail.

**Required text (v2):** `### D3 — Eight `DONE` lines are missing (six Kissat + two ParaFROST GPU; the six Kissat solves ran to completion of their budget, `P96` GPU never started and `P100` GPU was still searching)`

### PR-10 — §6 D11, the ParaFROST lead times — **APPLIED**

> `416: launched at 15:18:48 / 15:19:48 — 81 s and 21 s *before* the GPU campaign start. Each individual `elapsed``

`15:20:09 − 15:18:48 = 81 s` ✓, `15:20:09 − 15:19:48 = 21 s` ✓ (`sweep_results.log:1`, `sat_results.log:44,46`).
The old `85 s` reading appears nowhere (`grep -n '85 s\|81 s' SUMMARY.md` returns only lines `119`, `181` —
`49.781 s` and `281 s` — plus `416` itself).

### PR-11 — §6 D7, the coordinate bound — **APPLIED**

> `385: and not a contradiction: every one of the 50 rows has `|coord| ≤ 70`, so all extremes are inner`

```
$ python3  # max |coord| over the 50 rows of each block, and rows with any |coord| > 64
R=32: max|coord|=32 at rank 14 (32,-4);  rows>64: 0
R=50: max|coord|=50 at rank 46 (22,50);  rows>64: 0
R=64: max|coord|=64 at rank 13 (-22,64); rows>64: 0
R=80: max|coord|=70 at rank 50 (-28,70); rows>64: 7
R=100: max|coord|=70 at rank 50 (-28,70); rows>64: 7
```

`70` ✓ (`best` bound is `≤ 70`, attained at rank 50 = `(16,8)–(-28,70)`; 7 rows exceed 64, matching round 20's
`OT-11`). Retracted `coord| ≤ 62` → 0 hits.

### PR-12 — §6 D7, the `R=64 → R=80` top-50 churn — **APPLIED-BUT-WRONG**

> `386: configurations, and the `R=64 → R=80` step did add exactly 2 pairs to the `>= 200000` bucket (18 → 20), and it also replaced 7 of the 50 top rows (new entries 213,950 / 210,664 / 196,502 / 187,945 / 176,967 / 175,678 / 174,631 at ranks 8, 9, 25, 33, 47, 49, 50), though neither of the two new pairs entered the top 50. **But it must be flagged**, because a reader could otherwise quote`

```
$ python3  # set difference of the 50 (cell1,cell2) pairs, R=64 block (header :196) vs R=80 block (header :279)
NEW in R=80 vs R=64 top50: 7
   rank  8 T=213950
   rank  9 T=210664
   rank 25 T=196502
   rank 33 T=187945
   rank 47 T=176967
   rank 49 T=175678
   rank 50 T=174631
GONE: 7   (ranks 44,45,46,47,48,49,50; T = 174415/174085/173650/173508/173445/173344/172757)
new with T>=200000: 2
R=80 rank8,9: 213950 210664
```

The added 7-row list is **exactly right**, in the right order, at the right ranks. So is `18 → 20`
(`T_entry histogram` `>=200000` = `4 / 9 / 18 / 20 / 20` across R=32/50/64/80/100) ✓.

**WRONG: the retained clause `though neither of the two new pairs entered the top 50`.** The two pairs newly
added to the `>= 200000` bucket *are* `213,950` and `210,664`, and the list immediately preceding them places
those two at **ranks 8 and 9** — i.e. both entered the top 50, and both are the two highest new entries of the
whole step. The sentence therefore contradicts itself within one clause. This is the very claim round 20's
`PR-12` required text dropped; the Lead appended the fix but kept the retraction target.

Consequently the paragraph's closing generalisation is also now false:

> `387: `R = 100` as having discovered new extremal entry delays. **It did not.** All extremal `T_entry` values in`
> `388: this archive are already present at `R = 64`.`

`213,950` and `210,664` are `R=80`-new and are the 8th- and 9th-largest entry delays in the archive — they are
not present at `R=64` (R=64's top 50 stops at `172,757`, and its `>=200000` set is 18, not 20). Only the
*maximum* (`248,607`) is `R=64`-old.

**Required text (v3):** `did add exactly 2 pairs to the `>= 200000` bucket (18 → 20), and it also replaced 7 of the 50 top rows (new entries 213,950 / 210,664 / 196,502 / 187,945 / 176,967 / 175,678 / 174,631 at ranks 8, 9, 25, 33, 47, 49, 50) — of which the top two are themselves the two new `>= 200000` pairs, so those two did enter the top 50. No entry delay above `213,950` …` *(and, at `:388`, replace `All extremal `T_entry` values … are already present at `R = 64`` with `The maximum `T_entry` (248,607) is already present at `R = 64`; the 8th- and 9th-largest (213,950, 210,664) first appear at `R = 80``.)*

### PR-13 — §2A CNF table, `P = 80` / `P = 84` rows — **APPLIED**

> `98: | 80 | 960,578 | 3,873,279 | — | — | **`gen_80.log` absent** (**D5**); size from `P80_kissat.out:18` (**PR-13**) |`
> `99: | 84 | 1,059,424 | 4,268,673 | — | — | **`gen_84.log` absent** (**D5**); size from `P84_kissat.out:18` (**PR-13**) |`

```
$ sed -n '18p;19p' sat-logs/P80_kissat.out
c parsed 'p cnf 960578 3873279' header
c closing input after reading 72029751 bytes (69 MB)
$ sed -n '18p;19p' sat-logs/P84_kissat.out
c parsed 'p cnf 1059424 4268673' header
c closing input after reading 79883076 bytes (76 MB)
```

Both pairs exact ✓, both on line 18 ✓, and both byte-reads (`72,029,751` / `79,883,076`) are unquoted in the
table because `SUMMARY.md` does not need them. Retracted string `**unverified** | **unverified** |` for these
two rows → 0 hits (only the `P = 104` row, `:100`, is still `unverified`, and that is correct — see `D12`).

### PR-14 — §6 D5, `P = 84`'s clock — **APPLIED**

> `370: marked `unverified` in §2A). The `P = 84` CNF, which was launched and ran 85,881.94 s, is likewise unsized.`

`tail -1 sat-logs/P84_kissat.out` → `c - 85881.94 324 23 0 3748 6453125 3 152…` ✓. The `85,887.18 s` reading is
`P88_kissat.out` (`tail -1` → `c u 85887.18 …`) and now appears only in its own bullet, `:192` ✓.

### PR-15 — §6 D12 parenthetical, the `p104` header identity — **APPLIED**

> `426: of the same name on `192.168.1.14` — quote that only with the host caveat, never as a Daytona number; note also that the Daytona run parsed the identical header (`p104_cpu_kissat.out:18` = `p cnf 1626254 6533981`, `p104_parafrost.out:23` = `Found header 1626254 6533981`), so identity with the `.14` instance is header-level, not file-level.)`

```
$ sed -n '18p' sat-logs/p104_cpu_kissat.out
c parsed 'p cnf 1626254 6533981' header
$ sed -n '23p' sat-logs/p104_parafrost.out
c  Found header 1626254 6533981
```

Both quotes accurate (the ParaFROST line carries a two-space `c  ` prefix, which the summary strips
harmlessly), both line numbers correct ✓. The host caveat was preserved rather than replaced ✓.

> **NEW, adjacent (not one of the 17).** `p104` exhibits the *same* header/parser gap that `D6` documents for
> `P = 100`, with a different size: `sat-logs/p104_parafrost.out:24` →
> `c  Read 1626254 Variables, 6529949 Clauses, and 16365705 Literals in 0.94 seconds`, i.e.
> `6,533,981 − 6,529,949 = 4,032` clauses fewer (vs `998` at `P = 100`). `D6` calls the effect
> "unresolved" and possibly duplicate/tautological elimination; a second independent instance with a
> different magnitude strengthens the elimination reading and is worth one sentence in `D6`.

### PR-16 — §6 D10, the `CAMPAIGN_STATE.md` citation — **APPLIED**

> `406: `research/CAMPAIGN_STATE.md` (the sentence beginning `- **Daytona (RTX 5090 + 16 EPYC vCPUs + 128 GiB RAM)**`; **cite it by text, never by line number** — that sentence read `:188` → `:278` → `:539` → `:555` across rounds 19–20) describes Daytona as "RTX 5090 + **16 EPYC vCPUs + 128 GiB RAM**"; the`

```
$ grep -n 'CAMPAIGN_STATE' SUMMARY.md
406:... (as above, by sentence, with the standing rule inline)
472:Standing rule added: **cite `CAMPAIGN_STATE.md` by sentence, never by line number** — it is an append-only log that
$ wc -l research/CAMPAIGN_STATE.md
4078 research/CAMPAIGN_STATE.md
```

The citation is now **by quoted sentence**, with the standing rule stated at both the citation site and in the
patch record ✓. The four historical line numbers survive only as an explicit *drift narrative*
("that sentence read `:188` → `:278` → `:539` → `:555` across rounds 19–20"), not as an evidence pointer.
The drift is real and continuing: the file has grown from 3,416 to **4,078 lines** since round 20, so none of
those four numbers locates the sentence any more. **This file therefore quotes it only by sentence and prints
no line number for it.**

### PR-17 — CaDiCaL identity — **NOT APPLIED (2nd of 2 sites)**

> `43: | CPU SAT solvers | **Kissat** (2021–2024, Armin Biere) and **CaDiCaL** (version/build/commit **NOT IN ARCHIVE**; `P64`/`P74` therefore rest on a solver identified only by name) | `sat-logs/P*_kissat.out` banners only — `P64_cadical.out` / `P74_cadical.out` are **one line each** (`s UNSATISFIABLE`) and carry no banner, no version, no timing |`

Site 1 (`:43`, the §1 table row) is **APPLIED and correct**:

```
$ sat-logs stat: P64_cadical.out = 16 B / 1 line ; P74_cadical.out = 16 B / 1 line
$ grep -rn -i 'cadical' . | grep -v 'CROSSCHECK\|SUMMARY'
sat-logs/P_cadical.out:1:cadical: error: DIMACS input file '/root/sat/sweepL_.cnf' does not exist
sat_results.log:24,28,32,36,40  [SCHED] Launched CPU race (Kissat+CaDiCaL) for P=50/62/64/70/74
sat_results.log:34,47            DONE P64/P74 winner=cadical result=s UNSATISFIABLE
```

No banner, no version string, no build date, no commit hash exists anywhere in the archive ✓ — the only
`cadical` tokens are the error line and scheduler prose.

Site 2 — the trust-base bullet round 20 targeted — is **unchanged**:

> `289: * **Axiom status of any claim**: the SAT encoding is a trusted translation from the ant rule to CNF, and no`
> `290:   UNSAT proof object (LRAT/LPR) was retained for any of the six UNSAT verdicts. These rows are `\SAT` in the`
> `291:   preprint's notation, not `\LR` and not `\K`.`

There is no mention of CaDiCaL's unrecorded identity in `:289–291`, and `grep -n 'version/build/commit'
SUMMARY.md` returns only `:43`. So the trust-base paragraph still omits the fact that **2 of the 6 UNSAT verdicts
(`P = 64`, `P = 74`) rest on a solver identified only by name** — which is precisely the trust-base-relevant
half of the correction.

**Required text (v2) — append to `:291`:** `Two of the six UNSAT verdicts (`P = 64`, `P = 74`) rest on CaDiCaL, whose version, build date and commit are **not in the archive**; only its 16-byte `s UNSATISFIABLE` line survives.`

---

## 3. Tally, and the data the task singled out

### 3.1 APPLIED / NOT APPLIED

| patch | item | verdict |
| :--- | :--- | :--- |
| PR-1 | `:449` 15 min → 22.27 min | **APPLIED** |
| PR-2 | `:24` mtime window / two copy batches | **APPLIED** |
| PR-3 | `:25–26` "nothing running" → two live jobs, newest artifact | **APPLIED-BUT-WRONG** (`33.7 s` vs own banner's `33.13 s`) |
| PR-4 | `:187–188` four jobs/to the second → six jobs/+9…29 s | **APPLIED** (patch correct; bullets left behind, `R23-1`) |
| PR-5 | `:54` 48–51 → 48–50 | **APPLIED** |
| PR-6 | `:393–394` histogram percentages | **APPLIED** |
| PR-7 | `:382` five `sha1` digests | **APPLIED** |
| PR-8 | `:196` 3 s → 64 s | **APPLIED** |
| PR-9 | `:353` Five → Eight `DONE` lines | **APPLIED-BUT-WRONG** (retained "ran to completion" tail false for `P96` GPU) |
| PR-10 | `:416` 85 s → 81 s | **APPLIED** |
| PR-11 | `:385` ≤ 62 → ≤ 70 | **APPLIED** |
| PR-12 | `:386` 7-row churn list | **APPLIED-BUT-WRONG** (retained "neither … entered the top 50" is false and self-refuting) |
| PR-13 | `:98–99` `P80`/`P84` CNF sizes | **APPLIED** |
| PR-14 | `:370` `P84` 85,881.94 s | **APPLIED** |
| PR-15 | `:426` `p104` header identity | **APPLIED** |
| PR-16 | `:406` `CAMPAIGN_STATE` by sentence | **APPLIED** |
| PR-17 | `:43` + `:289–291` CaDiCaL identity | **NOT APPLIED** (site 1 done, site 2 missing) |

**13 APPLIED · 3 APPLIED-BUT-WRONG · 1 NOT APPLIED = 17.**
Round 20's PATCH RECORD claims "Nineteen prose corrections (PR-1 … PR-17, two of which are two-part)"; the
item count is right (17 + the two second parts = 19 spans), but **one of the 19 spans is missing** (`:289–291`)
and **three of the 19 are self-contradictory on arrival**.

### 3.2 The five `sha1` digests, re-hashed directly

```
$ python3 -c "hashlib.sha1(header + 50 rows + b'\n')"  # per block of sweep_results.log
R=32  : d797f401c38d      (block header :30)
R=50  : e7f7238f49ae      (block header :113)
R=64  : f5630ee83f47      (block header :196)
R=80  : 4a1c3ac0bab5      (block header :279)
R=100 : 4a1c3ac0bab5      (block header :362)
```

All five match `SUMMARY.md:382` character for character. `R=80 ≡ R=100` confirmed independently by set equality
of the 50 `(cell1,cell2)` pairs (0 differences), so the digest identity is not a hash coincidence.

### 3.3 The four CNF sizes, re-verified

| instance | header | evidence | match |
| :--- | :--- | :--- | :-: |
| `P = 80` | `960,578` vars / `3,873,279` clauses | `sat-logs/P80_kissat.out:18` `c parsed 'p cnf 960578 3873279' header` | ✓ `SUMMARY.md:98` |
| `P = 84` | `1,059,424` / `4,268,673` | `sat-logs/P84_kissat.out:18` `c parsed 'p cnf 1059424 4268673' header` | ✓ `SUMMARY.md:99` |
| `P = 100` | `1,503,208` / `6,042,409` | `sat-logs/gen_100.log` = `vars 1503208 clauses 6042409 xors 0 W-vars 1..100`; `P100_kissat.out:18`; `P100_parafrost.out:23` `Found header 1503208 6042409` | ✓ `SUMMARY.md:97` |
| `P = 104` | `1,626,254` / `6,533,981` | `sat-logs/p104_cpu_kissat.out:18` `c parsed 'p cnf 1626254 6533981' header`; `p104_parafrost.out:23` `Found header 1626254 6533981` | ✓ `SUMMARY.md:100` (still `unverified` in the table, correctly, because no `gen_104` log exists) |

Consistency of the four (`vars/P²`, recomputed): `960578/80² = 150.090`, `1059424/84² = 150.146`,
`1503208/100² = 150.321`, `1626254/104² = 150.356`. The nine `gen`-logged instances give
`149.403 (P=50) / 149.757 / 149.803 / 149.926 / 149.997 / 150.195 / 150.241 / 150.282 / 150.321 (P=100)`,
i.e. a band of `149.403 … 150.321` — so the four recovered rows sit at or just above the top of the generated
band (P=104 at `150.356` is the largest coefficient in the archive), which is the expected `` --plain ``
expansion of `P` XOR constraints of length `Θ(P)`. All thirteen rows are homogeneous; the two `P80`/`P84` rows
are not transcription artefacts.

---

## 4. Job ledger, signals and truncation — re-verified from scratch

### 4.1 `START` vs `DONE`

```
$ grep -c 'START ' sat_results.log        → 21
$ grep -c 'DONE '  sat_results.log        → 13
$ wc -l sat_results.log                   → 47
$ grep -c 'START' sat-logs/*.out | grep -v ':0'   → (empty)
$ grep -c 'DONE'  sat-logs/*.out | grep -v ':0'   → (empty)
```

`START`/`DONE` live **only** in `sat_results.log` — no solver transcript contains either token, so the ledger
is a single-file artifact and cannot be double-counted. 21 − 13 = **8**.

### 4.2 The exact 8 jobs with no `DONE`

```
$ comm  (21 START ids − 13 DONE ids, first occurrence order)
p104_cpu
P84
P88
P92
P96
P100
P100_parafrost_gpu
P96_parafrost_gpu
```

`p104_cpu` (`sat_results.log:7`), `P84` (`:16`), `P88` (`:17`), `P92` (`:20`), `P96` (`:19`), `P100` (`:18`),
`P100_parafrost_gpu` (`:44`), `P96_parafrost_gpu` (`:46`) — **six Kissat + two ParaFROST GPU**, exactly as
`SUMMARY.md:353` now states.

### 4.3 Do any of the 8 carry `exit` / `raising signal` / `s` / `UNKNOWN`? — **No, 8/8 clean**

```
$ for f in p104_cpu_kissat P84_kissat P88_kissat P92_kissat P96_kissat P100_kissat P100_parafrost P96_parafrost; do
    printf '%-18s s-lines=%s exit=%s sig=%s UNKN=%s bytes=%s\n' $f ...; done
p104_cpu_kissat    s-lines=0 exit=0 sig=0 UNKN=0 bytes=730123
P84_kissat         s-lines=0 exit=0 sig=0 UNKN=0 bytes=859636
P88_kissat         s-lines=0 exit=0 sig=0 UNKN=0 bytes=791937
P92_kissat         s-lines=0 exit=0 sig=0 UNKN=0 bytes=776685
P96_kissat         s-lines=0 exit=0 sig=0 UNKN=0 bytes=715768
P100_kissat        s-lines=0 exit=0 sig=0 UNKN=0 bytes=641749
P100_parafrost     s-lines=0 exit=0 sig=0 UNKN=0 bytes=4147
P96_parafrost      s-lines=0 exit=0 sig=0 UNKN=0 bytes=51
```

Zero terminal markers of any kind in all eight. The whole archive's marker census, for contrast:

```
$ grep -En '^(c exit|c raising signal|s |c UNKNOWN|c INTERRUPTED)' sat-logs/*.out
p104_parafrost.out:1210:c INTERRUPTED
p104_parafrost.out:1213:s UNKNOWN
P50_cadical.out:1:c UNKNOWN      P62_cadical.out:1:c UNKNOWN
P70_cadical.out:1:c UNKNOWN      P80_cadical.out:1:c UNKNOWN
P50_kissat.out:1052:s UNSATISFIABLE   P50_kissat.out:1109:c exit 20
P62_kissat.out:1598:s UNSATISFIABLE   P62_kissat.out:1655:c exit 20
P64_cadical.out:1:s UNSATISFIABLE     P64_kissat.out:3917:c raising signal 15 (SIGTERM)
P70_kissat.out:2066:s UNSATISFIABLE   P70_kissat.out:2123:c exit 20
P74_cadical.out:1:s UNSATISFIABLE     P74_kissat.out:2470:c raising signal 15 (SIGTERM)
P80_kissat.out:10389:s UNSATISFIABLE  P80_kissat.out:10445:c exit 20
$ grep -H '^s ' sat-logs/*.out | wc -l
7
```

`c exit 20` ×4 ✓, `s UNSATISFIABLE` ×6 ✓, `s UNKNOWN` ×1 ✓, `c UNKNOWN` ×4 ✓, `c INTERRUPTED` ×1 ✓, and the
`grep -H '^s '` total of **7** confirms `SUMMARY.md` §4.2's "exactly 7 lines: 6 × UNSAT, 1 × UNKNOWN".

### 4.4 The 2 `SIGTERM` jobs

```
$ grep -En 'c raising signal' sat-logs/*.out
sat-logs/P64_kissat.out:3917:c raising signal 15 (SIGTERM)
sat-logs/P74_kissat.out:2470:c raising signal 15 (SIGTERM)
```

Exactly 2 ✓. Both are race **losers** won by CaDiCaL, and both **do** have a scheduler `DONE`
(`sat_results.log:34` `DONE P64 winner=cadical`, `:47` `DONE P74 winner=cadical`) — the opposite of the eight
missing-`DONE` cases, as round 20 said. No third `SIGTERM` exists.

### 4.5 `P100_parafrost.out` — still truncated

```
$ stat -c '%s bytes' sat-logs/P100_parafrost.out
4147 bytes
$ wc -l sat-logs/P100_parafrost.out
42
$ tail -c 1 sat-logs/P100_parafrost.out | xxd
00000000: 20                                        .        ← space, no final newline
$ tail -1 sat-logs/P100_parafrost.out
c    1435002   5817408   15337910       3655      343
```

**UNCHANGED: yes, still truncated.** 4,147 B / 42 complete lines / a 43rd line that stops after the `Restarts`
column (`343`) plus four trailing spaces, with `0x20` as the final byte and no newline. One precision note
against round 20's phrasing "truncated **mid-number**": the cut is *at a column boundary plus trailing
whitespace*, not in the middle of a digit — the writer died inside the row, not inside a token. That is still
positive kill evidence, and it still makes `grep -c '^s '` = 0 meaningless as a verdict (the file never reached
a status line).

---

## 5. Discrepancies found in this round

Every row is reproducible with the commands in §2–§4. `R23-1 … R23-6` are *consequences of the patches
themselves* — the patched line is right and its neighbours were not updated. This section is the actionable
output of the round.

| # | severity | where | statement, verbatim | why it is wrong | fixed by |
| -: | :--- | :--- | :--- | :--- | :--- |
| **R23-1** | **HIGH** | `SUMMARY.md:191–195` vs `:187` | `* `P84`: 15:32:23 + 85,881.94 s = 15:23:45Z ≈ mtime 15:23:44Z.` … `* `P92`: … = 15:24:00Z ≈ mtime 15:23:5xZ.` | The patched line `:187` now says mtime "runs 9–29 s later"; these bullets still assert mtime ≈ derived end (0 s). Measured: `P84` mtime `15:23:55.442` (**+10.502 s**, and the quoted `15:23:44` is actually `P80_cadical.out`'s mtime), `P88` `15:24:01.821` (**+11.641 s**, quoted `15:23:48`), `P92` `15:24:08.648` (**+8.878 s**, quoted `15:23:5xZ` — flatly wrong, the minute is `24`). `P96`/`p104_cpu`/`P100` bullets are only minute-rounded and survive. | replace the three mtime halves exactly as `:187` does; drop `all six are mutually consistent` (`:188`) which re-asserts the retracted equality |
| **R23-2** | **HIGH** | `SUMMARY.md:355` | `files contain 85,882–87,139 s of logged search and mtimes that agree with those clocks to the second (§3B).` | Self-refuting citation: `§3B` now says the opposite (`+8.9 … +28.7 s`). A reader following the pointer is sent to the sentence that contradicts this one. | `… and mtimes that run 9–29 s later (§3B), which is a copy-time offset, not an agreement` |
| **R23-3** | MED | `SUMMARY.md:26` vs `:11` | `P100_parafrost.out` is 33.7 s older | `33.720 s` is measured against the stamp **mtime** `15:45:46.591Z`; against the stamp the sentence names (`15:45:46Z`) it is `33.129 s`. The document's own banner (`:11`) already prints `33.13 s`. Mixing clocks in one parenthetical that also says `4.1 s`. | `33.1 s older` |
| **R23-4** | **HIGH** | `SUMMARY.md:353` | `… although the solves clearly ran to completion of their budget` | False for `P96_parafrost_gpu`: `sat-logs/P96_parafrost.out` is 51 B, one line, `WARNING - cannot map to cores/SM due to unknown SM` — the solver never read a CNF. Contradicts `:283` ("**untested, not failed**") and `:432` ("**untested** … **unfinished**"). | delete the tail, or scope it to the six Kissat jobs (see §2/PR-9) |
| **R23-5** | **HIGH** | `SUMMARY.md:386` and `:387–388` | `… though neither of the two new pairs entered the top 50.` | The two pairs newly added to `>= 200000` **are** `213,950` and `210,664`, and the same sentence places them at **ranks 8 and 9**. Both entered the top 50; they are the two highest new entries. The follow-on `All extremal `T_entry` values in this archive are already present at `R = 64`` is therefore also false: `213,950` / `210,664` first appear at `R = 80`, and R=64's top 50 stops at `172,757`. | see §2/PR-12 required text (v3) |
| **R23-6** | **HIGH** | `SUMMARY.md:289–291` | `* **Axiom status of any claim**: … not `\LR` and not `\K`.` | PR-17 site 2 never applied: the trust-base bullet still omits that 2 of 6 UNSAT verdicts (`P = 64`, `P = 74`) rest on CaDiCaL, whose version/build/commit is absent from the archive. | append the sentence in §2/PR-17 |
| **R23-7** | LOW | `SUMMARY.md:11` vs `§6` | banner: `read the 8 DIFFER entries (D-1…D-8)`; body: `D1 … D14` | Two numbering families (`D-n` = crosscheck items, `Dn` = in-document discrepancies) with the same letter, both used for warnings: banner "**D-3** the '5 s before stamp' artifact…" vs body "**D3** — Eight `DONE` lines…", banner "D-6 coordinate bound" vs body "D6 … 998 clauses". The hyphen is the only discriminator. | prefix the banner series `X-1 … X-8`, or say "crosscheck item" |
| **R23-8** | LOW | `SUMMARY.md:51` | `**Archived files (38 in `sat-logs/`, 4 at top level):**` | Still right for *archive artifacts* (`38 + 4`), but the directory now holds **11** entries — the four artifacts plus `SUMMARY.md` and six cross-check reports (this one included). A literal reader of "4 at top level" will be confused. | `38 in `sat-logs/`, 4 at top level (the cross-check reports and this summary are not archive artifacts)` |
| **R23-9** | LOW | `§6 D6` | `**998 fewer**` … `cannot be re-checked here` | NEW: the same parser-vs-header gap exists on `p104` with a different size — `sat-logs/p104_parafrost.out:24` `Read 1626254 Variables, 6529949 Clauses` vs header `6,533,981` → **4,032 fewer**. A second instance with a different magnitude is evidence for the elimination reading and belongs in D6. | add one clause to D6 |
| **R23-10** | LOW | `SUMMARY.md:175` | `### 3B. Timings re-derivation (all seven `DONE` elapsed values recompute exactly)` | "all seven" is right for the seven *non-junk* rows of the table below it, but the log has **13** `DONE` lines (6 junk + 7 real). "All" invites the wrong denominator; the six junk `elapsed=2s` also recompute exactly, so the cleaner statement is 13/13. | `all thirteen `DONE` elapsed values (six junk + seven real) recompute exactly` |

**Not discrepancies** — checked and clean, recorded so the absence is auditable: `:449` (PR-1), `:24` (PR-2),
`:54` (PR-5), `:98–99` (PR-13), `:187–188` (PR-4's own text), `:196` (PR-8), `:370` (PR-14), `:382` (PR-7),
`:385` (PR-11), `:393–394` (PR-6), `:406` (PR-16), `:416` (PR-10), `:426` (PR-15), `:43` (PR-17 site 1).
Also clean: the shutdown block (`:20–22`), `155 s` / `63 s` (`15:43:11→15:45:46`, `15:44:43→15:45:46`), the
stamp (`21 B`, `2026-12-08T15:45:46Z\n`, `xxd`-verified, mtime `15:45:46.591`), the `>= 200000` bucket
`4 / 9 / 18 / 20 / 20`, `max T_entry 248607`, the six zero-byte CaDiCaL twins mapping 1-to-1 onto the six
Kissat no-`DONE` jobs, and the canonical 104-word being identical in all five blocks.

---

## 6. The six remaining open non-mathematical items — all **UNCHANGED**

| # | item | command | output | verdict |
| -: | :--- | :--- | :--- | :--- |
| 1 | **`D-9` host CPU/RAM** | `grep -rn 'nproc\|cpu\.max\|memory\.max\|cgroup\|MemTotal\|/proc/cpuinfo' .` (archive, excluding reports) | **0 hits** | **UNCHANGED / NOT IN ARCHIVE.** The only resource evidence is ParaFROST's banner — `Available CPU: AMD EPYC 9654 96-Core Processor` (`P100_parafrost.out:13`) and `Available system memory: 253 GB` (`P100_parafrost.out:14`) — plus `target_cpu=14` (`sat_results.log:21`). `/proc/meminfo` is not namespaced and the CPU string is a vendor model, so neither measures the container. No `nproc`, no cgroup v2 quota, no Daytona spec record. |
| 2 | **the ≈`15:24Z` cluster cause** | `grep -rln 'dmesg\|journalctl\|OOM\|oom-kill\|SIGKILL\|kill -9\|launcher' .` ; `tail -1 sat_results.log` | no file matches; last event `[2026-12-08 15:23:34] DONE P74 winner=cadical elapsed=3467s` | **UNCHANGED / NOT IN ARCHIVE.** `sat_results.log` records **no event at all** between `15:23:34` (`:47`, EOF) and its own copy time `15:44:42` — the cluster (six Kissat clocks stopping `15:23:44.94 … 15:24:37.21`, six zero-byte CaDiCaL twins, `P100` CPU surviving to `15:44:42.04`) is visible only as *file shapes*, never as an event. No launcher script, no `dmesg`, no OOM line. Cause still unknown; needs the host's journal. |
| 3 | **per-pair `T_entry`** (pins `median = 9977`) | `grep -c '^rank    T_entry' sweep_results.log` ; `find . -name '*pairs*' -o -name '*T_entry*'` ; archive file count | `5` blocks; `0` files; `42` archive files total | **UNCHANGED / NOT IN ARCHIVE.** Only aggregate lines (`:24, :107, :190, :273, :356`) and the five 50-row top lists exist. `median = 9977` remains pinned only to the `[5000,10000)` bucket, 5/5. Unchanged since round 20's `OT-8`. |
| 4 | **CaDiCaL version** | `grep -rn -i 'cadical' .` (archive, excluding reports) | `P_cadical.out:1` error line; 5 `[SCHED] Launched CPU race` lines; 2 `DONE … winner=cadical` lines | **UNCHANGED / NOT IN ARCHIVE.** No banner was ever written; `P64_cadical.out` and `P74_cadical.out` are 16 B each (`s UNSATISFIABLE\n`). Not re-attemptable from here. This is `R23-6`'s missing trust-base sentence. |
| 5 | **GPU-penalty magnitude** | `sed -n '28,29p' sat-logs/P100_parafrost.out` ; `grep -c 'Solver time' sat-logs/P100_parafrost.out` ; `grep -n 'Solver time' sat-logs/p104_parafrost.out` | header row `ORG / Conflicts / Restarts / Learnt / V(%) / C(%)`; `0`; `1229:c  Solver time : 85591.180 sec` | **UNCHANGED / NOT IN ARCHIVE.** The live search table still has **no time column**, and the only clock in ParaFROST's output is in the statistics block of the *completed* `p104` run, which the killed `P100` run never reached. No numeric bound on the sharing penalty is derivable; the one-sided statement (measured ≤ uncontended) stands, the magnitude does not. Unchanged since round 20 §4.3. |
| 6 | **`queued_P=29`** | `sed -n '21p' sat_results.log` ; `python3 -c "len(range(36,103,2))"` | `[2026-12-07 16:09:34] [SCHED] Scheduler started (target_cpu=14, queued_P=29)`; `34` | **UNCHANGED.** The arithmetic still does not close (29 + 6 already-launched = 35 vs 34 values in `seq 36 2 102`), and the cited `scratch-codex/sat_sweep.sh` is still `cryptominisat5`-based (`grep -rln 'cryptominisat5' scratch-codex/sat_sweep.sh` → match), so it cannot have produced this log. The real launcher is **NOT IN ARCHIVE**. `SUMMARY.md:350–351`'s "**Unresolved**; do not quote `queued_P=29` as 'the number of pending periods'" remains the correct guidance. |

Nothing in this section is a patch item, and nothing in it has changed since round 20.

---

## 7. What a round 24 patch list should contain

Ordered by severity. All are prose; none touches a count.

1. `SUMMARY.md:191–195` — replace the three wrong mtime halves (`P84`, `P88`, `P92`) with `+10.5 s`, `+11.6 s`,
   `+8.9 s`; drop `all six are mutually consistent` at `:188`. (`R23-1`)
2. `SUMMARY.md:355` — remove `to the second`; it now contradicts the sentence it cites. (`R23-2`)
3. `SUMMARY.md:353` — delete or scope the `although the solves clearly ran to completion of their budget` tail
   for `P96_parafrost_gpu`. (`R23-4`)
4. `SUMMARY.md:386`, `:387–388` — delete `though neither of the two new pairs entered the top 50`, and replace
   `All extremal `T_entry` values … are already present at `R = 64`` with a maximum-only statement. (`R23-5`)
5. `SUMMARY.md:289–291` — append the CaDiCaL trust-base sentence (PR-17 site 2). (`R23-6`)
6. `SUMMARY.md:26` — `33.7 s` → `33.1 s`, to agree with `:11`'s own `33.13 s`. (`R23-3`)
7. `SUMMARY.md:175` — `seven` → `thirteen` (six junk + seven real). (`R23-10`)
8. `SUMMARY.md:11` — rename the banner series `D-1 … D-8` → `X-1 … X-8` to stop colliding with `§6 D1 … D14`. (`R23-7`)
9. `SUMMARY.md:51` — note that the "4 at top level" count excludes the cross-check reports. (`R23-8`)
10. `SUMMARY.md` §6 D6 — add the `p104` instance: `4,032` fewer clauses, `p104_parafrost.out:24`. (`R23-9`)

None of the ten changes a single number of the form "how many states / steps / pairs / verdicts". They change
which clock a duration is measured against, which row a bound is attained at, and which sentence a footnote
points at.

---

## 8. Standing conclusion (unchanged, and independent of every item above)

The archive's mathematical payload is intact and was not touched by any patch, by this audit, or by any of the
ten residual items above:

* `816,100,200 = C(40,401, 2)` unordered pairs at radius ≤ 100, `100.000000 %` classified
  `standard 104-highway`, `timeouts = boundary hits = 0` at all five radii — an **enumeration output**, not a
  timing, so no clock dispute can move it.
* `8,719,929,573,884` steps in the top stage, `Σ = 14,486,870,880,757` cumulatively — also counts.
* Six `s UNSATISFIABLE`, zero `s SATISFIABLE`, one `s UNKNOWN` (`grep -H '^s '` → 7 lines, re-verified here).
* The five stage `states` are `C((2r+1)²,2)` exactly, `5/5`.

Every finding in this file is about **prose concerning clocks, sizes, digests, signals and cross-references**.
Contention, mtime offsets and a retained false clause cannot change a count.

**NO LEAN CLAIM DEPENDS ON ANYTHING IN THIS FILE.** No Lean file was read, no `lake` target was built, no
`#print axioms` output is involved, no `axiom`/`sorry` enters the trust base through this document, and
`SAT`-vs-`LR` trust accounting is unchanged: the six UNSAT verdicts remain `\SAT` rows with no retained
LRAT/LPR object, exactly as `SUMMARY.md:289–291` says.
