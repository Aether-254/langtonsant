# Daytona RTX 5090 archive — cross-check ROUND 21 (patch audit + 15-sample re-verification)

**Auditor**: research sub-agent (delegate F10), 2026-12-09. **Target**: `research/daytona-2026-12-08/SUMMARY.md`
(**473 lines, 33,937 B, mtime `2026-12-09 20:08:33.853 +0800`, `sha1 9b407f723c42565daf62ed1e5ed8e750b5834efa`**).
**Predecessor**: `DAYTONA_CROSSCHECK_ROUND20.md` (534 lines, 58 checks: 22 AGREE / 21 DIFFER / 3 UNREPRODUCIBLE / 12 NEW).
**Owned file**: this one only. Nothing else was written: no `.lean`, no `lake`, no `lean`, no edit to `SUMMARY.md`,
`sat_results.log`, `sweep_results.log`, `sat-logs/*`, `CAMPAIGN_STATE.md`, `bp140_slack_census.py` or
`BP140_SLACK_CENSUS_REPORT.md`. The archive is **FROZEN** — identical sha1s before and after this round
(`sat_results.log a4896f645d78daddf303ba19cb5208dcf08858bc`, `sweep_results.log 9d4b9cdaabe920b3235365a66fc5232e5e581ca5`,
`SUMMARY.md 9b407f723c…`), so every number below is reproducible from bytes still on disk.

**This round does not restate round 20.** It does exactly two things: (A) audit whether the 19 corrections the Lead
claims to have applied in `SUMMARY.md` really are there, and (B) re-derive a 15-claim load-bearing sample from raw bytes.

**Verdict: 19 of 19 claimed corrections ARE present — 0 absent, no P1 finding.** Of the 15 sampled load-bearing
claims, **15 AGREE, 0 DIFFER, 0 UNREPRODUCIBLE**. Three *new cosmetic* defects were introduced by the patching itself
(§1.3, P3 severity, no number affected), and one round-20 item remains permanently unreproducible (§2.E2).

---

## 1. Part A-1 — do the 19 claimed corrections exist in `SUMMARY.md`?

Provenance: the file's own `## PATCH RECORD — 2026-12-09 round 20 (Lead)` block at `SUMMARY.md:464` states
*"Nineteen prose corrections (**PR-1 … PR-17**, two of which are two-part)"*. The two two-part items are `PR-3` and
`PR-4` (each contains two independent factual assertions), giving 19 rows below.

Column *hit* is the line where the corrected text now lives. `grep` exits 1 iff the pattern is absent.

### 1.1 The seven patterns named explicitly in the round-21 brief

| # | required pattern | command | output | verdict |
| -: | :--- | :--- | :--- | :-: |
| 1 | `22.27` | `grep -n '22\.27' SUMMARY.md` | `11:> **D-1** … is really **22.27 min**;` · `449:… in five nested stages totalling 22.27 min of logged GPU wall time (1,336.259 s; 23.03 min measured stamp-to-stamp, 15:20:09→15:43:11)` | **PRESENT** |
| 2 | `8` DONE-lines | `grep -n 'Eight .DONE. lines' SUMMARY.md` | `353:### D3 — Eight `DONE` lines are missing (six Kissat + two ParaFROST GPU) although the solves clearly ran to completion of their budget` | **PRESENT** |
| 3 | `1,059,424` | `grep -n '1,059,424' SUMMARY.md` | `99:\| 84 \| 1,059,424 \| 4,268,673 \| — \| — \| **`gen_84.log` absent** (**D5**); size from `P84_kissat.out:18` (**PR-13**) \|` | **PRESENT** |
| 4 | `4,268,673` | `grep -n '4,268,673' SUMMARY.md` | same line `99` | **PRESENT** |
| 5 | `PATCH RECORD` | `grep -n 'PATCH RECORD' SUMMARY.md` | `464:## PATCH RECORD — 2026-12-09 round 20 (Lead)` | **PRESENT** |
| 6 | two copy batches `23:23:44.122` | `grep -n '23:23:44\.122' SUMMARY.md` | `24:> file carries a local mtime of `2026-12-08 23:23:44.122 … 23:45:46.591 +0800` = `15:23:44 … 15:45:46Z` (two copy batches: 25 files at `23:23:44–23:24:51`, 17 files at `23:44:36–23:45:46`), so the archive` | **PRESENT** |
| 7 | `\|coord\| ≤ 70` | `grep -n 'coord. ≤ 70' SUMMARY.md` | `385:and not a contradiction: every one of the 50 rows has `\|coord\| ≤ 70`, so all extremes are inner` (also the banner `15:> Minor: … D-6 coordinate bound is `≤ 70`;`) | **PRESENT** |

### 1.2 All 19 corrections, item by item

| # | id | target | command | hit | verdict |
| -: | :--- | :--- | :--- | :-: | :-: |
| 1 | PR-1 | §7 `15 min of GPU time` → `22.27 min` | `grep -n '22\.27' SUMMARY.md` | `449` | **PRESENT** |
| 2 | PR-2 | §1 mtime window → `23:23:44.122 … 23:45:46.591`, 25+17 copy batches | `grep -n '23:23:44\.122' SUMMARY.md` | `24` | **PRESENT** |
| 3 | PR-3a | `Nothing was left running` → `Two jobs were still live at the cut` | `grep -n 'Nothing was left running' SUMMARY.md` → **exit 1**; `grep -n 'Two jobs were still live' SUMMARY.md` | absent / `25` | **PRESENT** (old text gone) |
| 4 | PR-3b | newest artifact = `P74_kissat.out` `4.1 s`, `P100_parafrost.out` 33.7 s older, no in-log stamp | `grep -n 'P74_kissat.out' SUMMARY.md` | `26` | **PRESENT** |
| 5 | PR-4a | `four jobs` → `six jobs` | `grep -nE 'four jobs\|six jobs' SUMMARY.md` | only `187:` *"The six jobs that never wrote a `DONE` line…"*, `357:` *"these six jobs"* — `four jobs` **absent** | **PRESENT** |
| 6 | PR-4b | `agree to the second` → `runs 9–29 s later (P84 +10.5 s … P100 +28.7 s)` | `grep -n '9–29 s later' SUMMARY.md`; `grep -n 'agree to the second' SUMMARY.md` → exit 1 | `187` | **PRESENT** |
| 7 | PR-5 | gen-log sizes `48–51` → `48–50` | `grep -n '48–5[01]' SUMMARY.md` | `54:| sat-logs/gen_<P>.log \| 48–50 each \|`; `15` (banner) | **PRESENT** |
| 8 | PR-6 | `96.7–99.7 %` / `< 1.3 %` → `1.26 %–11.24 %` / `94.22 %–99.29 %` | `grep -nE '1\.26\|11\.24\|94\.22\|99\.29' SUMMARY.md` | `393,394` | **PRESENT** |
| 9 | PR-7 | 5 sha1s → `d797f401c38d / e7f7238f49ae / f5630ee83f47 / 4a1c3ac0bab5 / 4a1c3ac0bab5` | `grep -nE 'd797f401c38d\|4a1c3ac0bab5' SUMMARY.md`; old digests → exit 1 | `382` | **PRESENT** |
| 10 | PR-8 | `3 s before the stamp` → `64 s before the stamp` | `grep -n '64 s before the stamp' SUMMARY.md`; `'3 s before the stamp'` → exit 1 | `196` | **PRESENT** |
| 11 | PR-9 | D3 heading `Five` → `Eight (six Kissat + two ParaFROST GPU)` | `grep -n 'D3 — Eight' SUMMARY.md` | `353` | **PRESENT** |
| 12 | PR-10 | `85 s and 21 s` → `81 s and 21 s` | `grep -nE '81 s and 21 s\|85 s and 21 s' SUMMARY.md` | `416` (`81 s`; `85 s` absent) | **PRESENT** |
| 13 | PR-11 | `\|coord\| ≤ 62` → `≤ 70` | `grep -n '≤ 62' SUMMARY.md` → exit 1; `'≤ 70'` | `385`, `15` | **PRESENT** |
| 14 | PR-12 | add the 7 replaced top-50 rows | `grep -n 'replaced 7 of the 50' SUMMARY.md` | `386` (lists `213,950 / 210,664 / 196,502 / 187,945 / 176,967 / 175,678 / 174,631` at ranks `8, 9, 25, 33, 47, 49, 50`) | **PRESENT** |
| 15 | PR-13 | P=80 and P=84 rows `unverified` → `960,578 / 3,873,279` and `1,059,424 / 4,268,673` | `grep -nE '^\| 80 \|' SUMMARY.md`; `'1,059,424'` | `98`, `99` (both rows now `gen logs absent; size from P{80,84}_kissat.out:18`) | **PRESENT** ×2 |
| 16 | PR-14 | `ran 85,887 s` → `ran 85,881.94 s` | `grep -nE '85881\.94\|85,881\.94' SUMMARY.md` | `370` (also `160`, `191`) | **PRESENT** |
| 17 | PR-15 | D12 parenthetical → `p cnf 1626254 6533981` header identity, not file identity | `grep -n '1626254' SUMMARY.md` | `426` | **PRESENT** |
| 18 | PR-16 | `CAMPAIGN_STATE.md:188` → cite the sentence, never the line | `grep -n 'CAMPAIGN_STATE' SUMMARY.md` | `406` (quotes the sentence + the `:188 → :278 → :539 → :555` history) and `472` (standing rule restated) | **PRESENT** |
| 19 | PR-17 | record that CaDiCaL's version/build/commit are not in the archive | `grep -n 'CaDiCaL' SUMMARY.md` | `43` (row now reads *"`CaDiCaL` (version/build/commit **NOT IN ARCHIVE**; `P64`/`P74` therefore rest on a solver identified only by name)"*) | **PRESENT** |

**Tally for the 19: 19 PRESENT / 0 ABSENT. No P1 finding.** Nothing the `PATCH RECORD` claims is missing, and every
retired string (`15 min of GPU time`, `23:44:36`-only window, `Nothing was left running`, `four jobs`,
`agree to the second`, `48–51`, `96.7 %–99.7 %`, `c5e06dd647ba`, `3 s before the stamp`, `Five \`DONE\` lines`,
`85 s and 21 s`, `≤ 62`, `85,887 s`, `CAMPAIGN_STATE.md line 188`) returns `grep` exit 1.

### 1.3 NEW — three defects the patching itself introduced (all cosmetic, no number affected)

| # | where | what | severity |
| -: | :--- | :--- | :-: |
| N-1 | `SUMMARY.md:449–450` | PR-1 was applied by replacing `15 min of GPU` inside the old sentence, so the abstract now reads `… totalling 22.27 min of logged GPU wall time (1,336.259 s; 23.03 min measured stamp-to-stamp, 15:20:09→15:43:11)` **`time and`** `` `8.72 × 10¹²` `` — a dangling, duplicated `time and`. Reproduced with `sed -n '449,450p' SUMMARY.md`. The numbers are right; the word is orphaned. | **P3** (cosmetic) |
| N-2 | `SUMMARY.md:14` | the audit banner still says *"**D-4** the **four** solver clocks agree only to **+8.9…+28.7 s**"* while the body (`:187`) was correctly changed to **six** jobs. The banner is the one place a reader is told to look first, and it now contradicts the body on a *count* (the offsets themselves match). | **P3** (count inconsistency in prose; both figures are otherwise correct) |
| N-3 | `SUMMARY.md:43` | PR-17's caveat was inserted, but the *same row's* `Where it comes from` column still reads `` `P64_cadical.out` banners `` — and PR-17's own evidence is that those files are 16 B of `s UNSATISFIABLE` with **no banner**. The row now asserts its own contradiction in one line. | **P3** |

None of N-1…N-3 changes a count, histogram, digest, verdict or clock value. They are wording/citation defects of the
same class as the 19 that were just fixed, which is expected: PR-1…PR-17 were surgical string replacements, not rewrites.

---

## 2. Part A-2 — 15-claim sample re-verified from raw bytes

Method: every number recomputed from the archived bytes and from `st_mtime` floats (printed in **UTC**); `SUMMARY.md`
is never used as an input. Commands are quoted exactly as run from `research/daytona-2026-12-08/`.

### S1 — `sat_results.log` has 21 `START` and 13 `DONE` lines — **AGREE**
```
$ grep -c 'START ' sat_results.log ; grep -c 'DONE ' sat_results.log
21
13
```

### S2 — the six junk launches are empty-`$P` races that die in 2 s — **AGREE**
```
$ grep -c 'result=ERROR' sat_results.log
6
$ sed -n '1,13p' sat_results.log
[2026-12-07 15:28:47] START P (/root/sat/sweepL_.cnf)      ×6
[2026-12-07 15:28:47] START p104_cpu (/root/sat/p104_block_plain.cnf)
[2026-12-07 15:28:49] DONE P winner=none elapsed=2s result=ERROR   ×6
```
6 of 21 `START` slots burned, 12 s, zero information — as `SUMMARY.md:120–128` (D1) says.

### S3 — Σ of the five logged `wall time` fields = 1,336.259 s = 22.271 min; stamp span = 1,382 s — **AGREE** (PR-1 target)
```
$ python3 -c "import re;t=open('sweep_results.log').read();
w=[float(x) for x in re.findall(r'wall time\s*:\s*([0-9.]+) s',t)];print(w,sum(w),sum(w)/60)"
[9.76, 49.781, 126.462, 341.33, 808.926] 1336.259 22.270983333333334
$ # stamp span
15:20:09 → 15:43:11 = 1382 s = 23.033 min
```
`22.27 min` / `23.03 min` in `SUMMARY.md:449` are both exact. (The pre-patch `15 min` was the only error; it is gone.)

### S4 — the 42 archived files span `15:23:44.122 … 15:45:46.591Z`, in two copy batches of 25 and 17 — **AGREE** (PR-2 target)
```
$ python3  # over the 4 top-level files + 38 in sat-logs/
n archived files: 42
earliest: 2026-12-08 15:23:44.122Z sat-logs/P80_cadical.out
latest  : 2026-12-08 15:45:46.591Z DAYTONA_SHUTDOWN_DONE.txt
files with mtime < 15:44:36Z: 25
batch1 (15:23:44-15:24:52): 25
```
25 + 17 = 42, so the `25 files at 23:23:44–23:24:51` / `17 files at 23:44:36–23:45:46` split in `SUMMARY.md:24` is exact
and `25/42` really do lie outside the old `23:44:36…` window.

### S5 — the newest logged artifact is `P74_kissat.out`, 4.1 s before the stamp; `P100_parafrost.out` is 33.7 s older and carries no in-log clock — **AGREE** (PR-3b target)
```
$ stat -c '%y %n' sat-logs/P74_kissat.out sat-logs/P100_parafrost.out DAYTONA_SHUTDOWN_DONE.txt   (UTC)
15:45:41.895Z  P74_kissat.out
15:45:12.870Z  P100_parafrost.out
15:45:46.591Z  DAYTONA_SHUTDOWN_DONE.txt
# leads: P74 4.695 s ; para 33.720 s  (content-second reading: 4.104 s / 33.129 s)
$ grep -cE '^c [iv-] ' sat-logs/P100_parafrost.out   # progress rows carry no time column
```

### S6 — six no-`DONE` Kissat jobs; `mtime` runs `+8.878 … +28.729 s` after `START + last clock` — **AGREE** (PR-4b target)
```
$ python3 - <<'PY'   # end = START + last in-log clock; off = mtime - end
P84       end=15:23:44.940Z mtime=15:23:55.442Z off=+10.502s
P88       end=15:23:50.180Z mtime=15:24:01.821Z off=+11.641s
P92       end=15:23:59.770Z mtime=15:24:08.648Z off=+8.878s
P96       end=15:23:57.420Z mtime=15:24:14.729Z off=+17.309s
p104_cpu  end=15:24:37.210Z mtime=15:24:47.693Z off=+10.484s
P100      end=15:44:42.040Z mtime=15:45:10.768Z off=+28.729s
min off=8.878s max off=28.729s
```
Six jobs, `+8.878…+28.729 s` → `9–29 s` in `SUMMARY.md:187` is exact, and `six` is the right count.

### S7 — the nine `gen_<P>.log` files are 48–50 bytes — **AGREE** (PR-5 target)
```
$ stat -c '%-28n %s' sat-logs/gen_*.log
gen_100.log 50 · gen_50/62/64/70/74.log 48 ×5 · gen_88/92/96.log 49 ×3
```
Range 48–50, no file 51 B; `SUMMARY.md:54` now says `48–50 each`.

### S8 — cumulative mass below 5,000 / below 20,000 steps — **AGREE** (PR-6 target)
```
$ python3  # cumulative sums over the disjoint buckets (Σ = states, 5/5)
R= 32 below5000=1002655 (11.24%)  below20000=8407378 (94.22%)   [5000,10000)=62.74%
R= 50 below5000= 2537392 ( 4.88%) below20000=50631123 (97.32%)  [5000,10000)=82.88%
R= 64 below5000= 4192472 ( 3.03%) below20000=136124820 (98.32%) [5000,10000)=89.23%
R= 80 below5000= 6577432 ( 1.96%) below20000=332262260 (98.91%) [5000,10000)=92.98%
R=100 below5000=10298792 ( 1.26%) below20000=810326700 (99.29%) [5000,10000)=95.46%
```
`1.26 %–11.24 %` and `94.22 %–99.29 %` (`SUMMARY.md:393–394`) are both exact; the D8 `[5000,10000)` shares
62.74/82.88/89.23/92.98/95.46 % are also exact against the quoted 62.7/82.9/89.2/93.0/95.5.

### S9 — the five `sha1` digests of the top-50 blocks — **AGREE** (PR-7 target)
```
$ python3  # header line + 50 rows + trailing newline, per stage
header lines at 1-based: [30, 113, 196, 279, 362]
line  30: sha1=d797f401c38d
line 113: sha1=e7f7238f49ae
line 196: sha1=f5630ee83f47
line 279: sha1=4a1c3ac0bab5
line 362: sha1=4a1c3ac0bab5
```
All five published digests reproduce, and `R=80 ≡ R=100` holds at digest level.

### S10 — `P100` CPU ended at `15:44:42.040Z`, i.e. 63.96 s before the stamp content — **AGREE** (PR-8 target)
```
$ tail -1 sat-logs/P100_kissat.out
c i 87139.04 421 26 0 2757 4120028 3 96490550 146557 3.2 40 12 1 3 70% 91488 353580 31065 2%
# 15:32:23 + 87139.04 s = 15:44:42.040Z ; 15:45:46Z - 15:44:42.040Z = 63.96 s
```
`64 s before the stamp` (`SUMMARY.md:196`) is right to the second.

### S11 — `P=80` / `P=84` CNF headers and byte counts — **AGREE** (PR-13 target)
```
$ sed -n '18,19p' sat-logs/P80_kissat.out
c parsed 'p cnf 960578 3873279' header
c closing input after reading 72029751 bytes (69 MB)
$ sed -n '18,19p' sat-logs/P84_kissat.out
c parsed 'p cnf 1059424 4268673' header
c closing input after reading 79883076 bytes (76 MB)
```
Exactly the two rows now printed at `SUMMARY.md:98–99`.

### S12 — the largest `|coordinate|` over all 250 top-50 rows is 70 — **AGREE** (PR-11 target)
```
$ python3  # parse (drift)(cell1)(cell2) per row; max |coord| over 50 rows
R= 32 max|coord|=32   rank50: cell1=(29,-7)   cell2=(6,15)
R= 50 max|coord|=50   rank50: cell1=(3,-41)   cell2=(7,7)
R= 64 max|coord|=64   rank50: cell1=(16,8)    cell2=(-13,61)
R= 80 max|coord|=70   rank50: cell1=(16,8)    cell2=(-28,70)
R=100 max|coord|=70   rank50: cell1=(16,8)    cell2=(-28,70)
```
`≤ 70` is exact (old `≤ 62` was wrong); 7 rows exceed 64 in modulus, consistent with PR-12.

### S13 — the `R=64 → R=80` step replaced exactly 7 of the 50 top rows, with the 7 quoted `T_entry` values at the quoted ranks — **AGREE** (PR-12 target)
```
$ python3  # set difference of the 50 (cell1,cell2) pairs, R=64 vs R=80
64->80 added 7 removed 7
new entries: [(213950, 8), (210664, 9), (196502, 25), (187945, 33),
              (176967, 47), (175678, 49), (174631, 50)]
80==100 pairs: True | positional T_entry eq: True
```
Every number and every rank in `SUMMARY.md:386` reproduces. The trailing clause *"neither of the two new pairs entered
the top 50"* is also coherent: the 2 pairs added to the `>= 200000` bucket (18 → 20) both have `T_entry ≥ 200000`,
while all 7 new top-50 entries are `< 200000`, so they are disjoint sets.

### S14 — 8 jobs have no `DONE`, and exactly 2 jobs carry a `SIGTERM` line at the quoted lines — **AGREE**
```
$ python3  # START/DONE set difference, sat_results.log
START 21 DONE 13
no DONE: ['p104_cpu', 'P84', 'P88', 'P100', 'P96', 'P92', 'P100_parafrost_gpu', 'P96_parafrost_gpu']
$ grep -rn 'raising signal' sat-logs/*.out
sat-logs/P64_kissat.out:3917:c raising signal 15 (SIGTERM)
sat-logs/P74_kissat.out:2470:c raising signal 15 (SIGTERM)
```
`Eight \`DONE\` lines are missing (six Kissat + two ParaFROST GPU)` (`SUMMARY.md:353`) is exact, and the two
`SIGTERM` lines are the two race losers that *do* have a `DONE` — the opposite of the 8.

### S15 — the shutdown stamp and the two bracketing intervals — **AGREE**
```
$ xxd DAYTONA_SHUTDOWN_DONE.txt
00000000: 3230 3236 2d31 322d 3038 5431 353a 3435  2026-12-08T15:45
00000010: 3a34 365a 0a                             :46Z.
$ cat last_sync_attempt.txt            → 2026-12-08T15:44:43Z
$ tail -1 sweep_results.log            → === CAMPAIGN ALL DONE Tue Dec  8 15:43:11 UTC 2026 ===
# 21 bytes / 1 line / content == mtime to the second
# ALL DONE → stamp = 155 s ; last_sync → stamp = 63 s
```

**Sample tally: 15 checks — 15 AGREE, 0 DIFFER, 0 UNREPRODUCIBLE.**

### 2.E — six additional spot checks (outside the 15, kept because round 20 flagged them)

| # | claim under test | command | output | verdict |
| -: | :--- | :--- | :--- | :-: |
| E1 | all five `cells` are odd squares and `C(cells,2) = states` | recomputed `(2r+1)²` and `cells(cells−1)/2` | `65²=4225/8,923,200`, `101²=10201/52,025,100`, `129²=16641/138,453,120`, `161²=25921/335,936,160`, `201²=40401/816,100,200` — 5/5 match, and Σ drift = Σ histogram = states at 5/5 | **AGREE** |
| E2 | `median = 9977` | `grep -n 'T_entry  min / median / mean / max' sweep_results.log` | 5 lines, all `162 / 9977 / …`; the median necessarily lies in `[5000,10000)` (cumulative `<5000` = 1.26–11.24 %, `<10000` = 73.98–96.72 %) so it is **consistent but not derivable** from bucket counts alone | **UNREPRODUCIBLE** (as round 20 said) |
| E3 | `P100_parafrost.out` = 4,147 B / 42 lines with a truncated 43rd and no final newline | `wc -lc`; `tail -c 80 \| xxd` | `42 4147`, last bytes `… 3655      343    ` (mid-row, no `\n`) | **AGREE** |
| E4 | round 20's own 58-check tally arithmetic (22 A / 21 D / 3 U / 12 N) | manual count of its §6 rows: A 8, B 14 (13 A + 1 D), C 11 (3 A + 1 D + 1 U + 6 N), D 8 (1 D + 1 U + 6 N), E 17 (6 A + 10 D + 1 U) | 8+14+11+8+17 = **58**; A = 13+3+6 = **22**; D = 8+1+1+1+10 = **21**; U = 0+0+1+1+1 = **3**; N = 0+0+6+6+0 = **12** | **AGREE** (internally exact) |
| E5 | CaDiCaL version / build / commit anywhere in the archive | `grep -ri 'cadical' sat-logs/*.out` | only `sat-logs/P_cadical.out:cadical: error: DIMACS input file '/root/sat/sweepL_.cnf' does not exist` — no banner, no version, no commit | **UNREPRODUCIBLE / NOT IN ARCHIVE** (now stated at `SUMMARY.md:43`) |
| E6 | `R=80 ≡ R=100` is positional, not just set-equal | positional comparison of the 50 `T_entry` values | identical at all 50 positions | **AGREE** |

---

## 3. What actually changed between round 20 and round 21

| quantity | round 20 (audited state) | round 21 (now) | delta |
| :--- | :--- | :--- | :--- |
| `SUMMARY.md` lines / bytes | 462 / 31,727 | **473 / 33,937** | +11 lines, +2,210 B |
| `SUMMARY.md` mtime | `2026-12-09 17:01:16.916` | `2026-12-09 20:08:33.853` | +3h07m |
| carried-over prose items fixed | **0 of 8** | **8 of 8** | +8 |
| round-20 correction rows applied | 0 of 17 | **19 of 19** (PR-1…PR-17, PR-3/PR-4 two-part) | complete |
| new prose defects introduced by patching | — | 3 (§1.3 N-1…N-3), all cosmetic | +3 (P3) |
| archive bytes (`sat_results.log`, `sweep_results.log`, `sat-logs/*`) | frozen | **frozen — identical sha1s** | 0 |
| `PATCH RECORD` block | absent | present at `:464–473` | +10 lines |

Everything else — all counts, all histograms, all digests-of-input, all seven `s` lines, all `elapsed` values, the
shutdown stamp — is byte-identical, so round 20's 22 AGREE rows remain valid without re-audit; only the 21 DIFFER rows
*moved*, and they moved to AGREE (§1.2).

## 4. What remains open (and which items can never close)

Round 20 §8 left six items open. **The archive is frozen and no new data will arrive**, so their status changes:

| # | item | status after round 21 |
| -: | :--- | :--- |
| 1 | host CPU/RAM (`D-9`) — `nproc`/`cpu.max`/`memory.max`/spec record | **PERMANENTLY OPEN** — the container is gone; the three log values (96-core vendor string, 253 GB `/proc/meminfo`, `target_cpu=14`) cannot be reconciled from here |
| 2 | the ≈`15:24Z` cluster and why `P100` CPU outlived it by 20.1 min | **PERMANENTLY OPEN** — needs launcher + `dmesg`; the *shape* (8 no-`DONE`, 6 with a 0-byte CaDiCaL twin, all six Kissat files ending on a whole progress line) is the archive's last word |
| 3 | `median = 9977` / mean `10xxx` | **PERMANENTLY UNREPRODUCIBLE** — bucket-level only (E2) |
| 4 | CaDiCaL identity | **PERMANENTLY UNREPRODUCIBLE** (E5); now stated in the file at `:43` |
| 5 | magnitude of the GPU-sharing penalty on `ant_gpu` | **PERMANENTLY OPEN** — no time column, no uncontended re-run (round 20 TH-7) |
| 6 | `queued_P=29` and the real launcher | **PERMANENTLY OPEN** — launcher NOT IN ARCHIVE |

Recommendation to the Lead: change round 20 §8's "needs X" phrasing to **"cannot be closed from this archive"** for
items 1, 2, 4, 5, 6, so no later round re-litigates them. Item 3 is already labelled that way in D8.

## 5. Verdict

* **19 of 19 claimed corrections are present; 0 absent. There is no P1 finding.** Every retired string returns
  `grep` exit 1, and the seven patterns named in the brief all hit.
* **15 of 15 sampled load-bearing claims AGREE** (plus 4 of 6 extra spot checks AGREE and 2 correctly
  UNREPRODUCIBLE). No DIFFER anywhere in this sample.
* **3 new cosmetic defects (N-1…N-3)** were introduced by the patch pass: one orphaned word (`:450`), one stale
  count in the audit banner (`:14`, `four` vs `six`), one self-contradicting citation column (`:43`). All are
  one-line fixes; none touches a number.
* **No arithmetic, histogram, digest-of-input, verdict or clock claim moved** — the mathematical payload of
  `SUMMARY.md` §4 (100.000000 % of `816,100,200` pairs → standard 104-highway; 6 × `s UNSATISFIABLE`; 0 SAT;
  1 × `s UNKNOWN`) is untouched by everything in this file, and no Lean claim is touched by anything in it either.
