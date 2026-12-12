# Round 25 — Daytona RTX 5090 digest (lane F10, paper/evidence lane)

**Scope and discipline.** Read-only. **No `.lean` file was opened, created, edited, built or imported**;
no `lake build`, no `lean`, no GPU job, no network sync. Only `ls`, `wc`, `stat`, `cat`, `grep`, `sed`
and `find` (read) were used, and the only file this lane wrote besides this one is
`research/PREPRINT_V10_DELTA_V7.md`.

---

## Verdict, one line

**No new GPU data since `SUMMARY.md` (487 lines, 34,540 B, mtime `2026-12-09 23:01:51 +08:00`): every file
in `research/daytona-2026-12-08/` is older than it, nothing in the archive has been written since
`2026-12-08T15:45:46Z`, and the two Daytona-adjacent artefacts elsewhere in the tree are a job driver
and a plan that says of itself "No solver was run".**

---

## 1. Every file since `SUMMARY.md` — one line each, no inflation

`find research/daytona-2026-12-08 -newer research/daytona-2026-12-08/SUMMARY.md` returns **nothing**.
The directory contents, newest first (mtimes are `+08:00` on this host):

| file | size / lines | mtime | what it is, and whether it is new data |
| :--- | :--- | :--- | :--- |
| `SUMMARY.md` | 34,540 B / 487 | 2026-12-09 23:01:51 | the 2026-12-07/08 campaign consolidation + round-23 patch audit trail. **Consolidation, not a run.** |
| `DAYTONA_CROSSCHECK_ROUND23.md` | 45,591 B / 675 | 2026-12-09 22:56:32 | prose audit of `SUMMARY.md` (17-item patch audit + 10 residual items). Says itself that no Lean claim depends on it. **No data.** |
| `DAYTONA_CROSSCHECK_ROUND22.md` | 20,709 B | 2026-12-09 22:23:27 | earlier prose patch audit. **No data.** |
| `DAYTONA_CROSSCHECK_ROUND21.md` | 22,883 B | 2026-12-09 21:07:37 | earlier prose patch audit. **No data.** |
| `DAYTONA_CROSSCHECK_ROUND20.md` | 46,168 B | 2026-12-09 20:05:14 | earlier prose patch audit (contains the `PR-12` required-text list). **No data.** |
| `DAYTONA_CROSSCHECK_ROUND19.md` | 49,088 B | 2026-12-09 19:05:16 | earlier prose patch audit. **No data.** |
| `DAYTONA_CROSSCHECK_2026-12-09.md` | 16,442 B | 2026-12-09 17:00:35 | the first prose audit of the archive. **No data.** |
| `sat_results.log` | 3,017 B | 2026-12-08 23:44:42 | the SAT job ledger (`START`/`DONE`/`winner=`/`elapsed=`). Last write **12-08**. **No new verdict.** |
| `sweep_results.log` | 21,300 B | 2026-12-08 23:44:36 | the only enumeration output in the archive (per-stage locked/histogram/top-50 tables). Last write **12-08**. **No new stage.** |
| `sat-logs/` (38 files) | 6.2 MiB total | newest `P74_cadical.out`, 2026-12-08 23:45:38 | solver transcripts + `gen_*.log` CNF-size logs. **No file newer than 12-08.** |
| `last_sync_attempt.txt` | 21 B | 2026-12-08 23:44:43 | `2026-12-08T15:44:43Z`. **Marker.** |
| `DAYTONA_SHUTDOWN_DONE.txt` | 21 B | 2026-12-08 23:45:46 | `2026-12-08T15:45:46Z`. **Shutdown marker** — this is the last moment any job could have written. |

**Two Daytona-adjacent artefacts outside the archive** (checked because "is there new GPU data" is the
question, not "is there a new file in one directory"):

| path | mtime | verdict |
| :--- | :--- | :--- |
| `scratch-codex/daytona-jobs/` (4 files) | newest file `job4_p96_split.py`, **2026-12-09 10:58** | **job driver only.** No output, no results file. Directory mtime **23:07:50** on 12-09 (six minutes after `SUMMARY.md`) records *some* entry change at that time — see §5 item 1; nothing was added that is still here. |
| `scratch-codex/sat-c2c/c96/PLAN.md` | 30,012 B, **2026-12-09 11:00** | **plan only.** Its own sentence: *"Status of this document: **plan only.** No solver was run for this deliverable."* It specifies a proposed cube-and-conquer + per-cube LRAT (`cake_lpr`) pipeline for the five open bounded-box periods (`84, 88, 92, 96, 100`). **That pipeline has produced nothing yet**; if it runs, it would change the trust grade in §2 from `\SAT` to proof-checked — it has not run. |
| `find . -name results.json -newermt '2026-12-09 23:00'` | — | **nothing** |

---

## 2. What the RTX 5090 evidence is, graded

Unchanged from round 24's grading, re-verified here against the raw files:

- **Enumeration (the sweep).** `sweep_results.log` only. It classifies two-black-cell configurations by
  radius, byte-identical canonical word across stages, and a locked-drift histogram. It is
  **enumeration output**, not a solver proof and not a kernel statement.
- **SAT (the bounded box).** `sat-logs/*.out`, box `Z ∈ [−10,10]`, `u ∈ [−20,12]`, drift `(−2,−2)`,
  `--free-start --plain`. Verdict ledger measured here — `grep -c '^s ' sat-logs/*.out` gives exactly
  **7** non-zero files:

| `s` line | file | engine | size |
| :--- | :--- | :--- | :--- |
| `s UNSATISFIABLE` | `P50_kissat.out` | Kissat | 82,424 B |
| `s UNSATISFIABLE` | `P62_kissat.out` | Kissat | 126,323 B |
| `s UNSATISFIABLE` | `P70_kissat.out` | Kissat | 164,978 B |
| `s UNSATISFIABLE` | `P80_kissat.out` | Kissat | 868,610 B |
| `s UNSATISFIABLE` | `P64_cadical.out` | **CaDiCaL, unidentified build** | **16 B** |
| `s UNSATISFIABLE` | `P74_cadical.out` | **CaDiCaL, unidentified build** | **16 B** |
| `s UNKNOWN` | `p104_parafrost.out` | ParaFROST/GPU | 119,375 B |

- **Grade: `\SAT`.** No LRAT/LPR object exists anywhere in the archive: `find` for
  `*lrat*`, `*lpr*`, `*.proof` returns **nothing**, and `grep -ric 'lrat\|cake_lpr'` is non-zero only in
  three markdown files (`SUMMARY.md` 1, `DAYTONA_CROSSCHECK_2026-12-09.md` 1,
  `DAYTONA_CROSSCHECK_ROUND23.md` 2) — prose, no artefact. **2 of 6 UNSAT verdicts rest on a solver
  identified only by name**: `P64_cadical.out` and `P74_cadical.out` are **16 B, one line each**, with
  `grep -ic version` = **0** in both, no banner, no build id, no timing — so the version cannot be
  recovered from here.
- **The four remaining CaDiCaL outputs are not verdicts**: `P50_cadical.out`, `P62_cadical.out`,
  `P70_cadical.out`, `P80_cadical.out` are **10 B each**, content `c UNKNOWN` — no `s` line. (The
  `P50`/`P62`/`P70`/`P80` UNSAT verdicts in the table above are the **Kissat** ones.)
- **Box-relative, therefore not "no word of period `P`":** an UNSAT here means *no phase word of that
  period and drift keeps all cell visits inside that box*. It says nothing about other drifts, and
  nothing outside the box.
- **Nothing in the archive is kernel-checked, and no verdict is proof-checked.** The archive
  **corroborates** the Lean-certified 104-step seed numerically and **contradicts no Lean claim**.

---

## 3. The two internal falsehoods in the campaign's own Daytona notes — carried forward, re-verified

Both are **prose corrections, not mathematical ones**: no Lean statement, no theorem, no number in a
verdict table moves because of either. They matter because a reader who quotes the archive will quote
the prose.

### `R23-4` — "ran to completion" is false for the two GPU jobs — **still present, verbatim**

`SUMMARY.md` §`D3` is headed (current line 366):

> `### D3 — Eight DONE lines are missing (six Kissat + two ParaFROST GPU) although the solves clearly ran to completion of their budget`

**This is false for both GPU jobs, and the same file says so in three other places:**

| location | what it says |
| :--- | :--- |
| `SUMMARY.md`:164 (job table, row `96`) | `P96_parafrost_gpu` — "*never started*" — `P96_parafrost.out` = 51 bytes, only `WARNING - cannot map to cores/SM due to unknown SM` |
| `SUMMARY.md`:293 | "ParaFROST emitted only the SM-mapping warning and **never began computing**" |
| `SUMMARY.md`:443 | "`P96_parafrost.out` is **51 bytes**: one line, `WARNING - cannot map to cores/SM due to unknown SM`" |
| `SUMMARY.md`:25 | `P100_parafrost_gpu` "started `15:18:48Z`, **never terminated**" |

**Verified here:** `cat sat-logs/P96_parafrost.out` → `WARNING - cannot map to cores/SM due to unknown SM`
(51 B, no `s` line, no search). `sat-logs/P100_parafrost.out` shows real search (3,655 conflicts) and
**0** `s` lines, so it was mid-search at the shutdown, not finished at its budget. The `D3` body itself only ever
offers Kissat evidence ("while their Kissat output files contain 85,882–87,139 s") — the "eight jobs"
in the heading is where the two GPU jobs are smuggled in. **The heading is the defect; the body is not.**

### `R23-5` — "neither of the two new pairs entered the top 50" — **the cited sentence has been patched; a narrower falsehood survives**

Round 24 flagged `SUMMARY.md`:386 for the clause *"though neither of the two new pairs entered the top
50"*. **That clause is no longer in `SUMMARY.md`**: `grep -c 'neither' SUMMARY.md` = **0**. The phrase
now survives only in *audit/narrative* files — `grep -rl 'neither of the two new pairs' research/`
returns `CAMPAIGN_STATE.md`, `DAYTONA_CROSSCHECK_ROUND21.md`, `DAYTONA_CROSSCHECK_ROUND23.md`,
`ROUND24_DAYTONA_DIGEST.md` and this digest — i.e. in the campaign's *description* of the defect and in
round 21's analysis of it, never in the archive's own D7 text. The archive text now reads, at line 400:

> `…and it also replaced 7 of the 50 top rows (new entries 213,950 / 210,664 / 196,502 / 187,945 / 176,967 / 175,678 / 174,631 at ranks 8, 9, 25, 33, 47, 49, 50), and **both** of the two new pairs did enter the top 50 (ranks 8 and 9).`

That is the corrected form (round 23's `PR-12` required text). **But the follow-on sentence survives two
lines later** (`SUMMARY.md`:401–402):

> `All extremal T_entry values in this archive are already present at R = 64.`

and **that is still false** for the same reason the original clause was: `213,950` and `210,664` first
appear at `R = 80`, and `R = 64`'s top-50 stops at `172,757` (`DAYTONA_CROSSCHECK_ROUND23.md`:601,
the `R23-5` row, which says exactly this). So the paragraph now **asserts both pairs are new top-50
entries at ranks 8/9** and, two lines later, **that all extremal values are already present at
`R = 64`** — an internal contradiction inside one paragraph, of the same family as `D7`'s.

**Round-24 correction this digest makes:** `R23-5`'s *quoted sentence* no longer resolves to the
archive's bytes; its *substance* is only half-fixed. Cite the surviving clause by quotation
(`All extremal T_entry values…`, `SUMMARY.md`:401–402), never by line number — `SUMMARY.md` has been
patched since round 23 and line numbers drift.

### `D7` — resolvable, carried forward unchanged

The `R = 80` and `R = 100` top-50 tables are byte-identical (`sha1 4a1c3ac0bab5` for both), so
`R = 100` contributes **no new extremal entry delay**; `max T_entry = 248607` is an `R = 64/80` result.
Not a contradiction, a citation trap.

---

## 4. What this digest does **not** do

- It does **not** re-grade the enumeration; `sweep_results.log` was read, not re-derived. Its numbers
  (`816,100,200` pairs, `100.000000 %`, five nested stages) are quoted from the archive, as in round 24.
- It does **not** claim any SAT verdict is proof-checked (§2).
- It does **not** move any Lean claim. Nothing in `research/PREPRINT_V10_DELTA_V7.md` depends on this
  file; the `P = 104` word that matters there is the **kernel-certified** `TwoCellDiagonal.stdHighwaySE`,
  not `p104`'s three runs — which between them carry **no verdict**: `p104_cpu_cadical.out` is 0 B
  (never started), `p104_cpu_kissat.out` has 86,150 s of search and no `s` line, and
  `p104_parafrost.out` says `s UNKNOWN` (`SUMMARY.md`:375–378 says the same in one sentence).
- It does **not** assert a cause for the eight missing `DONE` lines (the `≈15:24Z` kill cluster still has
  no recorded cause: no launcher, no dmesg, no `gen_80.log`, no `gen_84.log` in the archive).

---

## 5. Explicit UNVERIFIED list

1. **What changed in `scratch-codex/daytona-jobs/` at 2026-12-09 23:07:50.** The directory mtime is six
   minutes after `SUMMARY.md`, but the four entries present are older (`job4_p96_split.py` 10:58,
   `run_job3.sh` and two job scripts 12-08) — consistent with an entry being **removed** (or renamed
   away) at 23:07. What it was is not recoverable from here, and the `find`-for-`results.json` check
   found nothing. **No output artefact is present now.**
2. **The identity/version of the CaDiCaL that produced `P64`/`P74`.** 16-byte outputs, `grep -ic version`
   = 0, no banner. Unresolvable from the archive; would need a re-run.
3. **Whether any box-relative UNSAT holds outside the box.** Open by construction; the archive has no
   `*.cnf` and no proof object, so neither re-check nor extension is possible from here.
4. **Host CPU/RAM, GPU-penalty magnitude, per-pair `T_entry` median (`9,977` is bucket-consistent only,
   `[5000,10000)` 5/5, not a per-stage measurement), and the cause of the eight no-verdict jobs** —
   carried unchanged from round 24's list and V6 §6 item 7.
5. **`c96/PLAN.md`'s projections** (cube counts, per-cube times, expected LRAT sizes). They are labelled
   projections in the document; none has been executed.

---

## 6. Grade line for any paper sentence that touches this archive

> The Daytona RTX 5090 archive contributes **finite enumeration and solver output only**: one
> `816,100,200`-pair radius sweep, and a bounded-box SAT campaign with **6 box-relative
> `s UNSATISFIABLE`** verdicts (4 Kissat, 2 CaDiCaL with no recorded version), 1 `s UNKNOWN`, and 8
> jobs with no verdict. **No proof object (LRAT/LPR) was retained, so all six are `\SAT`-grade; no
> verdict here is a statement about unbounded words, about other drifts, or about the ant's behaviour
> on arbitrary finite initial sets; and no Lean claim depends on any of it** — the archive corroborates
> the kernel-certified 104-step seed numerically and contradicts nothing.

*End of round-25 Daytona digest. Nothing was run, downloaded, synced, published or archived by this
lane.*
