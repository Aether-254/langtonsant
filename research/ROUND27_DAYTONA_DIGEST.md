# Round 27 — Daytona RTX 5090 digest — **NOTHING NEW; the instrument is paused** (lane F10, paper/evidence lane)

**Nothing is new. The instrument is paused, and a paused instrument is not evidence.** The newest artefact in `research/daytona-2026-12-08/` is still `SUMMARY.md` (35,440 B / 487 lines, md5 `1eceb379e12ad347c877b4c8de565a65` — **byte-identical to the round-26 baseline**), mtime `2026-12-09 23:01:51 +08:00`. `find research/daytona-2026-12-08 -newer …/SUMMARY.md` returns **nothing**; every raw log still carries a **2026-12-08** mtime; the archive has not been written to since the campaign shut down at `2026-12-08T15:45:46Z` (`DAYTONA_SHUTDOWN_DONE.txt`). **No new stage, no new verdict, no new file, no new solver output, no proof object.**

**Scope and discipline.** Read-only. **No `.lean` file was opened, created, edited, built or imported**; no `lake build`, no `lean`, no GPU job, no network sync, no upload, no solver run. Only `ls`, `wc`, `md5sum`, `stat`, `find`, `grep`, `sort` were used. The only other file this lane wrote is `research/PREPRINT_V10_DELTA_V9.md`. **Snapshot: `2026-12-10 02:58 +08:00`** — this is the fourth round in which the archive was read and found unchanged, not a single reading.

---

## 1. Date of the newest data, and the newest *anything*

| question | answer |
| :--- | :--- |
| newest **data** (solver/enumeration output) | **`2026-12-08 23:45:38`** — `sat-logs/P74_cadical.out` |
| newest **sweep** output | **`2026-12-08 23:44:36`** — `sweep_results.log` |
| newest **prose** (audit/consolidation) | **`2026-12-09 23:01:51`** — `SUMMARY.md` |
| newest **directory** mtime under the archive | `2026-12-09 22:56` (`.`) |
| **data age at this reading** | **≈ 1 day 3 h since the last byte of data; ≈ 27 h since the last byte of any kind** |

So the archive's own newest content is a *consolidation*, not a run — and even that is unchanged since round 26.

## 2. Every file, newest first — no inflation

| file | size | mtime (+08:00) | what it is | new since round 26? |
| :--- | ---: | :--- | :--- | :-: |
| `SUMMARY.md` | 35,440 B / 487 lines | 2026-12-09 23:01:51 | campaign consolidation + round-23 patch audit trail | **no** (md5 identical) |
| `DAYTONA_CROSSCHECK_ROUND23.md` | 45,591 B | 2026-12-09 22:56:32 | prose audit of `SUMMARY.md` | **no** |
| `DAYTONA_CROSSCHECK_ROUND22/21/20/19.md` | 20,709 / 22,883 / 46,168 / 49,088 B | 12-09 22:23 → 19:05 | earlier prose audits | **no** |
| `DAYTONA_CROSSCHECK_2026-12-09.md` | 16,442 B | 2026-12-09 17:00:35 | first prose audit | **no** |
| `sat_results.log` | 3,017 B | 2026-12-08 23:44:42 | SAT job ledger (`START`/`DONE`/`winner`/`elapsed`) | **no** |
| `sweep_results.log` | 21,300 B | 2026-12-08 23:44:36 | the only enumeration output (per-stage locked/histogram/top-50) | **no** |
| `sat-logs/` (**38** files) | 6.2 MiB | newest `P74_cadical.out`, 2026-12-08 23:45:38 | solver transcripts + `gen_*.log` CNF-size logs | **no** |
| `last_sync_attempt.txt` | 21 B | 2026-12-08 23:44:43 | marker `2026-12-08T15:44:43Z` | **no** |
| `DAYTONA_SHUTDOWN_DONE.txt` | 21 B | 2026-12-08 23:45:46 | shutdown stamp — the last moment any job could write | **no** |

**Two Daytona-adjacent trees outside the archive were re-checked** (the question is "is there new GPU data", not "is there a new file in one directory"):

- `scratch-codex/daytona-jobs/` — directory mtime `2026-12-09 23:07`, but the newest **file** is `job4_p96_split.py` at **2026-12-09 10:58** (job driver, no output file).
- `scratch-codex/sat-c2c/` — directory mtime `2026-12-09 23:07`, newest file `c2c_plan.md` at **2026-12-08 19:24**, and `c96/` at `2026-12-09 10:51`; that tree's own first sentence is *"plan only. No solver was run for this deliverable."*

Both **predate `SUMMARY.md`**, so **neither is new this round**. `find . -name results.json -newermt '2026-12-09 23:00'` returns nothing.

## 3. Identity checks — everything re-measured identical to round 26

| check | round-26 digest | this round | same? |
| :--- | :--- | :--- | :-: |
| `SUMMARY.md` size / lines | 35,440 B / 487 | 35,440 B / 487 | **yes** |
| `SUMMARY.md` md5 | `1eceb379e12ad347c877b4c8de565a65` | `1eceb379e12ad347c877b4c8de565a65` | **yes** |
| `s`-lines in `sat-logs/*.out` | 7 (6 UNSAT + 1 UNKNOWN) | 7 (6 UNSAT + 1 UNKNOWN) | **yes** |
| `START` / `DONE` in `sat_results.log` | 21 / 13 | 21 / 13 | **yes** |
| files in `sat-logs/` | 38 | **38** | **yes** |
| verdict-file sizes | 82,424 / 126,323 / 164,978 / 868,610 / 16 / 16 / 119,375 / 51 | **identical** | **yes** |
| LRAT/LPR/`*.proof` object present | none | **none** (`find` for `*lrat*`, `*lpr*`, `*.proof` → nothing) | **yes** |

## 4. The SAT grade, and its basis

Unchanged, and re-measured from the raw files (`grep -c '^s ' sat-logs/*.out` is `1` in exactly seven files, `0` in all others).

| class | what it is | count | objects |
| :--- | :--- | ---: | :--- |
| **true UNSAT with a proof object (LRAT/LPR)** | machine-checkable refutation certificate | **0** | — none anywhere in the archive |
| **box-relative UNSAT, no proof object (`\SAT`-grade)** | `s UNSATISFIABLE` under box `z ∈ [−10,10]`, `u ∈ [−20,12]`, drift `(−2,−2)`, `--free-start --plain` | **6** | `P50_kissat` (82,424 B), `P62_kissat` (126,323 B), `P70_kissat` (164,978 B), `P80_kissat` (868,610 B) — **Kissat**; `P64_cadical` (**16 B**), `P74_cadical` (**16 B**) — **CaDiCaL, build unidentified** (`grep -ic version` = 0 in both) |
| **UNKNOWN** | search ran, no verdict | **1** | `p104_parafrost.out` (119,375 B), `s UNKNOWN` after 85,619 s |
| **no verdict at all** | started and killed, or never started | **8** | CPU: `P84, P88, P92, P96, P100, p104_cpu` (0 `s` lines each); GPU: `P96_parafrost` (**51 B**, `WARNING - cannot map to cores/SM` — *untested*, not failed) and `P100_parafrost` (mid-search, 3,655 conflicts — *unfinished*, not failed) |

Ledger arithmetic re-verified: `grep -c 'START '` = **21**, `grep -c 'DONE '` = **13**, of which **6** `START`s are the empty-period junk launches (`sweepL_.cnf`), giving **15 genuine attempts over 12 distinct CNFs**.

**The grade does not move without new data.** The six UNSATs are `\SAT`-grade because no LRAT/LPR was retained, so the CNF encoding itself — a trusted translation of the ant rule — is part of the trust base; two of the six rest on a solver identified only by name; and a box-relative verdict is not a statement about unbounded words. **A paused instrument is not evidence**, and re-reading the same bytes for a fourth round changes nothing.

## 5. What this data cannot support

1. **Not** "no highway of period `P` exists" for any `P`. Every UNSAT is **box-relative**; other drifts and anything outside the box are untouched by construction.
2. **Not** a proof-checked result. All six are `\SAT`-grade.
3. **Not** a statement about `P = 104`, the canonical period. `p104_cpu_cadical.out` is 0 B (never started), `p104_cpu_kissat.out` has 86,150 s of search and **no** `s` line, `p104_parafrost.out` says `s UNKNOWN`. **No verdict exists on any path for 104.**
4. **Not** a statement about the general highway conjecture. The sweep enumerated two black cells of radius ≤ 100 only; `boundary hits = 0` is a property of the 512²/1024² boards, not of `ℤ²`.
5. **Not** a kernel claim, and not foldable into any theorem count. The archive contains no Lean content and no `#print axioms` output.
6. **Not** evidence for or against anything in `research/PREPRINT_V10_DELTA_V9.md`. Nothing in V9 depends on this archive; the `P = 104` word that matters there is the kernel-certified `stdHighwaySE`, not `p104`'s three runs.

The one supported statement keeps its round-24/25/26 wording: *every one of the 816,100,200 unordered pairs of black cells of radius ≤ 100 locks into the standard 104-highway, `100.000000 %`, with `locked other word = locked other drift = timeouts = boundary hits = 0` at all five nested radii* — **enumeration output, not a proof**, and a claim about radius ≤ 100 only.

## 6. The two surviving prose defects in `SUMMARY.md` — re-verified, unchanged

**Why "unchanged" is a measurement here, not an impression:** `SUMMARY.md`'s md5 is byte-identical to the round-26 baseline (§3), so every sentence inside it — including both defects below and the `D7` citation trap — is present **verbatim**. Nothing was re-patched, and nothing was fixed.

**`R23-4` — the `D3` heading is still false for both GPU jobs** (`SUMMARY.md`:366). `sat-logs/P96_parafrost.out` is **51 B** with no search — it **never started**; `P100_parafrost.out` (4,147 B) ends at 3,655 conflicts with **0** `s` lines — **mid-search at shutdown**. The `D3` *body* only offers Kissat evidence; the heading is the defect.

**`R23-5` — the follow-on sentence still contradicts the corrected one two lines above it** (`SUMMARY.md`:401–402): *"…All extremal T_entry values in this archive are already present at R = 64."* False: `213,950` and `210,664` first appear at `R = 80`, and `R = 64`'s top-50 stops at `172,757`. The paragraph now asserts both that the two new pairs entered the top-50 at ranks 8/9 **and**, two lines later, that all extremal values are already present at `R = 64`. **Cite by quotation, never by line number** — `SUMMARY.md` was patched mid-session and line numbers drift.

**`D7` — carried forward unchanged.** The `R = 80` and `R = 100` top-50 tables are byte-identical (`sha1 4a1c3ac0bab5`), so `R = 100` contributes **no new extremal entry delay**; `max T_entry = 248607` is an `R = 64/80` result. A citation trap, not a contradiction.

**Also unchanged and worth stating every round:** the two CaDiCaL verdicts (`P64`, `P74`) rest on a solver identified **only by name** — 16-byte outputs, no banner, no version, no timing — so they are weaker than the four Kissat rows and **cannot be re-attempted from this archive**.

## 7. Explicit UNVERIFIED list

1. **What changed in `scratch-codex/daytona-jobs/` and `scratch-codex/sat-c2c/` at 2026-12-09 23:07** (directory mtimes later than every entry in them — consistent with an entry being removed or renamed away). Not recoverable from here; no output artefact is present now.
2. **The identity/version of the CaDiCaL that produced `P64`/`P74`.** Unresolvable from the archive; would need a re-run.
3. **Whether any box-relative UNSAT holds outside its box.** Open by construction — no `*.cnf` and no proof object are archived.
4. **Host CPU/RAM figures, per-pair `T_entry` median (`9,977` is bucket-consistent only), and the cause of the eight no-verdict jobs.** Carried unchanged from rounds 24–26; the `≈15:24Z` kill cluster still has no recorded cause (no launcher, no dmesg, no `gen_80.log`, no `gen_84.log`).
5. **Whether the host is still provisioned.** The RTX 5090 box is *paused in this archive*; whether it is *alive* is not knowable from a directory tree, and nothing in this digest should be read as claiming either.

## 8. Grade line for any paper sentence that touches this archive

> The Daytona RTX 5090 archive contributes **finite enumeration and solver output only**: one `816,100,200`-pair radius-≤-100 sweep, and a bounded-box SAT campaign with **6 box-relative `s UNSATISFIABLE`** verdicts (4 Kissat, 2 CaDiCaL with no recorded version), 1 `s UNKNOWN`, and 8 jobs with no verdict. **No proof object (LRAT/LPR) was retained, so all six are `\SAT`-grade; no verdict here is a statement about unbounded words, about other drifts, or about the ant's behaviour on arbitrary finite initial sets; and no Lean claim depends on any of it** — the archive corroborates the kernel-certified 104-step seed numerically and contradicts nothing.

*End of round-27 Daytona digest. Nothing was run, downloaded, synced, published or archived by this lane. Delta versus round 26: **zero new GPU data, fourth consecutive zero-data round**; newest data 2026-12-08 23:45:38, newest file 2026-12-09 23:01:51, and the grade stands at `\SAT` because nothing that could move it exists in the archive.*
