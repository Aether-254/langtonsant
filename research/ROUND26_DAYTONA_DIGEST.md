# Round 26 — Daytona RTX 5090 digest (lane F10, paper/evidence lane)

**Scope and discipline.** Read-only. **No `.lean` file was opened, created, edited, built or imported**; no `lake build`, no `lean`, no GPU job, no network sync, no upload. Only `ls`, `wc`, `stat`, `md5sum`, `cat`, `grep`, `find` and `diff` (read) were used, and the only file this lane wrote besides this one is `research/PREPRINT_V10_DELTA_V8.md`.

---

## 0. Verdict, one line

**Zero new GPU data this round.** The newest artefact in `research/daytona-2026-12-08/` is still `SUMMARY.md` (35,440 B / 487 lines, md5 `1eceb379e12ad347c877b4c8de565a65`, mtime `2026-12-09 23:01:51 +08:00`); `find research/daytona-2026-12-08 -newer …/SUMMARY.md` returns **nothing**, `find … -newermt '2026-12-09 23:02'` returns **nothing**, and every raw log in the archive still carries a **2026-12-08** mtime. Nothing has been written to the archive since the campaign shut down at `2026-12-08T15:45:46Z`.

---

## 1. Every file, newest first — no inflation

| file | size | mtime (+08:00) | what it is | new data? |
| :--- | ---: | :--- | :--- | :-: |
| `SUMMARY.md` | 35,440 B / 487 lines | 2026-12-09 23:01:51 | campaign consolidation + round-23 patch audit trail | **no** — consolidation, not a run |
| `DAYTONA_CROSSCHECK_ROUND23.md` | 45,591 B | 2026-12-09 22:56:32 | prose audit of `SUMMARY.md` | **no** |
| `DAYTONA_CROSSCHECK_ROUND22/21/20/19.md` | 20,709 / 22,883 / 46,168 / 49,088 B | 12-09 22:23 → 19:05 | earlier prose audits | **no** |
| `DAYTONA_CROSSCHECK_2026-12-09.md` | 16,442 B | 2026-12-09 17:00:35 | first prose audit | **no** |
| `sat_results.log` | 3,017 B | 2026-12-08 23:44:42 | SAT job ledger (`START`/`DONE`/`winner`/`elapsed`) | **no** — last write 12-08 |
| `sweep_results.log` | 21,300 B | 2026-12-08 23:44:36 | the only enumeration output (per-stage locked/histogram/top-50) | **no** — no new stage |
| `sat-logs/` (38 files) | 6.2 MiB | newest `P74_cadical.out`, 2026-12-08 23:45:38 | solver transcripts + `gen_*.log` CNF-size logs | **no** |
| `last_sync_attempt.txt` | 21 B | 2026-12-08 23:44:43 | marker `2026-12-08T15:44:43Z` | **no** |
| `DAYTONA_SHUTDOWN_DONE.txt` | 21 B | 2026-12-08 23:45:46 | shutdown stamp — the last moment any job could write | **no** |

**Two Daytona-adjacent trees outside the archive were also checked** (the question is "is there new GPU data", not "is there a new file in one directory"): `scratch-codex/daytona-jobs/` — four files, newest `job4_p96_split.py` at **2026-12-09 10:58**, job drivers only, no output file; and `scratch-codex/sat-c2c/` — newest `c96/PLAN.md` at **2026-12-09 11:00**, whose own first sentence is *"plan only. No solver was run for this deliverable."* Both predate `SUMMARY.md`, so **neither is new this round**. `find . -name results.json -newermt '2026-12-09 23:00'` returns nothing.

---

## 2. Data grading — four classes, never merged

Unchanged from round 25; re-measured here from the raw files (`grep -H '^s ' sat-logs/*.out` returns exactly **7** lines: 6 × `s UNSATISFIABLE`, 1 × `s UNKNOWN`, **0** × `s SATISFIABLE`).

| class | what it is | count | objects |
| :--- | :--- | ---: | :--- |
| **true UNSAT with a proof object (LRAT/LPR)** | machine-checkable refutation certificate | **0** | — `find` for `*lrat*`, `*lpr*`, `*.proof` returns **nothing**; `grep -ric 'lrat\|cake_lpr'` is non-zero only in three markdown files |
| **box-relative UNSAT, no proof object (`\SAT`-grade)** | `s UNSATISFIABLE` under box `z ∈ [−10,10]`, `u ∈ [−20,12]`, drift `(−2,−2)`, `--free-start --plain` | **6** | `P50_kissat` (82,424 B), `P62_kissat` (126,323 B), `P70_kissat` (164,978 B), `P80_kissat` (868,610 B) — Kissat; `P64_cadical` **16 B**, `P74_cadical` **16 B** — CaDiCaL, **build unidentified** (`grep -ic version` = 0 in both) |
| **UNKNOWN** | search ran, no verdict | **1** | `p104_parafrost.out` (119,375 B) `s UNKNOWN` after 85,619 s |
| **no verdict at all** | started and killed, or never started | **8** | CPU: `P84, P88, P92, P96, P100, p104_cpu` (0 `s` lines each); GPU: `P96_parafrost` (**51 B**, `WARNING - cannot map to cores/SM` — *untested*, not failed) and `P100_parafrost` (mid-search, 3,655 conflicts — *unfinished*, not failed) |

Ledger arithmetic re-verified: `grep -c 'START '` = **21**, `grep -c 'DONE '` = **13**, of which **6** `START`s are the empty-period junk launches (`sweepL_.cnf`), giving **15 genuine attempts over 12 distinct CNFs**.

---

## 3. Difference from the round-25 digest: **zero新增**, everything re-verified identical

| check | round-25 digest | this round | same? |
| :--- | :--- | :--- | :-: |
| `SUMMARY.md` size / lines | 35,440 B / 487 | 35,440 B / 487 | **yes** |
| `SUMMARY.md` md5 | not recorded | `1eceb379e12ad347c877b4c8de565a65` | — (new baseline, so the next round can diff) |
| `s`-lines in `sat-logs/*.out` | 7 (6 UNSAT + 1 UNKNOWN) | 7 (6 UNSAT + 1 UNKNOWN) | **yes** |
| `START` / `DONE` | 21 / 13 | 21 / 13 | **yes** |
| files in `sat-logs/` | 38 | 38 | **yes** |
| verdict-file sizes (`P50/62/70/80/64/74/p104/P96`) | 82,424 / 126,323 / 164,978 / 868,610 / 16 / 16 / 119,375 / 51 | identical | **yes** |
| LRAT/LPR object present | none | **none** | **yes** |

**So the delta versus round 25 is: no new stage, no new verdict, no new file, no new solver output, and no proof object.** The digest's content is therefore mostly a re-verification — which is the honest report, not a gap in the lane.

---

## 4. What this data **cannot** support

1. **Not** "no highway of period `P` exists" for any `P`. Every UNSAT is **box-relative**: it says no phase word of that period *and that drift* keeps all cell visits inside `z ∈ [−10,10]`, `u ∈ [−20,12]`. Other drifts, and anything outside the box, are untouched by construction.
2. **Not** a proof-checked result. All six are `\SAT`-grade: no LRAT/LPR was retained, so the CNF encoding itself (a trusted translation from the ant rule) is part of the trust base.
3. **Not** a statement about `P = 104`, the canonical period. `p104_cpu_cadical.out` is 0 B (never started), `p104_cpu_kissat.out` has 86,150 s of search and **no** `s` line, and `p104_parafrost.out` says `s UNKNOWN`. There is **no verdict on any path** for 104.
4. **Not** a statement about the general highway conjecture. The sweep enumerated **two** black cells of radius ≤ 100 only — 3+ black cells, far-separated clusters and unbounded boards are untouched, and `boundary hits = 0` is a property of the 512²/1024² boards, not of `ℤ²`.
5. **Not** a kernel claim, and not foldable into any theorem count. The archive contains no Lean content and no `#print axioms` output. It **corroborates** the kernel-certified 104-step seed (`TwoCellDiagonal.stdHighwaySE`) numerically and **contradicts no Lean claim**.
6. **Not** evidence for or against anything in `research/PREPRINT_V10_DELTA_V8.md`. Nothing in V8 depends on this archive; the `P = 104` word that matters there is the kernel-certified `stdHighwaySE`, not `p104`'s three runs.

The one supported statement keeps its round-24/25 wording: *every one of the 816,100,200 unordered pairs of black cells of radius ≤ 100 locks into the standard 104-highway, `100.000000 %`, with `locked other word = locked other drift = timeouts = boundary hits = 0` at all five nested radii* — **enumeration output, not a proof**, and a claim about radius ≤ 100 only.

---

## 5. The two surviving prose defects in `SUMMARY.md` — re-verified verbatim, with current line numbers

**`R23-4` — the `D3` heading is still false for both GPU jobs** (`SUMMARY.md`:366):

> `### D3 — Eight DONE lines are missing (six Kissat + two ParaFROST GPU) although the solves clearly ran to completion of their budget`

Verified again: `sat-logs/P96_parafrost.out` is **51 B** — one line, `WARNING - cannot map to cores/SM due to unknown SM`, no search — so it **never started**; `P100_parafrost.out` (4,147 B) shows real search ending at 3,655 conflicts with **0** `s` lines, so it was **mid-search at shutdown**, not finished. The `D3` *body* only ever offers Kissat evidence ("while their Kissat output files contain 85,882–87,139 s"); the heading is the defect.

**`R23-5` — the follow-on sentence still contradicts the corrected one two lines above it** (`SUMMARY.md`:401–402):

> `…All extremal T_entry values in this archive are already present at R = 64.`

This is false for the same reason the original clause was: `213,950` and `210,664` first appear at `R = 80`, and `R = 64`'s top-50 stops at `172,757`. The paragraph now asserts (line ~400) that **both** new pairs entered the top-50 at ranks 8/9 *and*, two lines later, that all extremal values are already present at `R = 64`. Note the earlier clause *"neither of the two new pairs entered the top 50"* is **gone** (`grep -c 'neither'` = 0) — that half was fixed in round 23. **Cite these by quotation, never by line number**: `SUMMARY.md` has been patched mid-session and line numbers drift.

**`D7` — carried forward unchanged.** The `R = 80` and `R = 100` top-50 tables are byte-identical (`sha1 4a1c3ac0bab5` for both, 1 occurrence each in `SUMMARY.md`), so `R = 100` contributes **no new extremal entry delay**; `max T_entry = 248607` is an `R = 64/80` result. Not a contradiction, a citation trap.

**Also unchanged and worth stating every round:** the two CaDiCaL verdicts (`P64`, `P74`) rest on a solver identified **only by name** — 16-byte outputs, no banner, no version, no timing — so they are weaker than the four Kissat rows and cannot be re-attempted from this archive.

---

## 6. Explicit UNVERIFIED list

1. **What changed in `scratch-codex/daytona-jobs/` and `scratch-codex/sat-c2c/` at 2026-12-09 23:07** (directory mtimes are later than every entry in them, consistent with an entry being removed or renamed away). Not recoverable from here; no output artefact is present now.
2. **The identity/version of the CaDiCaL that produced `P64`/`P74`.** Unresolvable from the archive; would need a re-run.
3. **Whether any box-relative UNSAT holds outside its box.** Open by construction — no `*.cnf` and no proof object are archived.
4. **Host CPU/RAM figures, per-pair `T_entry` median (`9,977` is bucket-consistent only), and the cause of the eight no-verdict jobs.** Carried unchanged from rounds 24–25; the `≈15:24Z` kill cluster still has no recorded cause (no launcher, no dmesg, no `gen_80.log`, no `gen_84.log`).
5. **Whether the empty round-26 gate file `research/gate-logs-2026-12-09-round26/S87PrunedEnvelopeKernelNoWords.lean.log` (0 bytes, mtime `2026-12-10 01:50`) is a re-gate start or a copy artefact.** Irrelevant to this archive, but noted so no one reads a 0-byte log as a gate.

---

## 7. Grade line for any paper sentence that touches this archive

> The Daytona RTX 5090 archive contributes **finite enumeration and solver output only**: one `816,100,200`-pair radius-≤-100 sweep, and a bounded-box SAT campaign with **6 box-relative `s UNSATISFIABLE`** verdicts (4 Kissat, 2 CaDiCaL with no recorded version), 1 `s UNKNOWN`, and 8 jobs with no verdict. **No proof object (LRAT/LPR) was retained, so all six are `\SAT`-grade; no verdict here is a statement about unbounded words, about other drifts, or about the ant's behaviour on arbitrary finite initial sets; and no Lean claim depends on any of it** — the archive corroborates the kernel-certified 104-step seed numerically and contradicts nothing.

*End of round-26 Daytona digest. Nothing was run, downloaded, synced, published or archived by this lane. Round-26 delta versus round-25: **zero new GPU data**.*
