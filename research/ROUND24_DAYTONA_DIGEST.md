# Round 24 — Daytona RTX 5090 digest (lane F10, probe + data)

**Files read** (newest first): `SUMMARY.md` (487 lines, 23:01), `DAYTONA_CROSSCHECK_ROUND23.md` (675 lines, 22:56), and the raw logs behind them (`sweep_results.log`, `sat_results.log`, `sat-logs/*.out`). No GPU job ran after `2026-12-08T15:45:46Z`: the two newest files consolidate and audit the 2026-12-07/08 campaign, they add no new data. No `.lean` file was opened, edited or built.

**Round 23 adds no mathematical result.** It is a patch audit of `SUMMARY.md` prose: 13 applied / 3 applied-but-wrong / 1 not applied of 17 items, and it states "NO LEAN CLAIM DEPENDS ON ANYTHING IN THIS FILE". Two of its ten residual items matter if you quote the archive (below).

**What the RTX 5090 runs establish (all finite enumeration; none of it is a proof).**

* Two black cells, radius ≤ 100: all `816,100,200 = C(40,401,2)` unordered pairs classified; `100.000000 %` lock into the standard 104-highway; `locked, other word = locked, other drift = timeouts = boundary hits = 0` in all five nested stages (R = 32…100); top stage 808.9 s and `8.72e12` ant steps.
* The canonical 104-character word is byte-identical in all five stages and (checked here) byte-identical to `StandardHighway.highwayWord`.
* Every locked pair lands in one of the four diagonal drifts `(±2,±2)`, with `(-2,-2)` rising 65.87 → 84.72 → 90.44 → 93.79 → 95.99 % of the stage.
* SAT, fixed box `z ∈ [-10,10]`, `u ∈ [-20,12]`, drift `(-2,-2)`, `--free-start --plain`: **6 `s UNSATISFIABLE`** (P = 50, 62, 64, 70, 74, 80; 85,819 s total), **0 SAT**, **1 `s UNKNOWN`** (P = 104, 85,619 s), **8 jobs with no verdict** (P = 84/88/92/96/100 CPU, 96/100 GPU, 104 CPU).
* Verdict ledger: `grep -H '^s ' sat-logs/*.out` returns exactly 7 lines (6 UNSAT + 1 UNKNOWN). No LRAT/LPR proof object was retained, so these are `\SAT` rows, not `\LR`; the two CaDiCaL verdicts (P = 64, 74) rest on a solver whose version/build/commit is absent from the archive (16-byte outputs).

**Machine-verified vs numeric.** Nothing in this archive is kernel-checked, and no SAT verdict is proof-checked. The UNSATs are box-relative: they do **not** say "no highway of period P exists". The sweep is an enumeration output, so no clock/digest dispute can move it.

**Corroborates (numerically, not by proof).** The Lean-certified seed: `highwayWord`'s `HighwayFrom … 104 (-2,-2)` agrees with `(-2,-2)` being the dominant observed drift, and the sweep's canonical word is that same word. The 100 % result *supports* — does not prove — a two-black-cell highway statement; the Lean side has no such theorem and the general finite-initial-state conjecture stays open.

**Contradicts.** No Lean claim is contradicted. Three scope traps must travel with the numbers: (i) 100 % over radius ≤ 100 is not a `∀` over finite initial sets; (ii) `P = 104` is UNKNOWN here on both paths, which is compatible with the kernel-certified 104-word (existence ≠ SAT-completeness or uniqueness); (iii) the `.14` LRAT-verified diagonal-drift UNSAT ladder (P = 14…38) and this round's census (0 consistent words of any drift for P ≤ 26) agree, but neither implies the other — different predicates, different trust base.

**Explicit internal contradictions (archive prose vs archive logs; no Lean content).**

* `R23-4`: `SUMMARY.md:353` says the eight missing-`DONE` jobs "ran to completion of their budget"; false for `P96_parafrost_gpu`, whose entire output is the 51-byte warning `cannot map to cores/SM` — untested, not failed.
* `R23-5`: `SUMMARY.md:386` says "neither of the two new pairs entered the top 50"; the two new pairs are at ranks 8 and 9, so the follow-on "all extremal `T_entry` values are already present at `R = 64`" is also false.
* `D7` (resolvable, not a contradiction): the `R = 80` and `R = 100` top-50 tables are byte-identical, so `R = 100` contributes **no new extremal entry delay**; cite `248,607` as an R = 64/80 result.
* The `T_entry` median `9,977` is bucket-consistent only (`[5000,10000)`, 5/5) — do not quote it as a per-stage measurement.

**Operational.** Campaign shut down cleanly at `2026-12-08T15:45:46Z`. The archive holds no per-pair data, no `gen_80.log`, no `gen_84.log`, and no launcher or dmesg, so the `≈15:24Z` kill cluster has no recorded cause.
