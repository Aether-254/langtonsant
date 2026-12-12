# ROUND24 — lane F9 (independent audit) — REPORT
Full audit: **`research/AUDIT_ROUND24.md`** (116 lines). This file is a pointer + verdict.

## Verdict
No file contains a **false** theorem. All five are clean on the hard trust boundary: `axiom`/`opaque`/`native_decide`/`implemented_by`/`unsafe`/`sorry` = **0 in code** for every module (comment-stripping tokenizer, CRLF-safe; raw grep confirms all raw hits are docstring prose). The recurring defect is **counting**, not lying.

## AF inflation, measured (AF = `#print axioms` says "does not depend on any axioms")
| module | AF-total | AF-`theorem` | AF-`def`/`abbrev` | substantive | closures claimed / audited |
|---|---|---|---|---|---|
| I88  | 4 | 3 | 1 | 2 | 59 / **59** (0 AF; 44 carry `Classical.choice`) |
| I85  | 5 | **2** (both `rfl`) | **3** (`_open` `Prop`s) | **0** | 52 / **3** |
| I84  | 3 | 3 (2 `rfl` + 1 `decide`) | 0 | **0** | 12 / **3** |
| A290 | 7 | 5 | 2 (`abbrev SC`, `def … : Block`) | 5 | n/a (closed `Prop`s) |
| R133 | 6 (summary says 12 — double-count) | 6 | 0 | 2 | n/a (ground facts) |

## Top 5 inflated claims
1. **I85:2449 / 2460 / 2471** — the round24 summary prints three unproved `def … : Prop := ∀ …` open targets as *"does not depend on any axioms"*. 3 of I85's 5 "axiom-free" results are non-results; unlike the A290/I88/R133 summaries this one has no `axiomfree=` guard.
2. **I85:2481-2482** — the other two are `rfl` restatements of imported `def a84`/`def b84`. I85's substantive axiom-free yield is **0 of 74 theorems**. Honest prose (I85:40-42 "NOT proved, NOT faked"), but the artifact readout is not.
3. **I84:812-813 + I84:284-286** — its whole AF yield is 2 `rfl` + 1 `decide` clause-count, which the docstring itself concedes (I84:22 "COUNTING, NOT completeness"). Yet "This module only closes the 12 classes" (**I84:28**) is **unaudited**: only 3 of 12 closures ever reached `#print axioms`, and all 3 depend on axioms.
4. **I88:3271 + I88:3277** — `def caseI88_closed_count : Nat := 59` followed by `theorem caseI88_closed_count_ok : caseI88_closed_count = 59 := by decide`, i.e. `59 = 59`. Circular, printed in the axiom audit at **I88:3388-3389**, and counted as AF. (The number is true — I independently counted 59 `case88_*` theorems — but the certificate proves nothing.)
5. **R133 summary `axiomfree=12`** — the `.log` holds 44 lines because all 22 names are printed **twice** (inline at R133:174-210 / 287-294 / 364-366 / 395 / 465, plus the audit block **R133:471-492**) ⇒ **6** distinct, of which only 2 are substantive: `r133_interval_adjacency` (**R133:317-319**) proves `37 + 1 = 38 ∧ 42 + 1 = 43 ∧ …` (pure numeral arithmetic), `r133_rank12_at_56` is a `_h56` projection of the boundary leaf (**R133:270-273**), `r133_rank_boundary_jumps` a re-grouping (**R133:302-309**), `r133_cex3_witness` a Round-130 re-export (**R133:390-393**).

## Vacuity
I84(12) + I85(52) = 64 = I88's denominator — a trap, not a match: I84/I85 conclude phi-advance only (0/64 mention `pred84`), while I88's 59 conclude `pred88` membership. Bundles are satisfiable but **64 are never instantiated** in-file; only I88 supplies a witness (1 of 59, `t=4 L=31`). A290 is the only module that self-certifies non-vacuity, inside the definition (A290:400, 403). No `_open` marker is counted as progress by any docstring (I84:23-24, I85:40-42, R133:72-75) — checked, all honest.
