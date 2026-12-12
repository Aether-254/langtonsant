# AUDIT — Round 24, lane F9 (independent, read-only)

Scope: five newest frontier modules. Method: comment-stripping Python tokenizer
(`{- -}` nested, `/- -/`, `--`, CRLF-normalised) — **not** grep — then `#print axioms`
readouts cross-referenced against declaration kind. No `.lean` file touched, no build run.

Definitions, stated so no row is ambiguous:

* **`AF-total`** = names whose `#print axioms` line says *"does not depend on any axioms"*.
* **`AF-thm`** = same, but the declaration is `theorem`/`lemma` → **genuine**.
* **`AF-def`** = same, but the declaration is `def`/`abbrev` → **not progress**. A `def X : Prop := ∀…`
  or `def X : Block := …` is a *term*, not a proof; "depends on no axioms" is vacuous for it.
* `propext`, `Quot.sound`, `Classical.choice` are kernel axioms, so most audited names are
  *not* AF literally. Where a file says "pure kernel" it means "no custom axiom / `sorry`", and
  **that** claim is true in all five files.

## 1. Machine table

| # | module | md5 | lines | `#print axioms` | `axiom`/`opaque`/`native_decide`/`implemented_by`/`unsafe`/`sorry` (code only) | thm+lemma | def/abbrev | AF-total | **AF-thm** | **AF-def** | substantive AF-thm |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | `persist-d/CaseI88Fam16Q6PerClassStepClosures.lean` | `a6b7d333c326b7feea756fbcd148fd89` | 3392 | 65 | **0** | 92 | 12 | 4 | **3** | **1** | **2** |
| 2 | `persist-d/CaseI85SixteenthFamilyExtend.lean` | `3b1589f0fc77802b110fa7d18eaee3e8` | 2498 | 12 | **0** | 74 | 3 | 5 | **2** | **3** | **0** |
| 3 | `persist-d/CaseI84SixteenthFamilyPrefix.lean` | `65d40c2c3cef1582c5f3a4f3cf0a6259` | 827 | 10 | **0** | 35 | 31 | 3 | **3** | **0** | **0** |
| 4 | `persist-a-width/A290WidthTwoHundredAndTwoHundredTwo.lean` | `d6df4682ce3fa7a38d01ec287c0f7f2c` | 746 | 16 | **0** | 62 | 7 | 7 | **5** | **2** | **5** |
| 5 | `persist-c/Round133RankThreeFiniteWindowCertification.lean` | `90a2cec1cb19f84a195353391becec18` | 492 | 44 (22 names ×2) | **0** | 22 | 3 | 6 unique (**not** 12) | **6** | **0** | **2** |

All five files are LF-only (0 CRLF), so no CRLF trap was hit here. Code-token counts are 0 in all five: every raw hit is inside a docstring comment (I84:35-36, A290:35-38, R133:81-82,181), and `sorry` appears only in "never `sorry`d" at R133:370,377.

Audit coverage of the actual closure claims — this is where the gaps are:

| module | closures claimed | closures `#print axioms`-audited | of those AF | never audited |
|---|---|---|---|---|
| I88 | 59 `case88_*` | 59 | **0** | 0 |
| I85 | 52 `case85_*` | **3** (`E_b1_r6`,`W_b0_r1`,`S_b0_r6`) | **0** | **49** |
| I84 | 12 `case84_*` | **3** (`E_b1_r1`,`N_b1_r2`,`S_b1_r4`) | **0** | **9** |

## 2. Vacuity check

| module | headline `∀` shape | hypothesis bundle satisfiable? | in-file witness? |
|---|---|---|---|
| I88 | `case88_* : ∀ {t L}{c}, 4≤t → k88 t L=1 → h1 → h2 → h3 → hleg → pred88 (succ) ∧ phi-adv` | **yes** | **1 of 59** (`witness_E_b1_r1_white_t4`/`_black_t4`, t=4, L=31) |
| I85 | `case85_* : ∀ {t L}{c}, 4≤t → k84 t L=1 → h1 → h2 → h3 → hleg → phi-adv` (**no `pred84` conjunct**) | **yes**, but nothing inhabits it in-file | **NONE** |
| I84 | `case84_* : ∀ {t L}{c}, 4≤t → k84 t L=1 → h1 → h2 → phi-adv` | **yes**, nothing inhabits it | **NONE** |
| A290 | `WidthTwoHundredTower`, closed `Prop`, 7 conjuncts (A290:380-403) | **yes** — the def *self-certifies* non-vacuity: conjuncts 5/7 assert `∃ r, Width 100 r ∧ …` (A290:400) and `∃ B, HalfWidth 100 B ∧ …` (A290:403) | **supplied** |
| R133 | ground statements about concrete `tbBoard`; `r133_master` conjunct 3 `∀ s N, freshLand s N = true → …` | n/a / **yes**, used at `r133_rank12_at_57` | **supplied** |

**Flag.** I84 (12) + I85 (52) = **64**, exactly CaseI88's denominator ("59 of the 64"). This is
a trap, not a correspondence: I84/I85 closures conclude **phi-advance only** (0 of 64 mention
`pred84`), whereas all 59 I88 closures conclude `pred88` membership. The docstrings do say so
(I85:30-31 "the POTENTIAL-ADVANCE half of closure; it deliberately does NOT re-derive the
reachability-predicate membership"), but no summary states that I84+I85 ≠ closed-in-I88's-sense.
No `∀ t` theorem here is used only on an uninhabited hypothesis (bundles are satisfiable), but 64 of them are never *instantiated*, so each is one `t=4` witness away from an undetected vacuity bug — and only I88 took that step.

## 3. `def <name>_open : Prop` inventory

| file:line | name | counted as progress by its own docstring? |
|---|---|---|
| I84:800 | `caseI84_step_open` | **No** — I84:23-24 "the explicitly declared, NOT-proved universal step lemma" |
| I85:2449 | `caseI85_step_open` | **No** — I85:40-42 "stated honestly as Prop below, NOT proved, NOT faked" |
| I85:2460 | `caseI85_no_drift_open` | **No** — same paragraph |
| I85:2471 | `caseI85_q6_full_linear_excess_open` | **No** — same paragraph |
| R133:375 | `rankCapThree_one_open` | **No** — R133:72-75 "bare `Prop` markers … never asserts, implies, or silently weakens" |
| R133:382 | `rankCapThree_two_open` | **No** — same |

Verdict: **no file docstring counts an `_open` marker as progress.** The inflation is not in the prose; it is in the machine readout, where `#print axioms` prints these `Prop`-valued definitions as *"does not depend on any axioms"*, and in the gate summaries that count them.

---

## Top 5 false-or-inflated claims found

**1. I85 — 3 of its 5 "axiom-free" results are unproved `Prop` definitions.**
`research/gate-logs-2026-12-09-round24/CaseI85SixteenthFamilyExtend.summary` prints, verbatim:
`'LangtonsAnt.CaseI85.caseI85_step_open' does not depend on any axioms`, `…caseI85_no_drift_open…`,
`…caseI85_q6_full_linear_excess_open…`. Those are `def … : Prop := ∀ …` at **I85:2449, 2460, 2471**
— the three headline OPEN targets of the family. Unlike the A290/I88/R133 summaries, this one
reports **no `axiomfree=` counter and no guard**, so 5 "axiom-free" reads as 5 results. Truth: 3 non-results.

**2. I85 — the remaining 2 "axiom-free theorems" are `rfl` restatements.**
**I85:2481** `theorem a84_ext_spec (t : Int) : a84 t = 8 * t - 1 := rfl` and **I85:2482**
`b84_ext_spec … := rfl`. These restate `def a84`/`def b84` imported from the prefix module; zero
mathematical content. After (1) and (2), I85's substantive axiom-free yield is **0 of 74 theorems**.

**3. I84 — same pattern; its 3 AF names are definitional/bookkeeping.**
`a84_spec`/`b84_spec` (**I84:812-813**) are `rfl`; `pred84_clause_count` (**I84:284-286**) is `decide`
on a 4-way clause table the file itself defines, and the docstring concedes it (I84:22 "this is
COUNTING, NOT completeness"). So the headline "This module only closes the 12 classes" (**I84:28**)
is **unaudited**: only 3 of the 12 closures were ever passed to `#print axioms`, and all 3 depend
on axioms.

**4. I88 — `caseI88_closed_count_ok` is a tautology, yet it is 1 of only 3 AF theorems.**
**I88:3271** `def caseI88_closed_count : Nat := 59`; **I88:3277**
`theorem caseI88_closed_count_ok : caseI88_closed_count = 59 := by decide` — i.e. `59 = 59`. It is
printed in the axiom audit at **I88:3388-3389** and lands in the `axiomfree=4` bucket. It proves
nothing about the file's content. (I counted `case88_*` theorems independently = **59**, so the
*number* is true — but the certificate is circular.) Inflation-adjacent: **0 of 59** closures are
axiom-free (44 carry `[propext, Classical.choice, Quot.sound]`, 17 `[propext, Quot.sound]`), so the
title "PerClassStepClosures" + "Pure kernel throughout" (**I88:29**) describes a trust base that the
module's own audit shows is not "axiom-free" in the printed sense.

**5. R133 — the summary's `axiomfree=12` is double-counted; true value 6.**
`research/gate-logs-2026-12-09-round23/Round133RankThreeFiniteWindowCertification.summary` states
`axiom_lines=44 axiomfree=12`. The `.log` has 44 lines because **every one of the 22 names is printed
twice** — inline after each theorem (source: R133:174-210, 287-294, 364-366, 395, 465) and again in
the audit block (**R133:471-492**). Distinct AF theorems = **6**, each counted twice. Worse, of
those 6 only **2** are substantive: `r133_rank12_at_56` is a bare projection of
`r133_rank_boundary_leaf` (`_h56`, R133:270-273), `r133_rank_boundary_jumps` is a re-grouping of the
same leaf (R133:302-309), `r133_cex3_witness` is a two-field re-export of Round 130 (R133:390-393),
and **`r133_interval_adjacency` (R133:317-319) proves `37 + 1 = 38 ∧ 42 + 1 = 43 ∧ …`** — pure
numeral arithmetic, axiom-free, counted as a certification rung.

**No claim of a *false* theorem was found in any of the five files.** Every asserted `Prop` is asserted as a theorem and proved; nothing is `sorry`ed, axiomatised, or weakened. The recurring defect is **counting**, not lying: `#print axioms … depends on no axioms` is treated as evidence of
progress when the name is a `def`, a `rfl`, a `_h56` projection, or `37 + 1 = 38`. Weakest-but-honest,
ranked: A290 (self-certifying non-vacuity, accurate trust boundary) > R133 (exemplary open-ledger
prose, inflated counter) > I88 (real closures, zero AF, one circular count) > I84 (honest prefix
framing, 9/12 closures unaudited) > I85 (honest prose, weakest artifact: 5 "axiom-free" = 3 open
markers + 2 `rfl`).
