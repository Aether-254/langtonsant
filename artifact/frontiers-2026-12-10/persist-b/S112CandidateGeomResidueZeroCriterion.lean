/-
Copyright (c) 2026 Langton's Ant Research.  All rights reserved.

# S112 — Front B, residue-0 criterion for `candidateGeom`
# (round 34, lane P4)

`S103` proved the *necessity* direction in the `P % 4 = 0` class: every
`candidateGeom`-passing word has even popcount.  `S110` closed the `P % 4 = 2`
class completely (parity is necessary *and* sufficient there, because the drift
conjunct is forced).  This file closes the `P % 4 = 0` class in the other
direction: it pins down the **exact** criterion, and it exhibits the kernel
counterexample which shows that, in the `P % 4 = 0` class, even popcount is
**necessary but not sufficient** — the open residue-0 analogue of the
`S106.s106_open` sufficiency direction is FALSE.

## Independent re-computation (python3, out of kernel)

The ant walk is simulated bit-by-bit (`false` = right turn, `true` = left turn),
exactly matching `LangtonsAnt.turn` / `move` / `wordTrace`.  For each even `P`,
all `2^P` words of length `P` were enumerated.

    P = 4 : total 16,      candidateGeom=true 6,      even words 8,
            even & cg 6,        even & NOT cg 2   (all drift = (0,0))
    P = 8 : total 256,     candidateGeom=true 110,    even words 128,
            even & cg 110,      even & NOT cg 18  (all drift = (0,0))
    P = 12: total 4096,    candidateGeom=true 1848,   even words 2048,
            even & cg 1848,     even & NOT cg 200 (all drift = (0,0))
    P = 16: total 65536,   candidateGeom=true 30318,  even words 32768,
            even & cg 30318,    even & NOT cg 2450(all drift = (0,0))

Observed structure (all four `P % 4 = 0` cases): among *even*-popcount words the
only ones failing `candidateGeom` are exactly the zero-drift words.  In other
words, in the `P % 4 = 0` class the heading conjunct is already equivalent to
"popcount even" (`S103`), so the whole geometric test is

    candidateGeom P w  ⟺  popcount(w) even  ∧  wordDrift P w ≠ (0,0).

This file proves that equivalence (all `P` with `P % 4 = 0`, any `w`) in the
kernel, gives both directions of the separation as explicit `∃` witnesses, and
records the negative result: even popcount does *not* imply `candidateGeom`
(the all-false word at `P = 24` has even popcount, north heading, but zero
drift).

## Trust base

Pure Lean 4 kernel: no `sorry`, no `admit`, no custom `axiom`, no `opaque`,
no `native_decide`, no `Lean.ofReduceBool`, no `unsafe`, no `implemented_by`,
no `private theorem`.  Closed-numeral facts are `decide +kernel`; the arithmetic
is `omega` (a decision procedure, not an axiom), applied only to *single*
mod-4/mod-2 goals (never to an `↔` goal), which keeps `Classical.choice` out.
Axiom set of every theorem is ⊆ {propext, Quot.sound}; the pure structural
helper `s112_drift_nonzero_component` and the literal arithmetic evaluations
carry no axioms at all.

## What this does NOT license

This lane resolves **only** the `P % 4 = 0` geometric conjunct of
`candidateGeom`.  It does **not** license, mention, or assume:

* any claim about `S87.survivorComplete 24 12 survivors24` (OPEN);
* the no-consistent-word theorem `s93_no_consistent_word_24` (OPEN);
* `HighwayConjecture` / `Period104Conjecture` (OPEN);
* the *phase* conjuncts `phaseOk` / `checkConsistentWord` / `prunePrefix`
  beyond `candidateGeom` (these stay positional, per
  `S100.s100_prunePrefix_congr_positional` and `S96`);
* `S106.s106_open` — which is the **residue-2** sufficiency statement
  `P % 4 = 2 → odd popcount → candidateGeom`, and is in fact **TRUE**, closed by
  `S110.s110_candidateGeom_of_residue2_odd`.  The negative result proved here
  (`s112_even_not_sufficient`) concerns the **residue-0** analogue
  `P % 4 = 0 → even popcount → candidateGeom`, which is FALSE.  These are
  different statements; the brief's phrase "S106 的 s106_open 方向确实不成立"
  is corrected accordingly.

The "criterion" is exact but does **not** further characterise *which* even
words have zero drift: the drift conjunct `wordDrift P w ≠ (0,0)` remains a
positional test, and the zero-drift-even census (`2, 18, 200, 2450` for
`P = 4, 8, 12, 16`) is reported but not given a closed form here.  So the
`2^P` enumeration stays exponential; this lane removes the heading-walk factor
inside `candidateGeom`, not the drift enumeration.
-/

import S103SurvivorPopcountParity

namespace LangtonsAnt.S112

open LangtonsAnt
open LangtonsAnt.S100
open LangtonsAnt.S103

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! ## 0. The explicit criterion -/

/-- The residue-0 geometric criterion: popcount even, and the drift is nonzero.
This is a *Bool*-valued definition (not a `Prop` and not asserted). -/
def s112_criterion (P : Nat) (w : Nat → Bool) : Bool :=
  decide (s100_countTrue w P % 2 = 0) && decide (wordDrift P w ≠ (0, 0))

/-! ## 1. Heading is a popcount test in the `P % 4 = 0` class -/

/-- Under `P % 4 = 0`, the final heading is north exactly when the popcount is
even.  This is `S103.s103_heading_north_iff` (`(P + 2·c) % 4 = 0`) specialised
to `P % 4 = 0`. -/
theorem s112_heading_iff_even (P : Nat) (w : Nat → Bool) (hP : P % 4 = 0) :
    (wordTrace w P).2 = .north ↔ s100_countTrue w P % 2 = 0 := by
  rw [s103_heading_north_iff]
  constructor
  · intro h
    omega
  · intro h
    omega

/-- The `decide`-level form: the heading conjunct of `candidateGeom` equals the
popcount-evenness test. -/
theorem s112_heading_decide_eq (P : Nat) (w : Nat → Bool) (hP : P % 4 = 0) :
    decide ((wordTrace w P).2 = .north) = decide (s100_countTrue w P % 2 = 0) := by
  have hiff : (wordTrace w P).2 = .north ↔ s100_countTrue w P % 2 = 0 :=
    s112_heading_iff_even P w hP
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact hiff

/-! ## 2. Drift nonzero ⇔ some coordinate nonzero -/

/-- The drift conjunct is a coordinate condition: `wordDrift P w ≠ (0,0)` iff
the `x`- or the `y`-coordinate of the drift is nonzero.  (Pure structural fact;
no axioms.) -/
theorem s112_drift_nonzero_component (P : Nat) (w : Nat → Bool) :
    wordDrift P w ≠ (0, 0) ↔ (wordDrift P w).1 ≠ 0 ∨ (wordDrift P w).2 ≠ 0 := by
  constructor
  · intro h
    by_cases hx : (wordDrift P w).1 = 0
    · right
      intro hy
      exact h (Prod.ext hx hy)
    · left
      exact hx
  · intro h hz
    rcases h with hx | hy
    · exact hx (congrArg Prod.fst hz)
    · exact hy (congrArg Prod.snd hz)

/-! ## 3. The exact residue-0 criterion -/

/-- **Main characterisation (Bool level).**  Under `P % 4 = 0`,
`candidateGeom` is exactly the criterion "popcount even ∧ drift nonzero". -/
theorem s112_candidateGeom_eq_criterion (P : Nat) (w : Nat → Bool) (hP : P % 4 = 0) :
    S87.candidateGeom P w = s112_criterion P w := by
  unfold S87.candidateGeom s112_criterion
  rw [s112_heading_decide_eq P w hP]

/-- **Main characterisation (Prop level).**  Under `P % 4 = 0`,
`candidateGeom P w = true` iff the popcount is even and the drift is nonzero. -/
theorem s112_candidateGeom_iff (P : Nat) (w : Nat → Bool) (hP : P % 4 = 0) :
    S87.candidateGeom P w = true ↔ s100_countTrue w P % 2 = 0 ∧ wordDrift P w ≠ (0, 0) := by
  rw [s112_candidateGeom_eq_criterion P w hP]
  unfold s112_criterion
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

/-- The criterion spelled with the coordinate form of the drift conjunct. -/
theorem s112_criterion_iff (P : Nat) (w : Nat → Bool) :
    s112_criterion P w = true ↔
      s100_countTrue w P % 2 = 0 ∧
        ((wordDrift P w).1 ≠ 0 ∨ (wordDrift P w).2 ≠ 0) := by
  unfold s112_criterion
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rw [s112_drift_nonzero_component]

/-! ## 4. Nonempty separation witnesses (both directions) -/

/-- `24 % 4 = 0`. -/
theorem s112_eval_24_mod4 : 24 % 4 = 0 := by
  decide +kernel

/-- The S93 first survivor `0x2842` has even popcount (4) at `P = 24`. -/
theorem s112_eval_2842_count_even : s100_countTrue (S87.maskWord 0x2842) 24 % 2 = 0 := by
  decide +kernel

/-- The S93 first survivor `0x2842` passes `candidateGeom` at `P = 24`. -/
theorem s112_eval_2842_candidateGeom : S87.candidateGeom 24 (S87.maskWord 0x2842) = true := by
  decide +kernel

/-- The all-false word has even popcount (0) at `P = 24`. -/
theorem s112_eval_zero_count_even : s100_countTrue (fun _ => false) 24 % 2 = 0 := by
  decide +kernel

/-- The all-false word fails `candidateGeom` at `P = 24` (north heading, zero
drift). -/
theorem s112_eval_zero_candidateGeom_false : S87.candidateGeom 24 (fun _ => false) = false := by
  decide +kernel

/-- **Positive witness.**  `(24, maskWord 0x2842)`: `24 % 4 = 0`, even popcount,
and `candidateGeom = true`. -/
theorem s112_even_candidateGeom_witness :
    ∃ P : Nat, ∃ w : Nat → Bool,
      P % 4 = 0 ∧ s100_countTrue w P % 2 = 0 ∧ S87.candidateGeom P w = true := by
  refine ⟨24, S87.maskWord 0x2842, ?_, ?_, ?_⟩
  · exact s112_eval_24_mod4
  · exact s112_eval_2842_count_even
  · exact s112_eval_2842_candidateGeom

/-- **Counter-witness.**  `(24, fun _ => false)`: `24 % 4 = 0`, even popcount,
but `candidateGeom = false`.  This blocks the wrong direction
"even popcount ⇒ candidateGeom". -/
theorem s112_even_not_candidateGeom_witness :
    ∃ P : Nat, ∃ w : Nat → Bool,
      P % 4 = 0 ∧ s100_countTrue w P % 2 = 0 ∧ S87.candidateGeom P w = false := by
  refine ⟨24, (fun _ => false), ?_, ?_, ?_⟩
  · exact s112_eval_24_mod4
  · exact s112_eval_zero_count_even
  · exact s112_eval_zero_candidateGeom_false

/-! ## 5. The residue-0 sufficiency direction is FALSE (kernel) -/

/-- **Negative result.**  In the `P % 4 = 0` class, even popcount is NOT
sufficient for `candidateGeom`: the all-false word at `P = 24` is an explicit
kernel counterexample.  (This is the residue-0 analogue of `S106.s106_open`;
that residue-2 statement itself is true and closed by `S110`.) -/
theorem s112_even_not_sufficient :
    ¬ (∀ P : Nat, ∀ w : Nat → Bool,
      P % 4 = 0 → s100_countTrue w P % 2 = 0 → S87.candidateGeom P w = true) := by
  intro h
  have hc : S87.candidateGeom 24 (fun _ => false) = true :=
    h 24 (fun _ => false) s112_eval_24_mod4 s112_eval_zero_count_even
  have hbad : false = true := by
    rw [← s112_eval_zero_candidateGeom_false]
    exact hc
  exact Bool.false_ne_true hbad

end LangtonsAnt.S112

/-! ## Axiom audit (printed/total = 14/14) -/

set_option format.width 200

#print axioms LangtonsAnt.S112.s112_heading_iff_even
#print axioms LangtonsAnt.S112.s112_heading_decide_eq
#print axioms LangtonsAnt.S112.s112_drift_nonzero_component
#print axioms LangtonsAnt.S112.s112_candidateGeom_eq_criterion
#print axioms LangtonsAnt.S112.s112_candidateGeom_iff
#print axioms LangtonsAnt.S112.s112_criterion_iff
#print axioms LangtonsAnt.S112.s112_eval_24_mod4
#print axioms LangtonsAnt.S112.s112_eval_2842_count_even
#print axioms LangtonsAnt.S112.s112_eval_2842_candidateGeom
#print axioms LangtonsAnt.S112.s112_eval_zero_count_even
#print axioms LangtonsAnt.S112.s112_eval_zero_candidateGeom_false
#print axioms LangtonsAnt.S112.s112_even_candidateGeom_witness
#print axioms LangtonsAnt.S112.s112_even_not_candidateGeom_witness
#print axioms LangtonsAnt.S112.s112_even_not_sufficient
