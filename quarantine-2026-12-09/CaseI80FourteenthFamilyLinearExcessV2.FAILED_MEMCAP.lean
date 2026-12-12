/-
CaseI80FourteenthFamilyLinearExcessV2.lean -- pure-kernel result (decomposed).

Mission.  Prove the 14th disjoint infinite Case I family with a full
linear-in-parameter excess bound:

    Fam14  (r = t - 1, q = 4):  (a, b) = (6t - 1, 5t - 1),  t >= 4

residue `r = b mod (a - b) = t - 1`, quotient `q = 4`.  Disjoint from all
thirteen prior Case I families (Fam1..Fam13), with

    family14_full_linear_excess : 16*t - 4 + 2*((t-1)/2) <= H

i.e. `a + 2b + E(t)` with `E(t) = 2*((t-1)/2) - 1`, top layer
`m = m80 t = 2*((t-1)/2) - 2`, `cap = a + 2b + m`.

V2 fix (proven recipe).  The quarantined CaseI79 hit 94 `(kernel) excessive
memory consumption` errors because `phi79_step` was one giant declaration
(46 successor-table cases in a single `by` block).  V2 splits it into eight
per-(heading, colour) lemmas `phi80_step_<h>_<colour>` and re-assembles
`phi80_step` by `rcases d` / `cases c`.  The potential is linear in the offset
`o` (no offset division): `X = 5o - 5m - 1 - b*j`, `c = -6o + 6m - 2 + a*j`;
the only division is `m = 2*((t-1)/2) - 2` on `t` alone, which omega treats as
an opaque shared atom and cancels, exactly as in CaseI78 (q = 3).

Numerical confirmation: `verify80.py` BFS-checks pred80 / X80 / c80 against the
forward-reachable depth-`cap` graph for t = 4..16 (0 violations).

No `sorry`, no `axiom`, no `native_decide`, no `opaque`, no `unsafe`,
no `implemented_by`.  Pure kernel.
-/

import CaseI43LowerBound
import CaseI74TwelveFamilyMaster

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace CaseI80

open Structural29 Structural30 Structural31 Structural32 Structural33Pot Structural34Q1

/-! ## 1. Parameters, potential and helpers -/

def a80 (t : Int) : Int := 6 * t - 1
def b80 (t : Int) : Int := 5 * t - 1
def m80 (t : Int) : Int := 2 * ((t - 1) / 2) - 2
def cap80 (t : Int) : Int := 16 * t - 3 + m80 t

/-- The band `k = L / b` (`b = 5t - 1`), a step function with linear cuts. -/
def k80 (t L : Int) : Int :=
  if L ≤ 5 * t - 2 then 0
  else if L ≤ 10 * t - 3 then 1
  else if L ≤ 15 * t - 4 then 2
  else 3

/-- The offset `o = L - k*b`. -/
def o80 (t L : Int) : Int := L - k80 t L * b80 t

/-- Piecewise-linear potential `phi = (X(k,o), k + c(k,o))`, a direct
staircase in the offset `o` (run `j` enters via the step size in `o`). -/
def X80 (t k o : Int) : Int :=
  if o ≤ m80 t + 1 then 5 * o - 5 * m80 t - 1
  else if o ≤ m80 t + 2 then (if k ≤ 1 then 5 * o - 5 * m80 t - 1 - (5 * t - 1) else 5 * o - 5 * m80 t - 1)
  else if o ≤ m80 t + 1 + t then 5 * o - 5 * m80 t - 1 - (5 * t - 1)
  else if o ≤ m80 t + 1 + 2 * t then 5 * o - 5 * m80 t - 1 - 2 * (5 * t - 1)
  else if o ≤ m80 t + 1 + 3 * t then 5 * o - 5 * m80 t - 1 - 3 * (5 * t - 1)
  else 5 * o - 5 * m80 t - 1 - 4 * (5 * t - 1)

def c80 (t k o : Int) : Int :=
  if o ≤ m80 t + 1 then -(6) * o + 6 * m80 t - 2
  else if o ≤ m80 t + 2 then (if k ≤ 1 then -(6) * o + 6 * m80 t - 2 + (6 * t - 1) else -(6) * o + 6 * m80 t - 2)
  else if o ≤ m80 t + 1 + t then -(6) * o + 6 * m80 t - 2 + (6 * t - 1)
  else if o ≤ m80 t + 1 + 2 * t then -(6) * o + 6 * m80 t - 2 + 2 * (6 * t - 1)
  else if o ≤ m80 t + 1 + 3 * t then -(6) * o + 6 * m80 t - 2 + 3 * (6 * t - 1)
  else -(6) * o + 6 * m80 t - 2 + 4 * (6 * t - 1)

def phi80 (t L : Int) : Point :=
  (X80 t (k80 t L) (o80 t L), k80 t L + c80 t (k80 t L) (o80 t L))

/-! ## 2. Band, offset, run-index and potential reduction lemmas -/

syntax "k80c" : tactic
macro_rules
  | `(tactic| k80c) => `(tactic| first | omega | rfl | (split <;> all_goals k80c))

theorem k80_r0 {t L : Int} (ht : 3 ≤ t) (h : L ≤ 5 * t - 2) : k80 t L = 0 := by
  simp only [k80]; k80c

theorem k80_r1 {t L : Int} (ht : 3 ≤ t) (h1 : 5 * t - 1 ≤ L) (h2 : L ≤ 10 * t - 3) : k80 t L = 1 := by
  simp only [k80]; k80c

theorem k80_r2 {t L : Int} (ht : 3 ≤ t) (h1 : 10 * t - 2 ≤ L) (h2 : L ≤ 15 * t - 4) : k80 t L = 2 := by
  simp only [k80]; k80c

theorem k80_r3 {t L : Int} (ht : 3 ≤ t) (h1 : 15 * t - 3 ≤ L) : k80 t L = 3 := by
  simp only [k80]; k80c

theorem m80_nonneg {t : Int} (ht : 4 ≤ t) : 0 ≤ m80 t := by
  unfold m80
  have h : 1 ≤ (t - 1) / 2 := (Int.le_ediv_iff_mul_le (by omega : (0:Int) < 2)).2 (by omega)
  omega

theorem m80_le {t : Int} (ht : 4 ≤ t) : m80 t ≤ t - 3 := by
  unfold m80
  have h : (t - 1) / 2 * 2 ≤ t - 1 := Int.ediv_mul_le (t - 1) (by omega : (2:Int) ≠ 0)
  omega

theorem m80_even {t : Int} : ∃ z : Int, m80 t = 2 * z := by
  unfold m80
  refine ⟨(t - 1) / 2 - 1, ?_⟩
  omega

theorem m80_ge {t : Int} (ht : 4 ≤ t) : t - 4 ≤ m80 t := by
  unfold m80
  omega

theorem X80_le {t k o : Int} (ht : 4 ≤ t) (h : o ≤ m80 t + 1) : X80 t k o = 5 * o - 5 * m80 t - 1 := by
  simp [X80, h]

theorem X80_r0hi {t k o : Int} (ht : 4 ≤ t) (hk : 2 ≤ k) (h : o ≤ m80 t + 2) : X80 t k o = 5 * o - 5 * m80 t - 1 := by
  by_cases ho : o ≤ m80 t + 1
  · simp [X80, ho]
  · have ho2 : o = m80 t + 2 := by omega
    have hk1 : ¬ k ≤ 1 := by omega
    simp [X80, ho, ho2, hk1]

theorem X80_r1lo {t k o : Int} (ht : 4 ≤ t) (hk : k ≤ 1) (h1 : t - 1 ≤ o) (h2 : o ≤ m80 t + 1 + t) : X80 t k o = 5 * o - 5 * m80 t - 1 - (5 * t - 1) := by
  have hmle := m80_le ht
  have hneg : ¬ o ≤ m80 t + 1 := by omega
  by_cases ho2 : o ≤ m80 t + 2
  · have ho : o = m80 t + 2 := by omega
    simp [X80, hneg, ho, hk]
  · simp [X80, hneg, ho2, h2]

theorem X80_r1hi {t k o : Int} (ht : 4 ≤ t) (hk : 2 ≤ k) (h1 : t ≤ o) (h2 : o ≤ m80 t + 1 + t) : X80 t k o = 5 * o - 5 * m80 t - 1 - (5 * t - 1) := by
  have hmle := m80_le ht
  have hneg : ¬ o ≤ m80 t + 1 := by omega
  have hneg2 : ¬ o ≤ m80 t + 2 := by omega
  simp [X80, hneg, hneg2, h2]

theorem X80_r2 {t k o : Int} (ht : 4 ≤ t) (h1 : 2 * t - 1 ≤ o) (h2 : o ≤ m80 t + 1 + 2 * t) : X80 t k o = 5 * o - 5 * m80 t - 1 - 2 * (5 * t - 1) := by
  have hmle := m80_le ht
  have hneg : ¬ o ≤ m80 t + 1 := by omega
  have hneg2 : ¬ o ≤ m80 t + 2 := by omega
  have hneg3 : ¬ o ≤ m80 t + 1 + t := by omega
  simp [X80, hneg, hneg2, hneg3, h2]

theorem X80_r3 {t k o : Int} (ht : 4 ≤ t) (h1 : 3 * t - 1 ≤ o) (h2 : o ≤ m80 t + 1 + 3 * t) : X80 t k o = 5 * o - 5 * m80 t - 1 - 3 * (5 * t - 1) := by
  have hmle := m80_le ht
  have hneg : ¬ o ≤ m80 t + 1 := by omega
  have hneg2 : ¬ o ≤ m80 t + 2 := by omega
  have hneg3 : ¬ o ≤ m80 t + 1 + t := by omega
  have hneg4 : ¬ o ≤ m80 t + 1 + 2 * t := by omega
  simp [X80, hneg, hneg2, hneg3, hneg4, h2]

theorem X80_r4 {t k o : Int} (ht : 4 ≤ t) (h1 : 4 * t - 1 ≤ o) (h2 : o ≤ m80 t + 1 + 4 * t) : X80 t k o = 5 * o - 5 * m80 t - 1 - 4 * (5 * t - 1) := by
  have hmle := m80_le ht
  have hneg : ¬ o ≤ m80 t + 1 := by omega
  have hneg2 : ¬ o ≤ m80 t + 2 := by omega
  have hneg3 : ¬ o ≤ m80 t + 1 + t := by omega
  have hneg4 : ¬ o ≤ m80 t + 1 + 2 * t := by omega
  have hneg5 : ¬ o ≤ m80 t + 1 + 3 * t := by omega
  simp [X80, hneg, hneg2, hneg3, hneg4, hneg5]

theorem c80_le {t k o : Int} (ht : 4 ≤ t) (h : o ≤ m80 t + 1) : c80 t k o = -(6) * o + 6 * m80 t - 2 := by
  simp [c80, h]

theorem c80_r0hi {t k o : Int} (ht : 4 ≤ t) (hk : 2 ≤ k) (h : o ≤ m80 t + 2) : c80 t k o = -(6) * o + 6 * m80 t - 2 := by
  by_cases ho : o ≤ m80 t + 1
  · simp [c80, ho]
  · have ho2 : o = m80 t + 2 := by omega
    have hk1 : ¬ k ≤ 1 := by omega
    simp [c80, ho, ho2, hk1]

theorem c80_r1lo {t k o : Int} (ht : 4 ≤ t) (hk : k ≤ 1) (h1 : t - 1 ≤ o) (h2 : o ≤ m80 t + 1 + t) : c80 t k o = -(6) * o + 6 * m80 t - 2 + (6 * t - 1) := by
  have hmle := m80_le ht
  have hneg : ¬ o ≤ m80 t + 1 := by omega
  by_cases ho2 : o ≤ m80 t + 2
  · have ho : o = m80 t + 2 := by omega
    simp [c80, hneg, ho, hk]
  · simp [c80, hneg, ho2, h2]

theorem c80_r1hi {t k o : Int} (ht : 4 ≤ t) (hk : 2 ≤ k) (h1 : t ≤ o) (h2 : o ≤ m80 t + 1 + t) : c80 t k o = -(6) * o + 6 * m80 t - 2 + (6 * t - 1) := by
  have hmle := m80_le ht
  have hneg : ¬ o ≤ m80 t + 1 := by omega
  have hneg2 : ¬ o ≤ m80 t + 2 := by omega
  simp [c80, hneg, hneg2, h2]

theorem c80_r2 {t k o : Int} (ht : 4 ≤ t) (h1 : 2 * t - 1 ≤ o) (h2 : o ≤ m80 t + 1 + 2 * t) : c80 t k o = -(6) * o + 6 * m80 t - 2 + 2 * (6 * t - 1) := by
  have hmle := m80_le ht
  have hneg : ¬ o ≤ m80 t + 1 := by omega
  have hneg2 : ¬ o ≤ m80 t + 2 := by omega
  have hneg3 : ¬ o ≤ m80 t + 1 + t := by omega
  simp [c80, hneg, hneg2, hneg3, h2]

theorem c80_r3 {t k o : Int} (ht : 4 ≤ t) (h1 : 3 * t - 1 ≤ o) (h2 : o ≤ m80 t + 1 + 3 * t) : c80 t k o = -(6) * o + 6 * m80 t - 2 + 3 * (6 * t - 1) := by
  have hmle := m80_le ht
  have hneg : ¬ o ≤ m80 t + 1 := by omega
  have hneg2 : ¬ o ≤ m80 t + 2 := by omega
  have hneg3 : ¬ o ≤ m80 t + 1 + t := by omega
  have hneg4 : ¬ o ≤ m80 t + 1 + 2 * t := by omega
  simp [c80, hneg, hneg2, hneg3, hneg4, h2]

theorem c80_r4 {t k o : Int} (ht : 4 ≤ t) (h1 : 4 * t - 1 ≤ o) (h2 : o ≤ m80 t + 1 + 4 * t) : c80 t k o = -(6) * o + 6 * m80 t - 2 + 4 * (6 * t - 1) := by
  have hmle := m80_le ht
  have hneg : ¬ o ≤ m80 t + 1 := by omega
  have hneg2 : ¬ o ≤ m80 t + 2 := by omega
  have hneg3 : ¬ o ≤ m80 t + 1 + t := by omega
  have hneg4 : ¬ o ≤ m80 t + 1 + 2 * t := by omega
  have hneg5 : ¬ o ≤ m80 t + 1 + 3 * t := by omega
  simp [c80, hneg, hneg2, hneg3, hneg4, hneg5]

/-! ## 3. The reachable-state predicate `pred80` -/

/-! ## 3. The reachable-state predicate `pred80` -/
/-- The reachable states per heading at the top layer `m = m80 t` (`t >= 4`). -/
def pred80 (t L : Int) : Direction → Prop
  | .east => (k80 t L = 1 ∧ 1 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 1 * t) % 2 = 0) ∨ (k80 t L = 1 ∧ 2 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 2 * t) % 2 = 0) ∨ (k80 t L = 1 ∧ 3 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 3 * t) % 2 = 0) ∨ (k80 t L = 1 ∧ 4 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 4 * t) % 2 = 0) ∨ (k80 t L = 2 ∧ 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1))) % 2 = 1) ∨ (k80 t L = 2 ∧ 1 * t + 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1)) + 1 * t) % 2 = 1) ∨ (k80 t L = 2 ∧ 2 * t - 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1)) + 2 * t) % 2 = 1) ∨ (k80 t L = 2 ∧ 3 * t - 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1)) + 3 * t) % 2 = 1) ∨ (k80 t L = 2 ∧ 4 * t - 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1)) + 4 * t) % 2 = 1) ∨ (k80 t L = 3 ∧ 0 ≤ (L - 3 * (5 * t - 1)) ∧ (L - 3 * (5 * t - 1)) ≤ 1 * m80 t + 2 ∧ ((L - 3 * (5 * t - 1))) % 2 = 0) ∨ (k80 t L = 3 ∧ 1 * t ≤ (L - 3 * (5 * t - 1)) ∧ (L - 3 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 3 * (5 * t - 1)) + 1 * t) % 2 = 0)
  | .north => (k80 t L = 1 ∧ 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1))) % 2 = 1) ∨ (k80 t L = 1 ∧ 1 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 1 * t) % 2 = 1) ∨ (k80 t L = 1 ∧ 2 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 2 * t) % 2 = 1) ∨ (k80 t L = 1 ∧ 3 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 3 * t) % 2 = 1) ∨ (k80 t L = 1 ∧ 4 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 4 * t) % 2 = 1) ∨ (k80 t L = 2 ∧ 0 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * m80 t ∧ ((L - 2 * (5 * t - 1))) % 2 = 0) ∨ (k80 t L = 2 ∧ 1 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 1 * t) % 2 = 0) ∨ (k80 t L = 2 ∧ 2 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 2 * t) % 2 = 0) ∨ (k80 t L = 2 ∧ 3 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 3 * t) % 2 = 0) ∨ (k80 t L = 2 ∧ 4 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 4 * t) % 2 = 0) ∨ (k80 t L = 3 ∧ 1 ≤ (L - 3 * (5 * t - 1)) ∧ (L - 3 * (5 * t - 1)) ≤ 1 * m80 t + 1 ∧ ((L - 3 * (5 * t - 1))) % 2 = 1) ∨ (k80 t L = 3 ∧ 1 * t + 1 ≤ (L - 3 * (5 * t - 1)) ∧ (L - 3 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t - 1 ∧ ((L - 3 * (5 * t - 1)) + 1 * t) % 2 = 1)
  | .west => (k80 t L = 0 ∧ 1 ≤ L ∧ L ≤ 1 * m80 t + 1 ∧ (L) % 2 = 1) ∨ (k80 t L = 0 ∧ 1 * t - 1 ≤ L ∧ L ≤ 1 * t + 1 * m80 t + 1 ∧ (L + 1 * t) % 2 = 1) ∨ (k80 t L = 0 ∧ 2 * t - 1 ≤ L ∧ L ≤ 2 * t + 1 * m80 t + 1 ∧ (L + 2 * t) % 2 = 1) ∨ (k80 t L = 0 ∧ 3 * t - 1 ≤ L ∧ L ≤ 3 * t + 1 * m80 t + 1 ∧ (L + 3 * t) % 2 = 1) ∨ (k80 t L = 0 ∧ 4 * t - 1 ≤ L ∧ L ≤ 4 * t + 1 * m80 t + 1 ∧ (L + 4 * t) % 2 = 1) ∨ (k80 t L = 1 ∧ 0 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * m80 t ∧ ((L - 1 * (5 * t - 1))) % 2 = 0) ∨ (k80 t L = 1 ∧ 1 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 1 * t) % 2 = 0) ∨ (k80 t L = 1 ∧ 2 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 2 * t) % 2 = 0) ∨ (k80 t L = 1 ∧ 3 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 3 * t) % 2 = 0) ∨ (k80 t L = 1 ∧ 4 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 4 * t) % 2 = 0) ∨ (k80 t L = 2 ∧ 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * m80 t - 1 ∧ ((L - 2 * (5 * t - 1))) % 2 = 1)
  | .south => (k80 t L = 0 ∧ 0 ≤ L ∧ L ≤ 1 * m80 t ∧ (L) % 2 = 0) ∨ (k80 t L = 0 ∧ 1 * t ≤ L ∧ L ≤ 1 * t + 1 * m80 t ∧ (L + 1 * t) % 2 = 0) ∨ (k80 t L = 0 ∧ 2 * t ≤ L ∧ L ≤ 2 * t + 1 * m80 t ∧ (L + 2 * t) % 2 = 0) ∨ (k80 t L = 0 ∧ 3 * t ≤ L ∧ L ≤ 3 * t + 1 * m80 t ∧ (L + 3 * t) % 2 = 0) ∨ (k80 t L = 0 ∧ 4 * t ≤ L ∧ L ≤ 4 * t + 1 * m80 t ∧ (L + 4 * t) % 2 = 0) ∨ (k80 t L = 1 ∧ 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1))) % 2 = 1) ∨ (k80 t L = 1 ∧ 1 * t + 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 1 * t) % 2 = 1) ∨ (k80 t L = 1 ∧ 2 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 2 * t) % 2 = 1) ∨ (k80 t L = 1 ∧ 3 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 3 * t) % 2 = 1) ∨ (k80 t L = 1 ∧ 4 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 4 * t) % 2 = 1) ∨ (k80 t L = 2 ∧ 0 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * m80 t + 2 ∧ ((L - 2 * (5 * t - 1))) % 2 = 0) ∨ (k80 t L = 2 ∧ 1 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 1 * t) % 2 = 0)



/-! ## 4. One step: closure and the potential recurrence -/
/-- Per-clause lemmas for the one-step potential recurrence. -/

theorem phi80_step_north_white_0 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1))) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 (succPQ (a80 t) (b80 t) (L, .north) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 = addPoint (phi80 t L) (u34 (turn false .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) false = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 1 * t + 1 ≤ (L + (6 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (6 * t - 1) - 2 * (5 * t - 1)) + 1 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 := X80_le (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 := c80_le (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega)
    have hx' : X80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn false .north) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_white_1 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 1 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 1 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 (succPQ (a80 t) (b80 t) (L, .north) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 = addPoint (phi80 t L) (u34 (turn false .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) false = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 2 * t - 1 ≤ (L + (6 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 2 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (6 * t - 1) - 2 * (5 * t - 1)) + 2 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .north) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_white_2 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 2 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 2 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 (succPQ (a80 t) (b80 t) (L, .north) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 = addPoint (phi80 t L) (u34 (turn false .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) false = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 3 * t - 1 ≤ (L + (6 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 2 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (6 * t - 1) - 2 * (5 * t - 1)) + 3 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .north) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_white_3 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 3 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 3 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 (succPQ (a80 t) (b80 t) (L, .north) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 = addPoint (phi80 t L) (u34 (turn false .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) false = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 4 * t - 1 ≤ (L + (6 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 2 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (6 * t - 1) - 2 * (5 * t - 1)) + 4 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .north) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_white_4 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 4 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 4 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 (succPQ (a80 t) (b80 t) (L, .north) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 = addPoint (phi80 t L) (u34 (turn false .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) false = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 3 := k80_r3 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega)
  have h1' : 0 ≤ (L + (6 * t - 1) - 3 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 3 * (5 * t - 1)) ≤ 1 * m80 t + 2 := by omega
  have h3' : ((L + (6 * t - 1) - 3 * (5 * t - 1))) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 3 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 3 ((L + (6 * t - 1) - 3 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 3 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 3 ((L + (6 * t - 1) - 3 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 3 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .north) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_white_5 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 0 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * m80 t ∧ ((L - 2 * (5 * t - 1))) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 (succPQ (a80 t) (b80 t) (L, .north) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 = addPoint (phi80 t L) (u34 (turn false .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) false = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 3 := k80_r3 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega)
  have h1' : 1 * t ≤ (L + (6 * t - 1) - 3 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 3 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t := by omega
  have h3' : ((L + (6 * t - 1) - 3 * (5 * t - 1)) + 1 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 3 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 3 ((L + (6 * t - 1) - 3 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 3 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 3 ((L + (6 * t - 1) - 3 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 3 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn false .north) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_white_6 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 1 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 1 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 (succPQ (a80 t) (b80 t) (L, .north) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 = addPoint (phi80 t L) (u34 (turn false .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) false = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_north_white_7 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 2 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 2 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 (succPQ (a80 t) (b80 t) (L, .north) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 = addPoint (phi80 t L) (u34 (turn false .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) false = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_north_white_8 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 3 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 3 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 (succPQ (a80 t) (b80 t) (L, .north) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 = addPoint (phi80 t L) (u34 (turn false .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) false = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_north_white_9 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 4 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 4 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 (succPQ (a80 t) (b80 t) (L, .north) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 = addPoint (phi80 t L) (u34 (turn false .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) false = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_north_white_10 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 3 ∧ 1 ≤ (L - 3 * (5 * t - 1)) ∧ (L - 3 * (5 * t - 1)) ≤ 1 * m80 t + 1 ∧ ((L - 3 * (5 * t - 1))) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 (succPQ (a80 t) (b80 t) (L, .north) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 = addPoint (phi80 t L) (u34 (turn false .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) false = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_north_white_11 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 3 ∧ 1 * t + 1 ≤ (L - 3 * (5 * t - 1)) ∧ (L - 3 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t - 1 ∧ ((L - 3 * (5 * t - 1)) + 1 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 (succPQ (a80 t) (b80 t) (L, .north) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 = addPoint (phi80 t L) (u34 (turn false .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) false = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega

/-- `phi80_step` case: heading north, colour black. -/


theorem phi80_step_north_black_0 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1))) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 (succPQ (a80 t) (b80 t) (L, .north) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 = addPoint (phi80 t L) (u34 (turn true .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) true = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_north_black_1 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 1 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 1 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 (succPQ (a80 t) (b80 t) (L, .north) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 = addPoint (phi80 t L) (u34 (turn true .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) true = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  by_cases hb : (L - 1 * (5 * t - 1)) = t - 1
  · -- boundary (t - 1): successor leaves the window
    exfalso
    omega
  · -- interior
    have hlt : t ≤ (L - 1 * (5 * t - 1)) := by omega
    have hk' : k80 t (L + (-(6 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega)
    have h1' : 1 ≤ L + (-(6 * t - 1)) := by omega
    have h2' : L + (-(6 * t - 1)) ≤ 1 * m80 t + 1 := by omega
    have h3' : (L + (-(6 * t - 1))) % 2 = 1 := by omega
    refine ⟨?_, ?_⟩
    · exact Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))
    · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
      have ho' : o80 t (L + (-(6 * t - 1))) = L + (-(6 * t - 1)) := by simp [o80, hk', b80]
      have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
      have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
      have hx' : X80 t 0 (L + (-(6 * t - 1))) = 5 * (L + (-(6 * t - 1))) - 5 * m80 t - 1 := X80_le (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega)
      have hc' : c80 t 0 (L + (-(6 * t - 1))) = -(6) * (L + (-(6 * t - 1))) + 6 * m80 t - 2 := c80_le (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega)
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_black_2 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 2 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 2 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 (succPQ (a80 t) (b80 t) (L, .north) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 = addPoint (phi80 t L) (u34 (turn true .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) true = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega)
  have h1' : 1 * t - 1 ≤ L + (-(6 * t - 1)) := by omega
  have h2' : L + (-(6 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 := by omega
  have h3' : (L + (-(6 * t - 1)) + 1 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = L + (-(6 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(6 * t - 1))) = 5 * (L + (-(6 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(6 * t - 1))) = -(6) * (L + (-(6 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn true .north) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_black_3 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 3 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 3 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 (succPQ (a80 t) (b80 t) (L, .north) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 = addPoint (phi80 t L) (u34 (turn true .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) true = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega)
  have h1' : 2 * t - 1 ≤ L + (-(6 * t - 1)) := by omega
  have h2' : L + (-(6 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 := by omega
  have h3' : (L + (-(6 * t - 1)) + 2 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = L + (-(6 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(6 * t - 1))) = 5 * (L + (-(6 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(6 * t - 1))) = -(6) * (L + (-(6 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .north) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_black_4 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 4 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 4 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 (succPQ (a80 t) (b80 t) (L, .north) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 = addPoint (phi80 t L) (u34 (turn true .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) true = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega)
  have h1' : 3 * t - 1 ≤ L + (-(6 * t - 1)) := by omega
  have h2' : L + (-(6 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 := by omega
  have h3' : (L + (-(6 * t - 1)) + 3 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = L + (-(6 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(6 * t - 1))) = 5 * (L + (-(6 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(6 * t - 1))) = -(6) * (L + (-(6 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .north) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_black_5 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 0 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * m80 t ∧ ((L - 2 * (5 * t - 1))) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 (succPQ (a80 t) (b80 t) (L, .north) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 = addPoint (phi80 t L) (u34 (turn true .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) true = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega)
  have h1' : 4 * t - 1 ≤ L + (-(6 * t - 1)) := by omega
  have h2' : L + (-(6 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 := by omega
  have h3' : (L + (-(6 * t - 1)) + 4 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = L + (-(6 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(6 * t - 1))) = 5 * (L + (-(6 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(6 * t - 1))) = -(6) * (L + (-(6 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .north) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_black_6 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 1 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 1 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 (succPQ (a80 t) (b80 t) (L, .north) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 = addPoint (phi80 t L) (u34 (turn true .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) true = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 1 := k80_r1 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 0 ≤ (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) ≤ 1 * m80 t := by omega
  have h3' : ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 1 ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) = 5 * ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) - 5 * m80 t - 1 := X80_le (t := t) (k := 1) (o := (L + (-(6 * t - 1)) - 1 * (5 * t - 1))) ht (by omega)
    have hc' : c80 t 1 ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) = -(6) * ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) + 6 * m80 t - 2 := c80_le (t := t) (k := 1) (o := (L + (-(6 * t - 1)) - 1 * (5 * t - 1))) ht (by omega)
    have hu : u34 (turn true .north) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_black_7 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 2 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 2 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 (succPQ (a80 t) (b80 t) (L, .north) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 = addPoint (phi80 t L) (u34 (turn true .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) true = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 1 := k80_r1 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 1 * t ≤ (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t := by omega
  have h3' : ((L + (-(6 * t - 1)) - 1 * (5 * t - 1)) + 1 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) = 5 * ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 1) (o := (L + (-(6 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 1 ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) = -(6) * ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 1) (o := (L + (-(6 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn true .north) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_black_8 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 3 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 3 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 (succPQ (a80 t) (b80 t) (L, .north) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 = addPoint (phi80 t L) (u34 (turn true .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) true = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 1 := k80_r1 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 2 * t ≤ (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t := by omega
  have h3' : ((L + (-(6 * t - 1)) - 1 * (5 * t - 1)) + 2 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) = 5 * ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 1) (o := (L + (-(6 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 1 ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) = -(6) * ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 1) (o := (L + (-(6 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .north) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_black_9 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 4 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 4 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 (succPQ (a80 t) (b80 t) (L, .north) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 = addPoint (phi80 t L) (u34 (turn true .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) true = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 1 := k80_r1 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 3 * t ≤ (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t := by omega
  have h3' : ((L + (-(6 * t - 1)) - 1 * (5 * t - 1)) + 3 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) = 5 * ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 1) (o := (L + (-(6 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 1 ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) = -(6) * ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 1) (o := (L + (-(6 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .north) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_black_10 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 3 ∧ 1 ≤ (L - 3 * (5 * t - 1)) ∧ (L - 3 * (5 * t - 1)) ≤ 1 * m80 t + 1 ∧ ((L - 3 * (5 * t - 1))) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 (succPQ (a80 t) (b80 t) (L, .north) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 = addPoint (phi80 t L) (u34 (turn true .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) true = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 1 := k80_r1 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 4 * t ≤ (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t := by omega
  have h3' : ((L + (-(6 * t - 1)) - 1 * (5 * t - 1)) + 4 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))))
  · have ho : o80 t L = (L - 3 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 3 ((L - 3 * (5 * t - 1))) = 5 * ((L - 3 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 3) (o := (L - 3 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 3 ((L - 3 * (5 * t - 1))) = -(6) * ((L - 3 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 3) (o := (L - 3 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) = 5 * ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 1) (o := (L + (-(6 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 1 ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) = -(6) * ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 1) (o := (L + (-(6 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .north) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_north_black_11 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 3 ∧ 1 * t + 1 ≤ (L - 3 * (5 * t - 1)) ∧ (L - 3 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t - 1 ∧ ((L - 3 * (5 * t - 1)) + 1 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 (succPQ (a80 t) (b80 t) (L, .north) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 = addPoint (phi80 t L) (u34 (turn true .north)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .north) true = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 2 := k80_r2 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 1 ≤ (L + (-(6 * t - 1)) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (-(6 * t - 1)) - 2 * (5 * t - 1)) ≤ 1 * m80 t - 1 := by omega
  have h3' : ((L + (-(6 * t - 1)) - 2 * (5 * t - 1))) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))))
  · have ho : o80 t L = (L - 3 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = (L + (-(6 * t - 1)) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 3 ((L - 3 * (5 * t - 1))) = 5 * ((L - 3 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 3) (o := (L - 3 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc : c80 t 3 ((L - 3 * (5 * t - 1))) = -(6) * ((L - 3 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 3) (o := (L - 3 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 2 ((L + (-(6 * t - 1)) - 2 * (5 * t - 1))) = 5 * ((L + (-(6 * t - 1)) - 2 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 2) (o := (L + (-(6 * t - 1)) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (-(6 * t - 1)) - 2 * (5 * t - 1))) = -(6) * ((L + (-(6 * t - 1)) - 2 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 2) (o := (L + (-(6 * t - 1)) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .north) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega

/-- `phi80_step` case: heading east, colour white. -/


theorem phi80_step_east_white_0 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 1 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 1 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 (succPQ (a80 t) (b80 t) (L, .east) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 = addPoint (phi80 t L) (u34 (turn false .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) false = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega)
  have h1' : 1 * t ≤ L + (-(5 * t - 1)) := by omega
  have h2' : L + (-(5 * t - 1)) ≤ 1 * t + 1 * m80 t := by omega
  have h3' : (L + (-(5 * t - 1)) + 1 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = L + (-(5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(5 * t - 1))) = 5 * (L + (-(5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(5 * t - 1))) = -(6) * (L + (-(5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn false .east) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_white_1 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 2 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 2 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 (succPQ (a80 t) (b80 t) (L, .east) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 = addPoint (phi80 t L) (u34 (turn false .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) false = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega)
  have h1' : 2 * t ≤ L + (-(5 * t - 1)) := by omega
  have h2' : L + (-(5 * t - 1)) ≤ 2 * t + 1 * m80 t := by omega
  have h3' : (L + (-(5 * t - 1)) + 2 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = L + (-(5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(5 * t - 1))) = 5 * (L + (-(5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(5 * t - 1))) = -(6) * (L + (-(5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .east) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_white_2 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 3 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 3 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 (succPQ (a80 t) (b80 t) (L, .east) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 = addPoint (phi80 t L) (u34 (turn false .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) false = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega)
  have h1' : 3 * t ≤ L + (-(5 * t - 1)) := by omega
  have h2' : L + (-(5 * t - 1)) ≤ 3 * t + 1 * m80 t := by omega
  have h3' : (L + (-(5 * t - 1)) + 3 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = L + (-(5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(5 * t - 1))) = 5 * (L + (-(5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(5 * t - 1))) = -(6) * (L + (-(5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .east) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_white_3 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 4 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 4 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 (succPQ (a80 t) (b80 t) (L, .east) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 = addPoint (phi80 t L) (u34 (turn false .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) false = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega)
  have h1' : 4 * t ≤ L + (-(5 * t - 1)) := by omega
  have h2' : L + (-(5 * t - 1)) ≤ 4 * t + 1 * m80 t := by omega
  have h3' : (L + (-(5 * t - 1)) + 4 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = L + (-(5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(5 * t - 1))) = 5 * (L + (-(5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(5 * t - 1))) = -(6) * (L + (-(5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .east) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_white_4 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1))) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 (succPQ (a80 t) (b80 t) (L, .east) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 = addPoint (phi80 t L) (u34 (turn false .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) false = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 1 := k80_r1 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 1 ≤ (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) ≤ 1 * m80 t + 1 := by omega
  have h3' : ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) = 5 * ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) - 5 * m80 t - 1 := X80_le (t := t) (k := 1) (o := (L + (-(5 * t - 1)) - 1 * (5 * t - 1))) ht (by omega)
    have hc' : c80 t 1 ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) = -(6) * ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) + 6 * m80 t - 2 := c80_le (t := t) (k := 1) (o := (L + (-(5 * t - 1)) - 1 * (5 * t - 1))) ht (by omega)
    have hu : u34 (turn false .east) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_white_5 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 1 * t + 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1)) + 1 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 (succPQ (a80 t) (b80 t) (L, .east) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 = addPoint (phi80 t L) (u34 (turn false .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) false = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 1 := k80_r1 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 1 * t + 1 ≤ (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (-(5 * t - 1)) - 1 * (5 * t - 1)) + 1 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 1 ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) = 5 * ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 1) (o := (L + (-(5 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 1 ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) = -(6) * ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 1) (o := (L + (-(5 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn false .east) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_white_6 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 2 * t - 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1)) + 2 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 (succPQ (a80 t) (b80 t) (L, .east) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 = addPoint (phi80 t L) (u34 (turn false .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) false = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 1 := k80_r1 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 2 * t - 1 ≤ (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (-(5 * t - 1)) - 1 * (5 * t - 1)) + 2 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) = 5 * ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 1) (o := (L + (-(5 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 1 ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) = -(6) * ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 1) (o := (L + (-(5 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .east) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_white_7 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 3 * t - 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1)) + 3 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 (succPQ (a80 t) (b80 t) (L, .east) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 = addPoint (phi80 t L) (u34 (turn false .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) false = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 1 := k80_r1 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 3 * t - 1 ≤ (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (-(5 * t - 1)) - 1 * (5 * t - 1)) + 3 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) = 5 * ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 1) (o := (L + (-(5 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 1 ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) = -(6) * ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 1) (o := (L + (-(5 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .east) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_white_8 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 4 * t - 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1)) + 4 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 (succPQ (a80 t) (b80 t) (L, .east) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 = addPoint (phi80 t L) (u34 (turn false .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) false = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 1 := k80_r1 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 4 * t - 1 ≤ (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (-(5 * t - 1)) - 1 * (5 * t - 1)) + 4 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) = 5 * ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 1) (o := (L + (-(5 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 1 ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) = -(6) * ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 1) (o := (L + (-(5 * t - 1)) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .east) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_white_9 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 3 ∧ 0 ≤ (L - 3 * (5 * t - 1)) ∧ (L - 3 * (5 * t - 1)) ≤ 1 * m80 t + 2 ∧ ((L - 3 * (5 * t - 1))) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 (succPQ (a80 t) (b80 t) (L, .east) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 = addPoint (phi80 t L) (u34 (turn false .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) false = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 2 := k80_r2 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 0 ≤ (L + (-(5 * t - 1)) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (-(5 * t - 1)) - 2 * (5 * t - 1)) ≤ 1 * m80 t + 2 := by omega
  have h3' : ((L + (-(5 * t - 1)) - 2 * (5 * t - 1))) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))))))
  · have ho : o80 t L = (L - 3 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = (L + (-(5 * t - 1)) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 3 ((L - 3 * (5 * t - 1))) = 5 * ((L - 3 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 3) (o := (L - 3 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 3 ((L - 3 * (5 * t - 1))) = -(6) * ((L - 3 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 3) (o := (L - 3 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 2 ((L + (-(5 * t - 1)) - 2 * (5 * t - 1))) = 5 * ((L + (-(5 * t - 1)) - 2 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 2) (o := (L + (-(5 * t - 1)) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (-(5 * t - 1)) - 2 * (5 * t - 1))) = -(6) * ((L + (-(5 * t - 1)) - 2 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 2) (o := (L + (-(5 * t - 1)) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .east) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_white_10 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 3 ∧ 1 * t ≤ (L - 3 * (5 * t - 1)) ∧ (L - 3 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 3 * (5 * t - 1)) + 1 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 (succPQ (a80 t) (b80 t) (L, .east) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 = addPoint (phi80 t L) (u34 (turn false .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) false = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 2 := k80_r2 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 1 * t ≤ (L + (-(5 * t - 1)) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (-(5 * t - 1)) - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t := by omega
  have h3' : ((L + (-(5 * t - 1)) - 2 * (5 * t - 1)) + 1 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))))))
  · have ho : o80 t L = (L - 3 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = (L + (-(5 * t - 1)) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 3 ((L - 3 * (5 * t - 1))) = 5 * ((L - 3 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 3) (o := (L - 3 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc : c80 t 3 ((L - 3 * (5 * t - 1))) = -(6) * ((L - 3 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 3) (o := (L - 3 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 2 ((L + (-(5 * t - 1)) - 2 * (5 * t - 1))) = 5 * ((L + (-(5 * t - 1)) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 2) (o := (L + (-(5 * t - 1)) - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 2 ((L + (-(5 * t - 1)) - 2 * (5 * t - 1))) = -(6) * ((L + (-(5 * t - 1)) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 2) (o := (L + (-(5 * t - 1)) - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn false .east) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega

/-- `phi80_step` case: heading east, colour black. -/


theorem phi80_step_east_black_0 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 1 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 1 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 (succPQ (a80 t) (b80 t) (L, .east) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 = addPoint (phi80 t L) (u34 (turn true .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) true = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 1 * t ≤ (L + (5 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t := by omega
  have h3' : ((L + (5 * t - 1) - 2 * (5 * t - 1)) + 1 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn true .east) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_black_1 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 2 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 2 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 (succPQ (a80 t) (b80 t) (L, .east) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 = addPoint (phi80 t L) (u34 (turn true .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) true = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 2 * t ≤ (L + (5 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 2 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t := by omega
  have h3' : ((L + (5 * t - 1) - 2 * (5 * t - 1)) + 2 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .east) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_black_2 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 3 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 3 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 (succPQ (a80 t) (b80 t) (L, .east) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 = addPoint (phi80 t L) (u34 (turn true .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) true = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 3 * t ≤ (L + (5 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 2 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t := by omega
  have h3' : ((L + (5 * t - 1) - 2 * (5 * t - 1)) + 3 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .east) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_black_3 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 4 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 4 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 (succPQ (a80 t) (b80 t) (L, .east) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 = addPoint (phi80 t L) (u34 (turn true .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) true = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 4 * t ≤ (L + (5 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 2 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t := by omega
  have h3' : ((L + (5 * t - 1) - 2 * (5 * t - 1)) + 4 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .east) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_black_4 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1))) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 (succPQ (a80 t) (b80 t) (L, .east) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 = addPoint (phi80 t L) (u34 (turn true .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) true = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 3 := k80_r3 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega)
  have h1' : 1 ≤ (L + (5 * t - 1) - 3 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 3 * (5 * t - 1)) ≤ 1 * m80 t + 1 := by omega
  have h3' : ((L + (5 * t - 1) - 3 * (5 * t - 1))) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 3 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 3 ((L + (5 * t - 1) - 3 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 3 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 3) (o := (L + (5 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 3 ((L + (5 * t - 1) - 3 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 3 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 3) (o := (L + (5 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .east) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_black_5 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 1 * t + 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1)) + 1 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 (succPQ (a80 t) (b80 t) (L, .east) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 = addPoint (phi80 t L) (u34 (turn true .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) true = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  by_cases hb : (L - 2 * (5 * t - 1)) = m80 t + 1 + t
  · -- boundary (m80 t + 1 + t): successor leaves the window
    exfalso
    omega
  · -- interior
    have hlt : (L - 2 * (5 * t - 1)) ≤ m80 t + 1 + t - 1 := by omega
    have hk' : k80 t (L + (5 * t - 1)) = 3 := k80_r3 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega)
    have h1' : 1 * t + 1 ≤ (L + (5 * t - 1) - 3 * (5 * t - 1)) := by omega
    have h2' : (L + (5 * t - 1) - 3 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t - 1 := by omega
    have h3' : ((L + (5 * t - 1) - 3 * (5 * t - 1)) + 1 * t) % 2 = 1 := by omega
    refine ⟨?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))))))
    · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
      have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 3 * (5 * t - 1)) := by simp [o80, hk', b80]
      have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
      have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
      have hx' : X80 t 3 ((L + (5 * t - 1) - 3 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 3 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 3) (o := (L + (5 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
      have hc' : c80 t 3 ((L + (5 * t - 1) - 3 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 3 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 3) (o := (L + (5 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
      have hu : u34 (turn true .east) = (0, 1) := rfl
      apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_east_black_6 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 2 * t - 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1)) + 2 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 (succPQ (a80 t) (b80 t) (L, .east) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 = addPoint (phi80 t L) (u34 (turn true .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) true = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_east_black_7 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 3 * t - 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1)) + 3 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 (succPQ (a80 t) (b80 t) (L, .east) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 = addPoint (phi80 t L) (u34 (turn true .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) true = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_east_black_8 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 4 * t - 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 ∧ ((L - 2 * (5 * t - 1)) + 4 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 (succPQ (a80 t) (b80 t) (L, .east) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 = addPoint (phi80 t L) (u34 (turn true .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) true = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_east_black_9 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 3 ∧ 0 ≤ (L - 3 * (5 * t - 1)) ∧ (L - 3 * (5 * t - 1)) ≤ 1 * m80 t + 2 ∧ ((L - 3 * (5 * t - 1))) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 (succPQ (a80 t) (b80 t) (L, .east) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 = addPoint (phi80 t L) (u34 (turn true .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) true = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_east_black_10 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 3 ∧ 1 * t ≤ (L - 3 * (5 * t - 1)) ∧ (L - 3 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 3 * (5 * t - 1)) + 1 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 (succPQ (a80 t) (b80 t) (L, .east) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 = addPoint (phi80 t L) (u34 (turn true .east)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .east) true = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega

/-- `phi80_step` case: heading south, colour white. -/


theorem phi80_step_south_white_0 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 0 ≤ L ∧ L ≤ 1 * m80 t ∧ (L) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 (succPQ (a80 t) (b80 t) (L, .south) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 = addPoint (phi80 t L) (u34 (turn false .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) false = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_south_white_1 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 1 * t ≤ L ∧ L ≤ 1 * t + 1 * m80 t ∧ (L + 1 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 (succPQ (a80 t) (b80 t) (L, .south) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 = addPoint (phi80 t L) (u34 (turn false .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) false = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_south_white_2 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 2 * t ≤ L ∧ L ≤ 2 * t + 1 * m80 t ∧ (L + 2 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 (succPQ (a80 t) (b80 t) (L, .south) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 = addPoint (phi80 t L) (u34 (turn false .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) false = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_south_white_3 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 3 * t ≤ L ∧ L ≤ 3 * t + 1 * m80 t ∧ (L + 3 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 (succPQ (a80 t) (b80 t) (L, .south) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 = addPoint (phi80 t L) (u34 (turn false .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) false = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_south_white_4 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 4 * t ≤ L ∧ L ≤ 4 * t + 1 * m80 t ∧ (L + 4 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 (succPQ (a80 t) (b80 t) (L, .south) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 = addPoint (phi80 t L) (u34 (turn false .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) false = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_south_white_5 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1))) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 (succPQ (a80 t) (b80 t) (L, .south) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 = addPoint (phi80 t L) (u34 (turn false .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) false = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_south_white_6 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 1 * t + 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 1 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 (succPQ (a80 t) (b80 t) (L, .south) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 = addPoint (phi80 t L) (u34 (turn false .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) false = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega)
  have h1' : 1 ≤ L + (-(6 * t - 1)) := by omega
  have h2' : L + (-(6 * t - 1)) ≤ 1 * m80 t + 1 := by omega
  have h3' : (L + (-(6 * t - 1))) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = L + (-(6 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(6 * t - 1))) = 5 * (L + (-(6 * t - 1))) - 5 * m80 t - 1 := X80_le (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega)
    have hc' : c80 t 0 (L + (-(6 * t - 1))) = -(6) * (L + (-(6 * t - 1))) + 6 * m80 t - 2 := c80_le (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega)
    have hu : u34 (turn false .south) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_white_7 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 2 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 2 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 (succPQ (a80 t) (b80 t) (L, .south) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 = addPoint (phi80 t L) (u34 (turn false .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) false = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega)
  have h1' : 1 * t - 1 ≤ L + (-(6 * t - 1)) := by omega
  have h2' : L + (-(6 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 := by omega
  have h3' : (L + (-(6 * t - 1)) + 1 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = L + (-(6 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(6 * t - 1))) = 5 * (L + (-(6 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(6 * t - 1))) = -(6) * (L + (-(6 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn false .south) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_white_8 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 3 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 3 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 (succPQ (a80 t) (b80 t) (L, .south) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 = addPoint (phi80 t L) (u34 (turn false .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) false = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega)
  have h1' : 2 * t - 1 ≤ L + (-(6 * t - 1)) := by omega
  have h2' : L + (-(6 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 := by omega
  have h3' : (L + (-(6 * t - 1)) + 2 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = L + (-(6 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(6 * t - 1))) = 5 * (L + (-(6 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(6 * t - 1))) = -(6) * (L + (-(6 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .south) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_white_9 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 4 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 4 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 (succPQ (a80 t) (b80 t) (L, .south) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 = addPoint (phi80 t L) (u34 (turn false .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) false = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega)
  have h1' : 3 * t - 1 ≤ L + (-(6 * t - 1)) := by omega
  have h2' : L + (-(6 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 := by omega
  have h3' : (L + (-(6 * t - 1)) + 3 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = L + (-(6 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(6 * t - 1))) = 5 * (L + (-(6 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(6 * t - 1))) = -(6) * (L + (-(6 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .south) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_white_10 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 0 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * m80 t + 2 ∧ ((L - 2 * (5 * t - 1))) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 (succPQ (a80 t) (b80 t) (L, .south) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 = addPoint (phi80 t L) (u34 (turn false .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) false = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega)
  have h1' : 4 * t - 1 ≤ L + (-(6 * t - 1)) := by omega
  have h2' : L + (-(6 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 := by omega
  have h3' : (L + (-(6 * t - 1)) + 4 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = L + (-(6 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(6 * t - 1))) = 5 * (L + (-(6 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(6 * t - 1))) = -(6) * (L + (-(6 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 0) (o := L + (-(6 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .south) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_white_11 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 1 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 1 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 (succPQ (a80 t) (b80 t) (L, .south) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 = addPoint (phi80 t L) (u34 (turn false .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) false = (L + (-(6 * t - 1)), .west) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(6 * t - 1))) = 1 := k80_r1 (t := t) (L := L + (-(6 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 0 ≤ (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) ≤ 1 * m80 t := by omega
  have h3' : ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(6 * t - 1))) = (L + (-(6 * t - 1)) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 1 ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) = 5 * ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) - 5 * m80 t - 1 := X80_le (t := t) (k := 1) (o := (L + (-(6 * t - 1)) - 1 * (5 * t - 1))) ht (by omega)
    have hc' : c80 t 1 ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) = -(6) * ((L + (-(6 * t - 1)) - 1 * (5 * t - 1))) + 6 * m80 t - 2 := c80_le (t := t) (k := 1) (o := (L + (-(6 * t - 1)) - 1 * (5 * t - 1))) ht (by omega)
    have hu : u34 (turn false .south) = (-1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega

/-- `phi80_step` case: heading south, colour black. -/


theorem phi80_step_south_black_0 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 0 ≤ L ∧ L ≤ 1 * m80 t ∧ (L) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 (succPQ (a80 t) (b80 t) (L, .south) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 = addPoint (phi80 t L) (u34 (turn true .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) true = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 1 := k80_r1 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 1 * t ≤ (L + (6 * t - 1) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t := by omega
  have h3' : ((L + (6 * t - 1) - 1 * (5 * t - 1)) + 1 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))
  · have ho : o80 t L = L := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 0 (L) = 5 * (L) - 5 * m80 t - 1 := X80_le (t := t) (k := 0) (o := L) ht (by omega)
    have hc : c80 t 0 (L) = -(6) * (L) + 6 * m80 t - 2 := c80_le (t := t) (k := 0) (o := L) ht (by omega)
    have hx' : X80 t 1 ((L + (6 * t - 1) - 1 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 1 ((L + (6 * t - 1) - 1 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn true .south) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_black_1 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 1 * t ≤ L ∧ L ≤ 1 * t + 1 * m80 t ∧ (L + 1 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 (succPQ (a80 t) (b80 t) (L, .south) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 = addPoint (phi80 t L) (u34 (turn true .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) true = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 1 := k80_r1 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 2 * t ≤ (L + (6 * t - 1) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t := by omega
  have h3' : ((L + (6 * t - 1) - 1 * (5 * t - 1)) + 2 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))
  · have ho : o80 t L = L := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 0 (L) = 5 * (L) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 0) (o := L) ht (by omega) (by omega) (by omega)
    have hc : c80 t 0 (L) = -(6) * (L) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 0) (o := L) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 1 ((L + (6 * t - 1) - 1 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 1 ((L + (6 * t - 1) - 1 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .south) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_black_2 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 2 * t ≤ L ∧ L ≤ 2 * t + 1 * m80 t ∧ (L + 2 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 (succPQ (a80 t) (b80 t) (L, .south) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 = addPoint (phi80 t L) (u34 (turn true .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) true = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 1 := k80_r1 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 3 * t ≤ (L + (6 * t - 1) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t := by omega
  have h3' : ((L + (6 * t - 1) - 1 * (5 * t - 1)) + 3 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))
  · have ho : o80 t L = L := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 0 (L) = 5 * (L) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
    have hc : c80 t 0 (L) = -(6) * (L) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (6 * t - 1) - 1 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 1 ((L + (6 * t - 1) - 1 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .south) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_black_3 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 3 * t ≤ L ∧ L ≤ 3 * t + 1 * m80 t ∧ (L + 3 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 (succPQ (a80 t) (b80 t) (L, .south) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 = addPoint (phi80 t L) (u34 (turn true .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) true = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 1 := k80_r1 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 4 * t ≤ (L + (6 * t - 1) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t := by omega
  have h3' : ((L + (6 * t - 1) - 1 * (5 * t - 1)) + 4 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))
  · have ho : o80 t L = L := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 0 (L) = 5 * (L) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
    have hc : c80 t 0 (L) = -(6) * (L) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (6 * t - 1) - 1 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 1 ((L + (6 * t - 1) - 1 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .south) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_black_4 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 4 * t ≤ L ∧ L ≤ 4 * t + 1 * m80 t ∧ (L + 4 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 (succPQ (a80 t) (b80 t) (L, .south) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 = addPoint (phi80 t L) (u34 (turn true .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) true = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 1 ≤ (L + (6 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 2 * (5 * t - 1)) ≤ 1 * m80 t + 1 := by omega
  have h3' : ((L + (6 * t - 1) - 2 * (5 * t - 1))) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))
  · have ho : o80 t L = L := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 0 (L) = 5 * (L) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
    have hc : c80 t 0 (L) = -(6) * (L) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
    have hx' : X80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .south) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_black_5 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1))) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 (succPQ (a80 t) (b80 t) (L, .south) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 = addPoint (phi80 t L) (u34 (turn true .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) true = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 1 * t + 1 ≤ (L + (6 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (6 * t - 1) - 2 * (5 * t - 1)) + 1 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 := X80_le (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 := c80_le (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega)
    have hx' : X80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn true .south) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_black_6 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 1 * t + 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 1 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 (succPQ (a80 t) (b80 t) (L, .south) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 = addPoint (phi80 t L) (u34 (turn true .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) true = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 2 * t - 1 ≤ (L + (6 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 2 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (6 * t - 1) - 2 * (5 * t - 1)) + 2 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .south) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_black_7 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 2 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 2 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 (succPQ (a80 t) (b80 t) (L, .south) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 = addPoint (phi80 t L) (u34 (turn true .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) true = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 3 * t - 1 ≤ (L + (6 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 2 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (6 * t - 1) - 2 * (5 * t - 1)) + 3 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .south) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_black_8 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 3 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 3 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 (succPQ (a80 t) (b80 t) (L, .south) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 = addPoint (phi80 t L) (u34 (turn true .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) true = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 4 * t - 1 ≤ (L + (6 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 2 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (6 * t - 1) - 2 * (5 * t - 1)) + 4 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (6 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .south) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_black_9 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 4 * t - 1 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 ∧ ((L - 1 * (5 * t - 1)) + 4 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 (succPQ (a80 t) (b80 t) (L, .south) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 = addPoint (phi80 t L) (u34 (turn true .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) true = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (6 * t - 1)) = 3 := k80_r3 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega)
  have h1' : 0 ≤ (L + (6 * t - 1) - 3 * (5 * t - 1)) := by omega
  have h2' : (L + (6 * t - 1) - 3 * (5 * t - 1)) ≤ 1 * m80 t + 2 := by omega
  have h3' : ((L + (6 * t - 1) - 3 * (5 * t - 1))) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 3 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 3 ((L + (6 * t - 1) - 3 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 3 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 3 ((L + (6 * t - 1) - 3 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 3 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .south) = (1, 0) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_black_10 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 0 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * m80 t + 2 ∧ ((L - 2 * (5 * t - 1))) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 (succPQ (a80 t) (b80 t) (L, .south) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 = addPoint (phi80 t L) (u34 (turn true .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) true = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  by_cases hb : (L - 2 * (5 * t - 1)) = m80 t + 2
  · -- boundary (m80 t + 2): successor leaves the window
    exfalso
    omega
  · -- interior
    have hlt : (L - 2 * (5 * t - 1)) ≤ m80 t + 2 - 1 := by omega
    have hk' : k80 t (L + (6 * t - 1)) = 3 := k80_r3 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega)
    have h1' : 1 * t ≤ (L + (6 * t - 1) - 3 * (5 * t - 1)) := by omega
    have h2' : (L + (6 * t - 1) - 3 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t := by omega
    have h3' : ((L + (6 * t - 1) - 3 * (5 * t - 1)) + 1 * t) % 2 = 0 := by omega
    refine ⟨?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))))
    · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
      have ho' : o80 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 3 * (5 * t - 1)) := by simp [o80, hk', b80]
      have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
      have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
      have hx' : X80 t 3 ((L + (6 * t - 1) - 3 * (5 * t - 1))) = 5 * ((L + (6 * t - 1) - 3 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
      have hc' : c80 t 3 ((L + (6 * t - 1) - 3 * (5 * t - 1))) = -(6) * ((L + (6 * t - 1) - 3 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
      have hu : u34 (turn true .south) = (1, 0) := rfl
      apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_south_black_11 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 1 * t ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 2 * (5 * t - 1)) + 1 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 (succPQ (a80 t) (b80 t) (L, .south) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 = addPoint (phi80 t L) (u34 (turn true .south)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .south) true = (L + (6 * t - 1), .east) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega

/-- `phi80_step` case: heading west, colour white. -/


theorem phi80_step_west_white_0 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 1 ≤ L ∧ L ≤ 1 * m80 t + 1 ∧ (L) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 (succPQ (a80 t) (b80 t) (L, .west) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 = addPoint (phi80 t L) (u34 (turn false .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) false = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 1 := k80_r1 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 1 ≤ (L + (5 * t - 1) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 1 * (5 * t - 1)) ≤ 1 * m80 t + 1 := by omega
  have h3' : ((L + (5 * t - 1) - 1 * (5 * t - 1))) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))
  · have ho : o80 t L = L := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 0 (L) = 5 * (L) - 5 * m80 t - 1 := X80_le (t := t) (k := 0) (o := L) ht (by omega)
    have hc : c80 t 0 (L) = -(6) * (L) + 6 * m80 t - 2 := c80_le (t := t) (k := 0) (o := L) ht (by omega)
    have hx' : X80 t 1 ((L + (5 * t - 1) - 1 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 1 * (5 * t - 1))) - 5 * m80 t - 1 := X80_le (t := t) (k := 1) (o := (L + (5 * t - 1) - 1 * (5 * t - 1))) ht (by omega)
    have hc' : c80 t 1 ((L + (5 * t - 1) - 1 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 1 * (5 * t - 1))) + 6 * m80 t - 2 := c80_le (t := t) (k := 1) (o := (L + (5 * t - 1) - 1 * (5 * t - 1))) ht (by omega)
    have hu : u34 (turn false .west) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_white_1 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 1 * t - 1 ≤ L ∧ L ≤ 1 * t + 1 * m80 t + 1 ∧ (L + 1 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 (succPQ (a80 t) (b80 t) (L, .west) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 = addPoint (phi80 t L) (u34 (turn false .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) false = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 1 := k80_r1 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 1 * t - 1 ≤ (L + (5 * t - 1) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (5 * t - 1) - 1 * (5 * t - 1)) + 1 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))
  · have ho : o80 t L = L := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 0 (L) = 5 * (L) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 0) (o := L) ht (by omega) (by omega) (by omega)
    have hc : c80 t 0 (L) = -(6) * (L) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 0) (o := L) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 1 ((L + (5 * t - 1) - 1 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 1) (o := (L + (5 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 1 ((L + (5 * t - 1) - 1 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 1) (o := (L + (5 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn false .west) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_white_2 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 2 * t - 1 ≤ L ∧ L ≤ 2 * t + 1 * m80 t + 1 ∧ (L + 2 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 (succPQ (a80 t) (b80 t) (L, .west) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 = addPoint (phi80 t L) (u34 (turn false .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) false = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 1 := k80_r1 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 2 * t - 1 ≤ (L + (5 * t - 1) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (5 * t - 1) - 1 * (5 * t - 1)) + 2 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))
  · have ho : o80 t L = L := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 0 (L) = 5 * (L) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
    have hc : c80 t 0 (L) = -(6) * (L) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (5 * t - 1) - 1 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 1) (o := (L + (5 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 1 ((L + (5 * t - 1) - 1 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 1) (o := (L + (5 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .west) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_white_3 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 3 * t - 1 ≤ L ∧ L ≤ 3 * t + 1 * m80 t + 1 ∧ (L + 3 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 (succPQ (a80 t) (b80 t) (L, .west) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 = addPoint (phi80 t L) (u34 (turn false .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) false = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 1 := k80_r1 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 3 * t - 1 ≤ (L + (5 * t - 1) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (5 * t - 1) - 1 * (5 * t - 1)) + 3 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))
  · have ho : o80 t L = L := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 0 (L) = 5 * (L) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
    have hc : c80 t 0 (L) = -(6) * (L) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (5 * t - 1) - 1 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 1) (o := (L + (5 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 1 ((L + (5 * t - 1) - 1 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 1) (o := (L + (5 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .west) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_white_4 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 4 * t - 1 ≤ L ∧ L ≤ 4 * t + 1 * m80 t + 1 ∧ (L + 4 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 (succPQ (a80 t) (b80 t) (L, .west) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 = addPoint (phi80 t L) (u34 (turn false .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) false = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 1 := k80_r1 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 4 * t - 1 ≤ (L + (5 * t - 1) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t + 1 := by omega
  have h3' : ((L + (5 * t - 1) - 1 * (5 * t - 1)) + 4 * t) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))
  · have ho : o80 t L = L := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 0 (L) = 5 * (L) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
    have hc : c80 t 0 (L) = -(6) * (L) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (5 * t - 1) - 1 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 1) (o := (L + (5 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 1 ((L + (5 * t - 1) - 1 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 1) (o := (L + (5 * t - 1) - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .west) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_white_5 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 0 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * m80 t ∧ ((L - 1 * (5 * t - 1))) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 (succPQ (a80 t) (b80 t) (L, .west) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 = addPoint (phi80 t L) (u34 (turn false .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) false = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 0 ≤ (L + (5 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 2 * (5 * t - 1)) ≤ 1 * m80 t := by omega
  have h3' : ((L + (5 * t - 1) - 2 * (5 * t - 1))) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 := X80_le (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 := c80_le (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega)
    have hx' : X80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .west) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_white_6 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 1 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 1 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 (succPQ (a80 t) (b80 t) (L, .west) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 = addPoint (phi80 t L) (u34 (turn false .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) false = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 1 * t ≤ (L + (5 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 2 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t := by omega
  have h3' : ((L + (5 * t - 1) - 2 * (5 * t - 1)) + 1 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1hi (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1hi (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn false .west) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_white_7 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 2 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 2 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 (succPQ (a80 t) (b80 t) (L, .west) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 = addPoint (phi80 t L) (u34 (turn false .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) false = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 2 * t ≤ (L + (5 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 2 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t := by omega
  have h3' : ((L + (5 * t - 1) - 2 * (5 * t - 1)) + 2 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .west) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_white_8 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 3 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 3 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 (succPQ (a80 t) (b80 t) (L, .west) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 = addPoint (phi80 t L) (u34 (turn false .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) false = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 3 * t ≤ (L + (5 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 2 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t := by omega
  have h3' : ((L + (5 * t - 1) - 2 * (5 * t - 1)) + 3 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .west) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_white_9 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 4 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 4 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 (succPQ (a80 t) (b80 t) (L, .west) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 = addPoint (phi80 t L) (u34 (turn false .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) false = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 2 := k80_r2 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega) (by omega)
  have h1' : 4 * t ≤ (L + (5 * t - 1) - 2 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 2 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t := by omega
  have h3' : ((L + (5 * t - 1) - 2 * (5 * t - 1)) + 4 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 2 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 2 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 2 ((L + (5 * t - 1) - 2 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 2 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 2) (o := (L + (5 * t - 1) - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .west) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_white_10 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * m80 t - 1 ∧ ((L - 2 * (5 * t - 1))) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 (succPQ (a80 t) (b80 t) (L, .west) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 = addPoint (phi80 t L) (u34 (turn false .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) false = (L + (5 * t - 1), .north) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (5 * t - 1)) = 3 := k80_r3 (t := t) (L := L + (5 * t - 1)) (by omega) (by omega)
  have h1' : 1 ≤ (L + (5 * t - 1) - 3 * (5 * t - 1)) := by omega
  have h2' : (L + (5 * t - 1) - 3 * (5 * t - 1)) ≤ 1 * m80 t + 1 := by omega
  have h3' : ((L + (5 * t - 1) - 3 * (5 * t - 1))) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (5 * t - 1)) = (L + (5 * t - 1) - 3 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 3 ((L + (5 * t - 1) - 3 * (5 * t - 1))) = 5 * ((L + (5 * t - 1) - 3 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 3) (o := (L + (5 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 3 ((L + (5 * t - 1) - 3 * (5 * t - 1))) = -(6) * ((L + (5 * t - 1) - 3 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 3) (o := (L + (5 * t - 1) - 3 * (5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn false .west) = (0, 1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega

/-- `phi80_step` case: heading west, colour black. -/


theorem phi80_step_west_black_0 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 1 ≤ L ∧ L ≤ 1 * m80 t + 1 ∧ (L) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 (succPQ (a80 t) (b80 t) (L, .west) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 = addPoint (phi80 t L) (u34 (turn true .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) true = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_west_black_1 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 1 * t - 1 ≤ L ∧ L ≤ 1 * t + 1 * m80 t + 1 ∧ (L + 1 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 (succPQ (a80 t) (b80 t) (L, .west) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 = addPoint (phi80 t L) (u34 (turn true .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) true = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_west_black_2 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 2 * t - 1 ≤ L ∧ L ≤ 2 * t + 1 * m80 t + 1 ∧ (L + 2 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 (succPQ (a80 t) (b80 t) (L, .west) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 = addPoint (phi80 t L) (u34 (turn true .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) true = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_west_black_3 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 3 * t - 1 ≤ L ∧ L ≤ 3 * t + 1 * m80 t + 1 ∧ (L + 3 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 (succPQ (a80 t) (b80 t) (L, .west) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 = addPoint (phi80 t L) (u34 (turn true .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) true = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_west_black_4 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 0 ∧ 4 * t - 1 ≤ L ∧ L ≤ 4 * t + 1 * m80 t + 1 ∧ (L + 4 * t) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 (succPQ (a80 t) (b80 t) (L, .west) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 = addPoint (phi80 t L) (u34 (turn true .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) true = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  exfalso
  omega


theorem phi80_step_west_black_5 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 0 ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * m80 t ∧ ((L - 1 * (5 * t - 1))) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 (succPQ (a80 t) (b80 t) (L, .west) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 = addPoint (phi80 t L) (u34 (turn true .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) true = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega)
  have h1' : 0 ≤ L + (-(5 * t - 1)) := by omega
  have h2' : L + (-(5 * t - 1)) ≤ 1 * m80 t := by omega
  have h3' : (L + (-(5 * t - 1))) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = L + (-(5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 := X80_le (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 := c80_le (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega)
    have hx' : X80 t 0 (L + (-(5 * t - 1))) = 5 * (L + (-(5 * t - 1))) - 5 * m80 t - 1 := X80_le (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega)
    have hc' : c80 t 0 (L + (-(5 * t - 1))) = -(6) * (L + (-(5 * t - 1))) + 6 * m80 t - 2 := c80_le (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega)
    have hu : u34 (turn true .west) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_black_6 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 1 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 1 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 1 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 (succPQ (a80 t) (b80 t) (L, .west) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 = addPoint (phi80 t L) (u34 (turn true .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) true = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega)
  have h1' : 1 * t ≤ L + (-(5 * t - 1)) := by omega
  have h2' : L + (-(5 * t - 1)) ≤ 1 * t + 1 * m80 t := by omega
  have h3' : (L + (-(5 * t - 1)) + 1 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = L + (-(5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(5 * t - 1))) = 5 * (L + (-(5 * t - 1))) - 5 * m80 t - 1 - (5 * t - 1) := X80_r1lo (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(5 * t - 1))) = -(6) * (L + (-(5 * t - 1))) + 6 * m80 t - 2 + (6 * t - 1) := c80_r1lo (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega) (by omega)
    have hu : u34 (turn true .west) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_black_7 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 2 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 2 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 2 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 (succPQ (a80 t) (b80 t) (L, .west) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 = addPoint (phi80 t L) (u34 (turn true .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) true = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega)
  have h1' : 2 * t ≤ L + (-(5 * t - 1)) := by omega
  have h2' : L + (-(5 * t - 1)) ≤ 2 * t + 1 * m80 t := by omega
  have h3' : (L + (-(5 * t - 1)) + 2 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = L + (-(5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(5 * t - 1))) = 5 * (L + (-(5 * t - 1))) - 5 * m80 t - 1 - 2 * (5 * t - 1) := X80_r2 (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(5 * t - 1))) = -(6) * (L + (-(5 * t - 1))) + 6 * m80 t - 2 + 2 * (6 * t - 1) := c80_r2 (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .west) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_black_8 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 3 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 3 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 3 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 (succPQ (a80 t) (b80 t) (L, .west) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 = addPoint (phi80 t L) (u34 (turn true .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) true = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega)
  have h1' : 3 * t ≤ L + (-(5 * t - 1)) := by omega
  have h2' : L + (-(5 * t - 1)) ≤ 3 * t + 1 * m80 t := by omega
  have h3' : (L + (-(5 * t - 1)) + 3 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = L + (-(5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(5 * t - 1))) = 5 * (L + (-(5 * t - 1))) - 5 * m80 t - 1 - 3 * (5 * t - 1) := X80_r3 (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(5 * t - 1))) = -(6) * (L + (-(5 * t - 1))) + 6 * m80 t - 2 + 3 * (6 * t - 1) := c80_r3 (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .west) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_black_9 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 1 ∧ 4 * t ≤ (L - 1 * (5 * t - 1)) ∧ (L - 1 * (5 * t - 1)) ≤ 4 * t + 1 * m80 t ∧ ((L - 1 * (5 * t - 1)) + 4 * t) % 2 = 0))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 (succPQ (a80 t) (b80 t) (L, .west) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 = addPoint (phi80 t L) (u34 (turn true .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) true = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 0 := k80_r0 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega)
  have h1' : 4 * t ≤ L + (-(5 * t - 1)) := by omega
  have h2' : L + (-(5 * t - 1)) ≤ 4 * t + 1 * m80 t := by omega
  have h3' : (L + (-(5 * t - 1)) + 4 * t) % 2 = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3'))))))))
  · have ho : o80 t L = (L - 1 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = L + (-(5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 1 ((L - 1 * (5 * t - 1))) = 5 * ((L - 1 * (5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 1 ((L - 1 * (5 * t - 1))) = -(6) * ((L - 1 * (5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 1) (o := (L - 1 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 0 (L + (-(5 * t - 1))) = 5 * (L + (-(5 * t - 1))) - 5 * m80 t - 1 - 4 * (5 * t - 1) := X80_r4 (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega)
    have hc' : c80 t 0 (L + (-(5 * t - 1))) = -(6) * (L + (-(5 * t - 1))) + 6 * m80 t - 2 + 4 * (6 * t - 1) := c80_r4 (t := t) (k := 0) (o := L + (-(5 * t - 1))) ht (by omega) (by omega)
    have hu : u34 (turn true .west) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega


theorem phi80_step_west_black_10 {t L : Int} (ht : 4 ≤ t)
    (h : (k80 t L = 2 ∧ 1 ≤ (L - 2 * (5 * t - 1)) ∧ (L - 2 * (5 * t - 1)) ≤ 1 * m80 t - 1 ∧ ((L - 2 * (5 * t - 1))) % 2 = 1))
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 (succPQ (a80 t) (b80 t) (L, .west) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 = addPoint (phi80 t L) (u34 (turn true .west)) := by
  have hsuc : succPQ (a80 t) (b80 t) (L, .west) true = (L + (-(5 * t - 1)), .south) := rfl
  rw [hsuc] at hleg ⊢
  simp only [cap80] at hleg
  have hmle : m80 t ≤ t - 3 := m80_le ht
  have hmge : 0 ≤ m80 t := m80_nonneg ht
  obtain ⟨ze, hme⟩ := m80_even (t := t)
  rcases h with ⟨hk, h1, h2, h3⟩
  have hk' : k80 t (L + (-(5 * t - 1))) = 1 := k80_r1 (t := t) (L := L + (-(5 * t - 1))) (by omega) (by omega) (by omega)
  have h1' : 1 ≤ (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) := by omega
  have h2' : (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) ≤ 1 * m80 t + 1 := by omega
  have h3' : ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' (h3')))))))))
  · have ho : o80 t L = (L - 2 * (5 * t - 1)) := by simp [o80, hk, b80]
    have ho' : o80 t (L + (-(5 * t - 1))) = (L + (-(5 * t - 1)) - 1 * (5 * t - 1)) := by simp [o80, hk', b80]
    have hx : X80 t 2 ((L - 2 * (5 * t - 1))) = 5 * ((L - 2 * (5 * t - 1))) - 5 * m80 t - 1 := X80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hc : c80 t 2 ((L - 2 * (5 * t - 1))) = -(6) * ((L - 2 * (5 * t - 1))) + 6 * m80 t - 2 := c80_r0hi (t := t) (k := 2) (o := (L - 2 * (5 * t - 1))) ht (by omega) (by omega)
    have hx' : X80 t 1 ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) = 5 * ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) - 5 * m80 t - 1 := X80_le (t := t) (k := 1) (o := (L + (-(5 * t - 1)) - 1 * (5 * t - 1))) ht (by omega)
    have hc' : c80 t 1 ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) = -(6) * ((L + (-(5 * t - 1)) - 1 * (5 * t - 1))) + 6 * m80 t - 2 := c80_le (t := t) (k := 1) (o := (L + (-(5 * t - 1)) - 1 * (5 * t - 1))) ht (by omega)
    have hu : u34 (turn true .west) = (0, -1) := rfl
    apply Prod.ext <;> simp only [phi80, hk, hk', ho, ho', hx, hx', hc, hc', hu, addPoint] <;> omega

/-! ## 5. No drift at depth `cap80 t` and the main theorem -/

/-- **The step lemma.**  Every legal successor of a `pred80` state inside the
window `[0, cap80 t]` is again a `pred80` state, and the potential advances by
exactly the unit displacement of the new heading. -/


theorem phi80_step_north_white {t L : Int} (ht : 4 ≤ t) (hs : pred80 t L .north)
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 (succPQ (a80 t) (b80 t) (L, .north) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) false).1 = addPoint (phi80 t L) (u34 (turn false .north)) := by
  simp only [pred80] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h
  · exact phi80_step_north_white_0 ht h hleg
  · exact phi80_step_north_white_1 ht h hleg
  · exact phi80_step_north_white_2 ht h hleg
  · exact phi80_step_north_white_3 ht h hleg
  · exact phi80_step_north_white_4 ht h hleg
  · exact phi80_step_north_white_5 ht h hleg
  · exact phi80_step_north_white_6 ht h hleg
  · exact phi80_step_north_white_7 ht h hleg
  · exact phi80_step_north_white_8 ht h hleg
  · exact phi80_step_north_white_9 ht h hleg
  · exact phi80_step_north_white_10 ht h hleg
  · exact phi80_step_north_white_11 ht h hleg


theorem phi80_step_north_black {t L : Int} (ht : 4 ≤ t) (hs : pred80 t L .north)
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .north) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .north) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 (succPQ (a80 t) (b80 t) (L, .north) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .north) true).1 = addPoint (phi80 t L) (u34 (turn true .north)) := by
  simp only [pred80] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h
  · exact phi80_step_north_black_0 ht h hleg
  · exact phi80_step_north_black_1 ht h hleg
  · exact phi80_step_north_black_2 ht h hleg
  · exact phi80_step_north_black_3 ht h hleg
  · exact phi80_step_north_black_4 ht h hleg
  · exact phi80_step_north_black_5 ht h hleg
  · exact phi80_step_north_black_6 ht h hleg
  · exact phi80_step_north_black_7 ht h hleg
  · exact phi80_step_north_black_8 ht h hleg
  · exact phi80_step_north_black_9 ht h hleg
  · exact phi80_step_north_black_10 ht h hleg
  · exact phi80_step_north_black_11 ht h hleg


theorem phi80_step_east_white {t L : Int} (ht : 4 ≤ t) (hs : pred80 t L .east)
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 (succPQ (a80 t) (b80 t) (L, .east) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) false).1 = addPoint (phi80 t L) (u34 (turn false .east)) := by
  simp only [pred80] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h
  · exact phi80_step_east_white_0 ht h hleg
  · exact phi80_step_east_white_1 ht h hleg
  · exact phi80_step_east_white_2 ht h hleg
  · exact phi80_step_east_white_3 ht h hleg
  · exact phi80_step_east_white_4 ht h hleg
  · exact phi80_step_east_white_5 ht h hleg
  · exact phi80_step_east_white_6 ht h hleg
  · exact phi80_step_east_white_7 ht h hleg
  · exact phi80_step_east_white_8 ht h hleg
  · exact phi80_step_east_white_9 ht h hleg
  · exact phi80_step_east_white_10 ht h hleg


theorem phi80_step_east_black {t L : Int} (ht : 4 ≤ t) (hs : pred80 t L .east)
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .east) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .east) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 (succPQ (a80 t) (b80 t) (L, .east) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .east) true).1 = addPoint (phi80 t L) (u34 (turn true .east)) := by
  simp only [pred80] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h
  · exact phi80_step_east_black_0 ht h hleg
  · exact phi80_step_east_black_1 ht h hleg
  · exact phi80_step_east_black_2 ht h hleg
  · exact phi80_step_east_black_3 ht h hleg
  · exact phi80_step_east_black_4 ht h hleg
  · exact phi80_step_east_black_5 ht h hleg
  · exact phi80_step_east_black_6 ht h hleg
  · exact phi80_step_east_black_7 ht h hleg
  · exact phi80_step_east_black_8 ht h hleg
  · exact phi80_step_east_black_9 ht h hleg
  · exact phi80_step_east_black_10 ht h hleg


theorem phi80_step_south_white {t L : Int} (ht : 4 ≤ t) (hs : pred80 t L .south)
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 (succPQ (a80 t) (b80 t) (L, .south) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) false).1 = addPoint (phi80 t L) (u34 (turn false .south)) := by
  simp only [pred80] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h
  · exact phi80_step_south_white_0 ht h hleg
  · exact phi80_step_south_white_1 ht h hleg
  · exact phi80_step_south_white_2 ht h hleg
  · exact phi80_step_south_white_3 ht h hleg
  · exact phi80_step_south_white_4 ht h hleg
  · exact phi80_step_south_white_5 ht h hleg
  · exact phi80_step_south_white_6 ht h hleg
  · exact phi80_step_south_white_7 ht h hleg
  · exact phi80_step_south_white_8 ht h hleg
  · exact phi80_step_south_white_9 ht h hleg
  · exact phi80_step_south_white_10 ht h hleg
  · exact phi80_step_south_white_11 ht h hleg


theorem phi80_step_south_black {t L : Int} (ht : 4 ≤ t) (hs : pred80 t L .south)
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .south) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .south) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 (succPQ (a80 t) (b80 t) (L, .south) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .south) true).1 = addPoint (phi80 t L) (u34 (turn true .south)) := by
  simp only [pred80] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h
  · exact phi80_step_south_black_0 ht h hleg
  · exact phi80_step_south_black_1 ht h hleg
  · exact phi80_step_south_black_2 ht h hleg
  · exact phi80_step_south_black_3 ht h hleg
  · exact phi80_step_south_black_4 ht h hleg
  · exact phi80_step_south_black_5 ht h hleg
  · exact phi80_step_south_black_6 ht h hleg
  · exact phi80_step_south_black_7 ht h hleg
  · exact phi80_step_south_black_8 ht h hleg
  · exact phi80_step_south_black_9 ht h hleg
  · exact phi80_step_south_black_10 ht h hleg
  · exact phi80_step_south_black_11 ht h hleg


theorem phi80_step_west_white {t L : Int} (ht : 4 ≤ t) (hs : pred80 t L .west)
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) false).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) false).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 (succPQ (a80 t) (b80 t) (L, .west) false).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) false).1 = addPoint (phi80 t L) (u34 (turn false .west)) := by
  simp only [pred80] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h
  · exact phi80_step_west_white_0 ht h hleg
  · exact phi80_step_west_white_1 ht h hleg
  · exact phi80_step_west_white_2 ht h hleg
  · exact phi80_step_west_white_3 ht h hleg
  · exact phi80_step_west_white_4 ht h hleg
  · exact phi80_step_west_white_5 ht h hleg
  · exact phi80_step_west_white_6 ht h hleg
  · exact phi80_step_west_white_7 ht h hleg
  · exact phi80_step_west_white_8 ht h hleg
  · exact phi80_step_west_white_9 ht h hleg
  · exact phi80_step_west_white_10 ht h hleg


theorem phi80_step_west_black {t L : Int} (ht : 4 ≤ t) (hs : pred80 t L .west)
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, .west) true).1 ∧ (succPQ (a80 t) (b80 t) (L, .west) true).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 (succPQ (a80 t) (b80 t) (L, .west) true).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, .west) true).1 = addPoint (phi80 t L) (u34 (turn true .west)) := by
  simp only [pred80] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h
  · exact phi80_step_west_black_0 ht h hleg
  · exact phi80_step_west_black_1 ht h hleg
  · exact phi80_step_west_black_2 ht h hleg
  · exact phi80_step_west_black_3 ht h hleg
  · exact phi80_step_west_black_4 ht h hleg
  · exact phi80_step_west_black_5 ht h hleg
  · exact phi80_step_west_black_6 ht h hleg
  · exact phi80_step_west_black_7 ht h hleg
  · exact phi80_step_west_black_8 ht h hleg
  · exact phi80_step_west_black_9 ht h hleg
  · exact phi80_step_west_black_10 ht h hleg


theorem phi80_step {t L : Int} {d : Direction} {c : Bool}
    (ht : 4 ≤ t) (hs : pred80 t L d)
    (hleg : 0 ≤ (succPQ (a80 t) (b80 t) (L, d) c).1 ∧
      (succPQ (a80 t) (b80 t) (L, d) c).1 ≤ cap80 t) :
    pred80 t (succPQ (a80 t) (b80 t) (L, d) c).1 (succPQ (a80 t) (b80 t) (L, d) c).2 ∧
      phi80 t (succPQ (a80 t) (b80 t) (L, d) c).1 =
        addPoint (phi80 t L) (u34 (turn c d)) := by
  rcases d with _ | _ | _ | _
  · cases c
    · exact phi80_step_north_white (t := t) (L := L) ht hs hleg
    · exact phi80_step_north_black (t := t) (L := L) ht hs hleg
  · cases c
    · exact phi80_step_east_white (t := t) (L := L) ht hs hleg
    · exact phi80_step_east_black (t := t) (L := L) ht hs hleg
  · cases c
    · exact phi80_step_south_white (t := t) (L := L) ht hs hleg
    · exact phi80_step_south_black (t := t) (L := L) ht hs hleg
  · cases c
    · exact phi80_step_west_white (t := t) (L := L) ht hs hleg
    · exact phi80_step_west_black (t := t) (L := L) ht hs hleg

/-- **No drift at depth `cap80 t = a + 2b + m`.** -/
theorem no_drift_of_depth_cap80 {t : Int} {P : Nat} {w : Nat → Bool}
    {M : Int} {n0 : Nat} {H : Int}
    (ht : 4 ≤ t) (hHle : H ≤ cap80 t)
    (hper : wordTrace w (n0 + P) =
      (addPoint (5*t-1, -(6*t-1)) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl (6*t-1) (5*t-1) (wordPos w n0) = M)
    (hmax : ∀ m, lvl (6*t-1) (5*t-1) (wordPos w m) ≤ M)
    (hmin : ∀ m, M - H ≤ lvl (6*t-1) (5*t-1) (wordPos w m)) : False := by
  have hminF : ∀ m, M - cap80 t ≤ lvl (6*t-1) (5*t-1) (wordPos w m) := by
    intro m
    have := hmin m
    omega
  have hleg : ∀ n,
      0 ≤ (sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 n).1 ∧
        (sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 n).1 ≤ cap80 t := by
    intro n
    have h1 := hminF (n0 + n)
    have h2 := hmax (n0 + n)
    dsimp [sigmaPQ]
    omega
  have hmem : ∀ n, pred80 t (sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 n).1
      (sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 n).2 := by
    intro n
    induction n with
    | zero =>
        have h0 : sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 0 = (cap80 t, .east) := by
          dsimp [sigmaPQ, Nat.add_zero]
          rw [hlev0, hdir0]
          exact Prod.ext (by omega) rfl
        rw [h0]
        show pred80 t (cap80 t) .east
        simp only [pred80, cap80]
        have hmge : 0 ≤ m80 t := m80_nonneg ht
        obtain ⟨z80, hm80⟩ := m80_even (t := t)
        have hk : k80 t (16 * t - 3 + m80 t) = 3 := by
          apply k80_r3
          · omega
          · omega
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hk, by omega, by omega, by omega⟩))))))))))
    | succ n ih =>
        have hs := sigmaPQ_succ (6*t-1) (5*t-1) (cap80 t) w M n0 n
        have hstep := phi80_step (t := t) (L := (sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 n).1)
          (d := (sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 n).2) (c := w (n0 + n))
          ht ih (by dsimp only [a80, b80]; rw [← hs]; exact hleg (n + 1))
        rw [hs]
        exact hstep.1
  have hstep : ∀ n,
      phi80 t (sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 (n + 1)).1 =
        addPoint (phi80 t (sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 n).1)
          (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hs := sigmaPQ_succ (6*t-1) (5*t-1) (cap80 t) w M n0 n
    have hrec := phi80_step (t := t) (L := (sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 n).1)
      (d := (sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 n).2) (c := w (n0 + n))
      ht (hmem n) (by dsimp only [a80, b80]; rw [← hs]; exact hleg (n + 1))
    have hrec2 := hrec.2
    dsimp only [a80, b80] at hrec2
    rw [hs, hrec2]
    apply congrArg
      (fun z => addPoint (phi80 t (sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 n).1) z)
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n))
          (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    rw [hpos, subPoint_move_u]
    rfl
  have hposP : wordPos w (n0 + P) = addPoint (5*t-1, -(6*t-1)) (wordPos w n0) :=
    congrArg Prod.fst hper
  have hdirP : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
    rw [hper]
  have hlvlv : lvl (6*t-1) (5*t-1) (5*t-1, -(6*t-1)) = 0 := by
    simp only [lvl]
    rw [Int.mul_neg, Int.mul_comm (5*t-1) (6*t-1)]
    omega
  have hperσ : sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 P =
      sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 0 := by
    apply Prod.ext
    · simp only [sigmaPQ, Nat.add_zero, hposP, hdirP, lvl_addPoint, hlvlv]
      omega
    · simp only [sigmaPQ, Nat.add_zero, hdirP]
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (5*t-1, -(6*t-1)) := by
    rw [hposP]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0)
    (σ := fun n => sigmaPQ (6*t-1) (5*t-1) (cap80 t) w M n0 n)
    (Φ := fun L _ => phi80 t L) (P := P) (w := w) (v := (5*t-1, -(6*t-1)))
    hperσ hdrift
    (by
      intro hh
      have := congrArg Prod.fst hh
      simp only [subPoint] at this
      omega)
    hstep

/-- **FULL LINEAR EXCESS.**  `16t - 4 + 2*((t-1)/2) <= H`, i.e.
`a + 2b + E(t)` with `E(t) = 2*((t-1)/2) - 1`. -/

theorem family14_full_linear_excess {t : Int} {P : Nat} {w : Nat → Bool}
    (ht : 4 ≤ t)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (5*t-1, -(6*t-1)))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl (6*t-1) (5*t-1) (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl (6*t-1) (5*t-1) (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl (6*t-1) (5*t-1) (wordPos (repeatWord P w) m)) :
    16 * t - 4 + 2 * ((t - 1) / 2) ≤ H := by
  by_cases hlt : H < 16 * t - 4 + 2 * ((t - 1) / 2)
  · exfalso
    have hHle : H ≤ cap80 t := by
      unfold cap80 m80
      omega
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := 6*t-1) (b := 5*t-1) (P := P) (w := w) (M := M)
        (by omega) (by omega) h hdrift hMex hmaxP
    have hper := repeatWord_trace_period (P := P) (w := w) h.1 n0
    rw [hdrift] at hper
    exact no_drift_of_depth_cap80 (t := t) (P := P) (w := repeatWord P w)
      (M := M) (n0 := n0) (H := H) ht hHle hper hdir0 hlev0 hmax hH
  · omega

/-! ## 6. Instances and non-vacuity witnesses -/


/-- The parameter family is inhabited. -/
theorem family_nonempty : ∃ t : Int, 4 ≤ t := ⟨4, by omega⟩

/-- Non-vacuity at `t = 4`: the root `(cap80 4, east)` is in the
predicate and carries potential `(0,0)`. -/
theorem witness_root_4 :
    pred80 4 (cap80 4) .east ∧ phi80 4 (cap80 4) = (0, 0) :=
  ⟨by dsimp only [pred80, cap80]; decide, by dsimp only [phi80, cap80]; decide⟩

/-- Non-vacuity at `t = 5`: the root `(cap80 5, east)` is in the
predicate and carries potential `(0,0)`. -/
theorem witness_root_5 :
    pred80 5 (cap80 5) .east ∧ phi80 5 (cap80 5) = (0, 0) :=
  ⟨by dsimp only [pred80, cap80]; decide, by dsimp only [phi80, cap80]; decide⟩

/-- Non-vacuity at `t = 6`: the root `(cap80 6, east)` is in the
predicate and carries potential `(0,0)`. -/
theorem witness_root_6 :
    pred80 6 (cap80 6) .east ∧ phi80 6 (cap80 6) = (0, 0) :=
  ⟨by dsimp only [pred80, cap80]; decide, by dsimp only [phi80, cap80]; decide⟩

/-- Non-vacuity at `t = 7`: the root `(cap80 7, east)` is in the
predicate and carries potential `(0,0)`. -/
theorem witness_root_7 :
    pred80 7 (cap80 7) .east ∧ phi80 7 (cap80 7) = (0, 0) :=
  ⟨by dsimp only [pred80, cap80]; decide, by dsimp only [phi80, cap80]; decide⟩

/-- Non-vacuity at `t = 8`: the root `(cap80 8, east)` is in the
predicate and carries potential `(0,0)`. -/
theorem witness_root_8 :
    pred80 8 (cap80 8) .east ∧ phi80 8 (cap80 8) = (0, 0) :=
  ⟨by dsimp only [pred80, cap80]; decide, by dsimp only [phi80, cap80]; decide⟩

/-- Instance `(a,b) = (23,19)` (`t = 4`): depth at least `62`. -/
theorem instance_4 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (19, -23))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 23 19 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 23 19 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 23 19 (wordPos (repeatWord P w) m)) :
    62 ≤ H := by
  have hmain := family14_full_linear_excess (t := 4) (P := P) (w := w)
    (by omega) h (by simpa using hdrift) hMex hmaxP hH
  omega

/-- Instance `(a,b) = (29,24)` (`t = 5`): depth at least `80`. -/
theorem instance_5 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (24, -29))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 29 24 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 29 24 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 29 24 (wordPos (repeatWord P w) m)) :
    80 ≤ H := by
  have hmain := family14_full_linear_excess (t := 5) (P := P) (w := w)
    (by omega) h (by simpa using hdrift) hMex hmaxP hH
  omega

/-- Instance `(a,b) = (35,29)` (`t = 6`): depth at least `96`. -/
theorem instance_6 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (29, -35))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 35 29 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 35 29 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 35 29 (wordPos (repeatWord P w) m)) :
    96 ≤ H := by
  have hmain := family14_full_linear_excess (t := 6) (P := P) (w := w)
    (by omega) h (by simpa using hdrift) hMex hmaxP hH
  omega

/-- Instance `(a,b) = (41,34)` (`t = 7`): depth at least `114`. -/
theorem instance_7 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (34, -41))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 41 34 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 41 34 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 41 34 (wordPos (repeatWord P w) m)) :
    114 ≤ H := by
  have hmain := family14_full_linear_excess (t := 7) (P := P) (w := w)
    (by omega) h (by simpa using hdrift) hMex hmaxP hH
  omega

/-- Instance `(a,b) = (47,39)` (`t = 8`): depth at least `130`. -/
theorem instance_8 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (39, -47))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 47 39 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 47 39 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 47 39 (wordPos (repeatWord P w) m)) :
    130 ≤ H := by
  have hmain := family14_full_linear_excess (t := 8) (P := P) (w := w)
    (by omega) h (by simpa using hdrift) hMex hmaxP hH
  omega

/-! ## 7. Disjointness from the thirteen prior families -/

/-- **Fam13** (`r = t - 1`, `q = 3`): `(a, b) = (5t - 1, 4t - 1)` with `t >= 4`. -/
def Fam13 (a b : Int) : Prop := ∃ t : Int, 4 ≤ t ∧ a = 5 * t - 1 ∧ b = 4 * t - 1


/-- **Fam14** (`r = t - 1`, `q = 4`): `(a, b) = (6t - 1, 5t - 1)` with `t >= 4`. -/
def Fam14 (a b : Int) : Prop := ∃ t : Int, 4 ≤ t ∧ a = 6 * t - 1 ∧ b = 5 * t - 1

/-- Fam14 and Fam1 are disjoint. -/
theorem Fam14_disjoint_Fam1 (a b : Int) : ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam1 a b) := by
  rintro ⟨⟨t, ht, hat, hbt⟩, ⟨hb, ha⟩⟩
  omega

/-- Fam14 and Fam2 are disjoint. -/
theorem Fam14_disjoint_Fam2 (a b : Int) : ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam2 a b) := by
  rintro ⟨⟨t, ht, hat, hbt⟩, ⟨hb, ha⟩⟩
  omega

/-- Fam14 and Fam3 are disjoint. -/
theorem Fam14_disjoint_Fam3 (a b : Int) : ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam3 a b) := by
  rintro ⟨⟨t, ht, hat, hbt⟩, ⟨hb, ha⟩⟩
  omega

/-- Fam14 and Fam4 are disjoint. -/
theorem Fam14_disjoint_Fam4 (a b : Int) : ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam4 a b) := by
  rintro ⟨⟨t, ht, hat, hbt⟩, ⟨hb, ha⟩⟩
  omega

/-- Fam14 and Fam5 are disjoint. -/
theorem Fam14_disjoint_Fam5 (a b : Int) : ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam5 a b) := by
  rintro ⟨⟨t, ht, hat, hbt⟩, ⟨hb, ha⟩⟩
  omega

/-- Fam14 and Fam6 are disjoint. -/
theorem Fam14_disjoint_Fam6 (a b : Int) : ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam6 a b) := by
  rintro ⟨⟨t, ht, hat, hbt⟩, ⟨hb, ha⟩⟩
  omega

/-- Fam14 and Fam7 are disjoint. -/
theorem Fam14_disjoint_Fam7 (a b : Int) : ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam7 a b) := by
  rintro ⟨⟨t, ht, hat, hbt⟩, ⟨hb, ha⟩⟩
  omega

/-- Fam14 and Fam8 are disjoint. -/
theorem Fam14_disjoint_Fam8 (a b : Int) : ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam8 a b) := by
  rintro ⟨⟨t, ht, hat, hbt⟩, ⟨hb, ha⟩⟩
  omega

/-- Fam14 and Fam9 are disjoint. -/
theorem Fam14_disjoint_Fam9 (a b : Int) : ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam9 a b) := by
  rintro ⟨⟨t, ht, hat, hbt⟩, ⟨hb, ha⟩⟩
  omega

/-- Fam14 and Fam10 are disjoint. -/
theorem Fam14_disjoint_Fam10 (a b : Int) : ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam10 a b) := by
  rintro ⟨⟨t, ht, hat, hbt⟩, ⟨hb, ha⟩⟩
  omega

/-- Fam14 and Fam11 are disjoint. -/
theorem Fam14_disjoint_Fam11 (a b : Int) : ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam11 a b) := by
  rintro ⟨⟨t, ht, hat, hbt⟩, ⟨hb, ha⟩⟩
  omega

/-- Fam14 and Fam12 are disjoint. -/
theorem Fam14_disjoint_Fam12 (a b : Int) : ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam12 a b) := by
  rintro ⟨⟨t, ht, hat, hbt⟩, ⟨hb, ha⟩⟩
  omega

/-- Fam14 and Fam13 are disjoint. -/
theorem Fam14_disjoint_Fam13 (a b : Int) : ¬ (Fam14 a b ∧ Fam13 a b) := by
  rintro ⟨⟨t, ht, hat, hbt⟩, ⟨u, hu, hau, hbu⟩⟩
  omega

/-- **PAIRWISE DISJOINT WITH THE THIRTEEN PRIOR FAMILIES.** -/
theorem pairwise_disjoint_with_13 :
    (∀ a b, ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam1 a b)) ∧
    (∀ a b, ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam2 a b)) ∧
    (∀ a b, ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam3 a b)) ∧
    (∀ a b, ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam4 a b)) ∧
    (∀ a b, ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam5 a b)) ∧
    (∀ a b, ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam6 a b)) ∧
    (∀ a b, ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam7 a b)) ∧
    (∀ a b, ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam8 a b)) ∧
    (∀ a b, ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam9 a b)) ∧
    (∀ a b, ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam10 a b)) ∧
    (∀ a b, ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam11 a b)) ∧
    (∀ a b, ¬ (Fam14 a b ∧ LangtonsAnt.CaseI74.Fam12 a b)) ∧
    (∀ a b, ¬ (Fam14 a b ∧ Fam13 a b)) :=
  by
  exact ⟨Fam14_disjoint_Fam1, Fam14_disjoint_Fam2, Fam14_disjoint_Fam3, Fam14_disjoint_Fam4, Fam14_disjoint_Fam5, Fam14_disjoint_Fam6, Fam14_disjoint_Fam7, Fam14_disjoint_Fam8, Fam14_disjoint_Fam9, Fam14_disjoint_Fam10, Fam14_disjoint_Fam11, Fam14_disjoint_Fam12, Fam14_disjoint_Fam13⟩

/-! ## 8. Axiom hygiene -/

/-! ## 8. Axiom hygiene -/
#print axioms k80_r0
#print axioms k80_r1
#print axioms k80_r2
#print axioms k80_r3
#print axioms m80_nonneg
#print axioms m80_le
#print axioms m80_even
#print axioms m80_ge
#print axioms X80_le
#print axioms X80_r0hi
#print axioms X80_r1lo
#print axioms X80_r1hi
#print axioms X80_r2
#print axioms X80_r3
#print axioms X80_r4
#print axioms c80_le
#print axioms c80_r0hi
#print axioms c80_r1lo
#print axioms c80_r1hi
#print axioms c80_r2
#print axioms c80_r3
#print axioms c80_r4
#print axioms phi80_step_north_white
#print axioms phi80_step_north_black
#print axioms phi80_step_east_white
#print axioms phi80_step_east_black
#print axioms phi80_step_south_white
#print axioms phi80_step_south_black
#print axioms phi80_step_west_white
#print axioms phi80_step_west_black
#print axioms phi80_step
#print axioms no_drift_of_depth_cap80
#print axioms family14_full_linear_excess
#print axioms family_nonempty
#print axioms witness_root_4
#print axioms instance_4
#print axioms witness_root_5
#print axioms instance_5
#print axioms witness_root_6
#print axioms instance_6
#print axioms witness_root_7
#print axioms instance_7
#print axioms witness_root_8
#print axioms instance_8
#print axioms Fam14_disjoint_Fam1
#print axioms Fam14_disjoint_Fam2
#print axioms Fam14_disjoint_Fam3
#print axioms Fam14_disjoint_Fam4
#print axioms Fam14_disjoint_Fam5
#print axioms Fam14_disjoint_Fam6
#print axioms Fam14_disjoint_Fam7
#print axioms Fam14_disjoint_Fam8
#print axioms Fam14_disjoint_Fam9
#print axioms Fam14_disjoint_Fam10
#print axioms Fam14_disjoint_Fam11
#print axioms Fam14_disjoint_Fam12
#print axioms Fam14_disjoint_Fam13
#print axioms pairwise_disjoint_with_13

end CaseI80
end LangtonsAnt
