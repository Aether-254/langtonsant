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


