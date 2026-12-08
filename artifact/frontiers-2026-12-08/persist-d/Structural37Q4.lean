/-
Structural37Q4.lean -- Front D R37: infinite parametric `q = 4` tight potential bound.

For every odd integer `a` with `8 < a` (equivalently `a % 8 ∈ {1, 3, 5, 7}`),
the level-walk with weights `(p, q) = (a, 4)` and oblique drift `(4, -a)` has
tight depth bound

    r = a % 8 = 1 :  H >= 2*a + 2
    r = a % 8 = 3 :  H >= 2*a
    r = a % 8 = 5 :  H >= 2*a + 3
    r = a % 8 = 7 :  H >= 2*a + 3

The engine is the Round 33 generic potential lemma `no_drift_of_potential`.
The new content is an *infinite parametric* potential `phi37 a` on the reachable
state set at the boundary depth `H0 a` (per residue), proved to satisfy the
recurrence purely by `omega` -- no finite lookup table, no `decide` over a list,
no `native_decide`.

The potential is level-only: `phi37 a L d = (X37 a L, Y37 a L)` with
`a * X37 a L + 4 * Y37 a L = L - H0 a`.  `X37` depends only on `L % 4` (with a
single low/high split per residue); `Y37` is then forced by the divisibility
relation and is defined by exact integer division.

Everything below is pure kernel: no `sorry`, no `axiom`, no `native_decide`,
no Mathlib.
-/

import Structural33Pot

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace Structural37Q4

open Structural29 Structural30 Structural31 Structural32 Structural33Pot

/-! ## 1. Generic level-walk helpers -/

/-- Unit point displacement of one step in direction `d`. -/
def u37 (d : Direction) : Point :=
  match d with
  | .east => (1, 0) | .north => (0, 1) | .west => (-1, 0) | .south => (0, -1)

/-- Level change of one step in direction `d` for weights `(p, q)`. -/
def lamPQ (p q : Int) (d : Direction) : Int :=
  match d with
  | .east => p | .north => q | .west => -p | .south => -q

/-- Abstract successor in the level-walk graph for weights `(p, q)`. -/
def succPQ (p q : Int) (s : Int × Direction) (c : Bool) : Int × Direction :=
  (s.1 + lamPQ p q (turn c s.2), turn c s.2)

/-- The boundary depth for the `q = 4` family, periodic in `r = a % 8`. -/
def H0 (a : Int) : Int :=
  if a % 8 = 1 then 2 * a + 1
  else if a % 8 = 3 then 2 * a - 1
  else 2 * a + 2

/-- The `x`-coordinate of the `q = 4` potential, a function of `L % 4` only
(with a single low/high split per residue). -/
def X37 (a L : Int) : Int :=
  if a % 8 = 1 then
    (if L % 4 = 0 then (if L ≤ a - 1 then -3 else 1)
     else if L % 4 = 1 then -2 else if L % 4 = 2 then -1 else 0)
  else if a % 8 = 3 then
    (if L % 4 = 2 then (if L ≤ a - 1 then -1 else 3)
     else if L % 4 = 3 then 2 else if L % 4 = 0 then 1 else 0)
  else if a % 8 = 5 then
    (if L % 4 = 0 then (if L ≤ a - 1 then -4 else 0)
     else if L % 4 = 1 then -3 else if L % 4 = 2 then -2 else -1)
  else
    (if L % 4 = 2 then (if L ≤ a - 1 then -2 else 2)
     else if L % 4 = 3 then 1 else if L % 4 = 0 then 0 else -1)

/-- The `y`-coordinate, forced by `a * X + 4 * Y = L - H0 a`. -/
def Y37 (a L : Int) : Int := (L - H0 a - a * X37 a L) / 4

/-- The level-only potential. -/
def phi37 (a L : Int) (_d : Direction) : Point := (X37 a L, Y37 a L)


/-! ## 2. Reachable state predicates (per residue, per direction) -/

abbrev isE_r1 (a L : Int) : Prop :=
  (L % 8 = 0 ∧ a + 7 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 8 = 1 ∧ a ≤ L ∧ L ≤ 2 * a - 1) ∨
  (L % 8 = 3 ∧ a + 2 ≤ L ∧ L ≤ 2 * a + 1) ∨
  (L % 8 = 6 ∧ a + 5 ≤ L ∧ L ≤ 2 * a - 4)

abbrev isN_r1 (a L : Int) : Prop :=
  (L % 8 = 0 ∧ 8 ≤ L ∧ L ≤ a - 1) ∨
  (L % 8 = 2 ∧ 10 ≤ L ∧ L ≤ 2 * a) ∨
  (L % 8 = 4 ∧ a + 11 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 8 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 8 = 7 ∧ 7 ≤ L ∧ L ≤ 2 * a - 3)

abbrev isW_r1 (a L : Int) : Prop :=
  (L % 8 = 1 ∧ 1 ≤ L ∧ L ≤ a) ∨
  (L % 8 = 3 ∧ 3 ≤ L ∧ L ≤ a - 6) ∨
  (L % 8 = 4 ∧ 4 ≤ L ∧ L ≤ a - 5) ∨
  (L % 8 = 6 ∧ 6 ≤ L ∧ L ≤ a - 3)

abbrev isS_r1 (a L : Int) : Prop :=
  (L % 8 = 0 ∧ 0 ≤ L ∧ L ≤ a - 9) ∨
  (L % 8 = 2 ∧ 2 ≤ L ∧ L ≤ 2 * a - 8) ∨
  (L % 8 = 4 ∧ a + 3 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 8 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 8 = 7 ∧ 7 ≤ L ∧ L ≤ 2 * a - 3)

abbrev isE_r3 (a L : Int) : Prop :=
  (L % 8 = 2 ∧ a + 7 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 8 = 3 ∧ a ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 8 = 4 ∧ a + 1 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 8 = 5 ∧ a + 2 ≤ L ∧ L ≤ 2 * a - 1)

abbrev isN_r3 (a L : Int) : Prop :=
  (L % 8 = 0 ∧ 8 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 8 = 1 ∧ 9 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 8 = 2 ∧ 10 ≤ L ∧ L ≤ a - 1) ∨
  (L % 8 = 6 ∧ a + 11 ≤ L ∧ L ≤ 2 * a - 8) ∨
  (L % 8 = 7 ∧ 7 ≤ L ∧ L ≤ 2 * a - 7)

abbrev isW_r3 (a L : Int) : Prop :=
  (L % 8 = 3 ∧ 3 ≤ L ∧ L ≤ a - 8) ∨
  (L % 8 = 4 ∧ 4 ≤ L ∧ L ≤ a - 7) ∨
  (L % 8 = 5 ∧ 5 ≤ L ∧ L ≤ a - 6) ∨
  (L % 8 = 6 ∧ 6 ≤ L ∧ L ≤ a - 5)

abbrev isS_r3 (a L : Int) : Prop :=
  (L % 8 = 0 ∧ 0 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 8 = 1 ∧ 1 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 8 = 2 ∧ 2 ≤ L ∧ L ≤ a - 9) ∨
  (L % 8 = 6 ∧ a + 3 ≤ L ∧ L ≤ 2 * a - 8) ∨
  (L % 8 = 7 ∧ 7 ≤ L ∧ L ≤ 2 * a - 7)

abbrev isE_r5 (a L : Int) : Prop :=
  (L % 8 = 1 ∧ a + 4 ≤ L ∧ L ≤ 2 * a - 1) ∨
  (L % 8 = 2 ∧ a + 5 ≤ L ∧ L ≤ 2 * a) ∨
  (L % 8 = 3 ∧ a + 6 ≤ L ∧ L ≤ 2 * a + 1) ∨
  (L % 8 = 4 ∧ a + 7 ≤ L ∧ L ≤ 2 * a + 2)

abbrev isN_r5 (a L : Int) : Prop :=
  (L % 8 = 0 ∧ a + 11 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 8 = 4 ∧ 4 ≤ L ∧ L ≤ a - 1) ∨
  (L % 8 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 8 = 6 ∧ 6 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 8 = 7 ∧ 7 ≤ L ∧ L ≤ 2 * a - 3)

abbrev isW_r5 (a L : Int) : Prop :=
  (L % 8 = 0 ∧ 0 ≤ L ∧ L ≤ a - 5) ∨
  (L % 8 = 1 ∧ 1 ≤ L ∧ L ≤ a - 4) ∨
  (L % 8 = 2 ∧ 2 ≤ L ∧ L ≤ a - 3) ∨
  (L % 8 = 3 ∧ 3 ≤ L ∧ L ≤ a - 2)

abbrev isS_r5 (a L : Int) : Prop :=
  (L % 8 = 0 ∧ a + 3 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 8 = 4 ∧ 4 ≤ L ∧ L ≤ a - 9) ∨
  (L % 8 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 8 = 6 ∧ 6 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 8 = 7 ∧ 7 ≤ L ∧ L ≤ 2 * a - 3)

abbrev isE_r7 (a L : Int) : Prop :=
  (L % 8 = 0 ∧ a + 1 ≤ L ∧ L ≤ 2 * a + 2) ∨
  (L % 8 = 3 ∧ a + 4 ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 8 = 5 ∧ a + 6 ≤ L ∧ L ≤ 2 * a - 1) ∨
  (L % 8 = 6 ∧ a + 7 ≤ L ∧ L ≤ 2 * a)

abbrev isN_r7 (a L : Int) : Prop :=
  (L % 8 = 1 ∧ 9 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 8 = 2 ∧ a + 11 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 8 = 4 ∧ 4 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 8 = 6 ∧ 6 ≤ L ∧ L ≤ a - 1) ∨
  (L % 8 = 7 ∧ 7 ≤ L ∧ L ≤ 2 * a + 1)

abbrev isW_r7 (a L : Int) : Prop :=
  (L % 8 = 0 ∧ 0 ≤ L ∧ L ≤ a + 1) ∨
  (L % 8 = 2 ∧ 2 ≤ L ∧ L ≤ a - 5) ∨
  (L % 8 = 3 ∧ 3 ≤ L ∧ L ≤ a - 4) ∨
  (L % 8 = 5 ∧ 5 ≤ L ∧ L ≤ a - 2)

abbrev isS_r7 (a L : Int) : Prop :=
  (L % 8 = 1 ∧ 1 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 8 = 2 ∧ a + 3 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 8 = 4 ∧ 4 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 8 = 6 ∧ 6 ≤ L ∧ L ≤ a - 9) ∨
  (L % 8 = 7 ∧ 7 ≤ L ∧ L ≤ 2 * a - 7)

/-- The reachable state set of the `q = 4` level walk at depth `H0 a`. -/
def S37 (a : Int) (s : Int × Direction) : Prop :=
  if a % 8 = 1 then
    match s.2 with
    | .east => isE_r1 a s.1 | .north => isN_r1 a s.1
    | .west => isW_r1 a s.1 | .south => isS_r1 a s.1
  else if a % 8 = 3 then
    match s.2 with
    | .east => isE_r3 a s.1 | .north => isN_r3 a s.1
    | .west => isW_r3 a s.1 | .south => isS_r3 a s.1
  else if a % 8 = 5 then
    match s.2 with
    | .east => isE_r5 a s.1 | .north => isN_r5 a s.1
    | .west => isW_r5 a s.1 | .south => isS_r5 a s.1
  else
    match s.2 with
    | .east => isE_r7 a s.1 | .north => isN_r7 a s.1
    | .west => isW_r7 a s.1 | .south => isS_r7 a s.1

/-! ## 3. Simplification lemmas for `H0` and `X37` -/

theorem H0_r1 (a : Int) (ha : a % 8 = 1) : H0 a = 2 * a + 1 := by simp [H0, ha]
theorem H0_r3 (a : Int) (ha : a % 8 = 3) : H0 a = 2 * a - 1 := by simp [H0, ha]
theorem H0_r5 (a : Int) (ha : a % 8 = 5) : H0 a = 2 * a + 2 := by simp [H0, ha]
theorem H0_r7 (a : Int) (ha : a % 8 = 7) : H0 a = 2 * a + 2 := by simp [H0, ha]

theorem X37_r1_of0_low (a L : Int) (ha : a % 8 = 1) (h : L % 4 = 0) (hl : L ≤ a - 1) : X37 a L = -3 := by simp [X37, ha, h, hl]
theorem X37_r1_of0_high (a L : Int) (ha : a % 8 = 1) (h : L % 4 = 0) (hl : a ≤ L) : X37 a L = 1 := by
  have hnot : ¬ L ≤ a - 1 := by omega
  simp [X37, ha, h, hnot]
theorem X37_r1_of1 (a L : Int) (ha : a % 8 = 1) (h : L % 4 = 1) : X37 a L = -2 := by simp [X37, ha, h]
theorem X37_r1_of2 (a L : Int) (ha : a % 8 = 1) (h : L % 4 = 2) : X37 a L = -1 := by simp [X37, ha, h]
theorem X37_r1_of3 (a L : Int) (ha : a % 8 = 1) (h : L % 4 = 3) : X37 a L = 0 := by simp [X37, ha, h]
theorem X37_r3_of0 (a L : Int) (ha : a % 8 = 3) (h : L % 4 = 0) : X37 a L = 1 := by simp [X37, ha, h]
theorem X37_r3_of1 (a L : Int) (ha : a % 8 = 3) (h : L % 4 = 1) : X37 a L = 0 := by simp [X37, ha, h]
theorem X37_r3_of2_low (a L : Int) (ha : a % 8 = 3) (h : L % 4 = 2) (hl : L ≤ a - 1) : X37 a L = -1 := by simp [X37, ha, h, hl]
theorem X37_r3_of2_high (a L : Int) (ha : a % 8 = 3) (h : L % 4 = 2) (hl : a ≤ L) : X37 a L = 3 := by
  have hnot : ¬ L ≤ a - 1 := by omega
  simp [X37, ha, h, hnot]
theorem X37_r3_of3 (a L : Int) (ha : a % 8 = 3) (h : L % 4 = 3) : X37 a L = 2 := by simp [X37, ha, h]
theorem X37_r5_of0_low (a L : Int) (ha : a % 8 = 5) (h : L % 4 = 0) (hl : L ≤ a - 1) : X37 a L = -4 := by simp [X37, ha, h, hl]
theorem X37_r5_of0_high (a L : Int) (ha : a % 8 = 5) (h : L % 4 = 0) (hl : a ≤ L) : X37 a L = 0 := by
  have hnot : ¬ L ≤ a - 1 := by omega
  simp [X37, ha, h, hnot]
theorem X37_r5_of1 (a L : Int) (ha : a % 8 = 5) (h : L % 4 = 1) : X37 a L = -3 := by simp [X37, ha, h]
theorem X37_r5_of2 (a L : Int) (ha : a % 8 = 5) (h : L % 4 = 2) : X37 a L = -2 := by simp [X37, ha, h]
theorem X37_r5_of3 (a L : Int) (ha : a % 8 = 5) (h : L % 4 = 3) : X37 a L = -1 := by simp [X37, ha, h]
theorem X37_r7_of0 (a L : Int) (ha : a % 8 = 7) (h : L % 4 = 0) : X37 a L = 0 := by simp [X37, ha, h]
theorem X37_r7_of1 (a L : Int) (ha : a % 8 = 7) (h : L % 4 = 1) : X37 a L = -1 := by simp [X37, ha, h]
theorem X37_r7_of2_low (a L : Int) (ha : a % 8 = 7) (h : L % 4 = 2) (hl : L ≤ a - 1) : X37 a L = -2 := by simp [X37, ha, h, hl]
theorem X37_r7_of2_high (a L : Int) (ha : a % 8 = 7) (h : L % 4 = 2) (hl : a ≤ L) : X37 a L = 2 := by
  have hnot : ¬ L ≤ a - 1 := by omega
  simp [X37, ha, h, hnot]
theorem X37_r7_of3 (a L : Int) (ha : a % 8 = 7) (h : L % 4 = 3) : X37 a L = 1 := by simp [X37, ha, h]

/-! ## 4. The divisibility relation `4 * Y37 = L - H0 - a * X37` -/

theorem Y37_mul4_r1 (a L : Int) (ha : a % 8 = 1) : 4 * Y37 a L = L - H0 a - a * X37 a L := by
  unfold Y37
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rw [hH]
  have hd : (L - (2 * a + 1) - a * X37 a L) % 4 = 0 := by
    have hL : L % 4 = 0 ∨ L % 4 = 1 ∨ L % 4 = 2 ∨ L % 4 = 3 := by omega
    rcases hL with h0 | h1 | h2 | h3
    · by_cases hle : L ≤ a - 1
      · simp [X37, ha, h0, hle]; omega
      · have hnot : ¬ L ≤ a - 1 := by omega
        simp [X37, ha, h0, hnot]; omega
    · simp [X37, ha, h1]; omega
    · simp [X37, ha, h2]; omega
    · simp [X37, ha, h3]; omega
  have hd' : 4 ∣ (L - (2 * a + 1) - a * X37 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a + 1) - a * X37 a L) hd'
  omega

theorem Y37_mul4_r3 (a L : Int) (ha : a % 8 = 3) : 4 * Y37 a L = L - H0 a - a * X37 a L := by
  unfold Y37
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rw [hH]
  have hd : (L - (2 * a - 1) - a * X37 a L) % 4 = 0 := by
    have hL : L % 4 = 0 ∨ L % 4 = 1 ∨ L % 4 = 2 ∨ L % 4 = 3 := by omega
    rcases hL with h0 | h1 | h2 | h3
    · simp [X37, ha, h0]; omega
    · simp [X37, ha, h1]; omega
    · by_cases hle : L ≤ a - 1
      · simp [X37, ha, h2, hle]; omega
      · have hnot : ¬ L ≤ a - 1 := by omega
        simp [X37, ha, h2, hnot]; omega
    · simp [X37, ha, h3]; omega
  have hd' : 4 ∣ (L - (2 * a - 1) - a * X37 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a - 1) - a * X37 a L) hd'
  omega

theorem Y37_mul4_r5 (a L : Int) (ha : a % 8 = 5) : 4 * Y37 a L = L - H0 a - a * X37 a L := by
  unfold Y37
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rw [hH]
  have hd : (L - (2 * a + 2) - a * X37 a L) % 4 = 0 := by
    have hL : L % 4 = 0 ∨ L % 4 = 1 ∨ L % 4 = 2 ∨ L % 4 = 3 := by omega
    rcases hL with h0 | h1 | h2 | h3
    · by_cases hle : L ≤ a - 1
      · simp [X37, ha, h0, hle]; omega
      · have hnot : ¬ L ≤ a - 1 := by omega
        simp [X37, ha, h0, hnot]; omega
    · simp [X37, ha, h1]; omega
    · simp [X37, ha, h2]; omega
    · simp [X37, ha, h3]; omega
  have hd' : 4 ∣ (L - (2 * a + 2) - a * X37 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a + 2) - a * X37 a L) hd'
  omega

theorem Y37_mul4_r7 (a L : Int) (ha : a % 8 = 7) : 4 * Y37 a L = L - H0 a - a * X37 a L := by
  unfold Y37
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rw [hH]
  have hd : (L - (2 * a + 2) - a * X37 a L) % 4 = 0 := by
    have hL : L % 4 = 0 ∨ L % 4 = 1 ∨ L % 4 = 2 ∨ L % 4 = 3 := by omega
    rcases hL with h0 | h1 | h2 | h3
    · simp [X37, ha, h0]; omega
    · simp [X37, ha, h1]; omega
    · by_cases hle : L ≤ a - 1
      · simp [X37, ha, h2, hle]; omega
      · have hnot : ¬ L ≤ a - 1 := by omega
        simp [X37, ha, h2, hnot]; omega
    · simp [X37, ha, h3]; omega
  have hd' : 4 ∣ (L - (2 * a + 2) - a * X37 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a + 2) - a * X37 a L) hd'
  omega

/-! ## 5. Transition lemmas (8 per residue, 32 total) -/
theorem trans_E_white_r1 {a L : Int} (ha : a % 8 = 1) (ha8 : 8 < a) (hs : isE_r1 a L)
    :
    isS_r1 a (L - 4) ∧ phi37 a (L - 4) .south = addPoint (phi37 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h8t : (L - 4) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - 4) % 4 = 0 := by omega
      have hls : a ≤ L := by omega
      have hlt : a ≤ (L - 4) := by omega
      have hXs : X37 a L = 1 := X37_r1_of0_high a L ha h4s hls
      have hXt : X37 a (L - 4) = 1 := X37_r1_of0_high a (L - 4) ha h4t hlt
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h8t : (L - 4) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - 4) % 4 = 1 := by omega
      have hXs : X37 a L = -2 := X37_r1_of1 a L ha h4s
      have hXt : X37 a (L - 4) = -2 := X37_r1_of1 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L - 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - 4) % 4 = 3 := by omega
      have hXs : X37 a L = 0 := X37_r1_of3 a L ha h4s
      have hXt : X37 a (L - 4) = 0 := X37_r1_of3 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L - 4) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - 4) % 4 = 2 := by omega
      have hXs : X37 a L = -1 := X37_r1_of2 a L ha h4s
      have hXt : X37 a (L - 4) = -1 := X37_r1_of2 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r1 {a L : Int} (ha : a % 8 = 1) (ha8 : 8 < a) (hs : isE_r1 a L)
    (hleg : L + 4 ≤ H0 a)
    :
    isN_r1 a (L + 4) ∧ phi37 a (L + 4) .north = addPoint (phi37 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h8t : (L + 4) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + 4) % 4 = 0 := by omega
      have hls : a ≤ L := by omega
      have hlt : a ≤ (L + 4) := by omega
      have hXs : X37 a L = 1 := X37_r1_of0_high a L ha h4s hls
      have hXt : X37 a (L + 4) = 1 := X37_r1_of0_high a (L + 4) ha h4t hlt
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h8t : (L + 4) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + 4) % 4 = 1 := by omega
      have hXs : X37 a L = -2 := X37_r1_of1 a L ha h4s
      have hXt : X37 a (L + 4) = -2 := X37_r1_of1 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L + 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + 4) % 4 = 3 := by omega
      have hXs : X37 a L = 0 := X37_r1_of3 a L ha h4s
      have hXt : X37 a (L + 4) = 0 := X37_r1_of3 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L + 4) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + 4) % 4 = 2 := by omega
      have hXs : X37 a L = -1 := X37_r1_of2 a L ha h4s
      have hXt : X37 a (L + 4) = -1 := X37_r1_of2 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r1 {a L : Int} (ha : a % 8 = 1) (ha8 : 8 < a) (hs : isN_r1 a L)
    (hleg : L + a ≤ H0 a)
    :
    isE_r1 a (L + a) ∧ phi37 a (L + a) .east = addPoint (phi37 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h8t : (L + a) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + a) % 4 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X37 a L = -3 := X37_r1_of0_low a L ha h4s hls
      have hXt : X37 a (L + a) = -2 := X37_r1_of1 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L + a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + a) % 4 = 3 := by omega
      have hXs : X37 a L = -1 := X37_r1_of2 a L ha h4s
      have hXt : X37 a (L + a) = 0 := X37_r1_of3 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    omega
  · 
    constructor
    · right; right; right
      have h8t : (L + a) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + a) % 4 = 2 := by omega
      have hXs : X37 a L = -2 := X37_r1_of1 a L ha h4s
      have hXt : X37 a (L + a) = -1 := X37_r1_of2 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L + a) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + a) % 4 = 0 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXs : X37 a L = 0 := X37_r1_of3 a L ha h4s
      have hXt : X37 a (L + a) = 1 := X37_r1_of0_high a (L + a) ha h4t hlt
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r1 {a L : Int} (ha : a % 8 = 1) (ha8 : 8 < a) (hs : isN_r1 a L)
    (hleg : 0 ≤ L - a)
    :
    isW_r1 a (L - a) ∧ phi37 a (L - a) .west = addPoint (phi37 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    exfalso
    omega
  · 
    constructor
    · left
      have h8t : (L - a) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - a) % 4 = 1 := by omega
      have hXs : X37 a L = -1 := X37_r1_of2 a L ha h4s
      have hXt : X37 a (L - a) = -2 := X37_r1_of1 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L - a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - a) % 4 = 3 := by omega
      have hls : a ≤ L := by omega
      have hXs : X37 a L = 1 := X37_r1_of0_high a L ha h4s hls
      have hXt : X37 a (L - a) = 0 := X37_r1_of3 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L - a) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - a) % 4 = 0 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXs : X37 a L = -2 := X37_r1_of1 a L ha h4s
      have hXt : X37 a (L - a) = -3 := X37_r1_of0_low a (L - a) ha h4t hlt
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h8t : (L - a) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - a) % 4 = 2 := by omega
      have hXs : X37 a L = 0 := X37_r1_of3 a L ha h4s
      have hXt : X37 a (L - a) = -1 := X37_r1_of2 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r1 {a L : Int} (ha : a % 8 = 1) (ha8 : 8 < a) (hs : isW_r1 a L)
    :
    isN_r1 a (L + 4) ∧ phi37 a (L + 4) .north = addPoint (phi37 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; right; left
      have h8t : (L + 4) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + 4) % 4 = 1 := by omega
      have hXs : X37 a L = -2 := X37_r1_of1 a L ha h4s
      have hXt : X37 a (L + 4) = -2 := X37_r1_of1 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L + 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + 4) % 4 = 3 := by omega
      have hXs : X37 a L = 0 := X37_r1_of3 a L ha h4s
      have hXt : X37 a (L + 4) = 0 := X37_r1_of3 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L + 4) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + 4) % 4 = 0 := by omega
      have hls : L ≤ a - 1 := by omega
      have hlt : (L + 4) ≤ a - 1 := by omega
      have hXs : X37 a L = -3 := X37_r1_of0_low a L ha h4s hls
      have hXt : X37 a (L + 4) = -3 := X37_r1_of0_low a (L + 4) ha h4t hlt
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L + 4) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + 4) % 4 = 2 := by omega
      have hXs : X37 a L = -1 := X37_r1_of2 a L ha h4s
      have hXt : X37 a (L + 4) = -1 := X37_r1_of2 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r1 {a L : Int} (ha : a % 8 = 1) (ha8 : 8 < a) (hs : isW_r1 a L)
    (hleg : 0 ≤ L - 4)
    :
    isS_r1 a (L - 4) ∧ phi37 a (L - 4) .south = addPoint (phi37 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; right; left
      have h8t : (L - 4) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - 4) % 4 = 1 := by omega
      have hXs : X37 a L = -2 := X37_r1_of1 a L ha h4s
      have hXt : X37 a (L - 4) = -2 := X37_r1_of1 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L - 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - 4) % 4 = 3 := by omega
      have hXs : X37 a L = 0 := X37_r1_of3 a L ha h4s
      have hXt : X37 a (L - 4) = 0 := X37_r1_of3 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L - 4) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - 4) % 4 = 0 := by omega
      have hls : L ≤ a - 1 := by omega
      have hlt : (L - 4) ≤ a - 1 := by omega
      have hXs : X37 a L = -3 := X37_r1_of0_low a L ha h4s hls
      have hXt : X37 a (L - 4) = -3 := X37_r1_of0_low a (L - 4) ha h4t hlt
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L - 4) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - 4) % 4 = 2 := by omega
      have hXs : X37 a L = -1 := X37_r1_of2 a L ha h4s
      have hXt : X37 a (L - 4) = -1 := X37_r1_of2 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - 4) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r1 {a L : Int} (ha : a % 8 = 1) (ha8 : 8 < a) (hs : isS_r1 a L)
    (hleg : 0 ≤ L - a)
    :
    isW_r1 a (L - a) ∧ phi37 a (L - a) .west = addPoint (phi37 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    exfalso
    omega
  · 
    constructor
    · left
      have h8t : (L - a) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - a) % 4 = 1 := by omega
      have hXs : X37 a L = -1 := X37_r1_of2 a L ha h4s
      have hXt : X37 a (L - a) = -2 := X37_r1_of1 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L - a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - a) % 4 = 3 := by omega
      have hls : a ≤ L := by omega
      have hXs : X37 a L = 1 := X37_r1_of0_high a L ha h4s hls
      have hXt : X37 a (L - a) = 0 := X37_r1_of3 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L - a) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - a) % 4 = 0 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXs : X37 a L = -2 := X37_r1_of1 a L ha h4s
      have hXt : X37 a (L - a) = -3 := X37_r1_of0_low a (L - a) ha h4t hlt
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h8t : (L - a) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - a) % 4 = 2 := by omega
      have hXs : X37 a L = 0 := X37_r1_of3 a L ha h4s
      have hXt : X37 a (L - a) = -1 := X37_r1_of2 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L - a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r1 {a L : Int} (ha : a % 8 = 1) (ha8 : 8 < a) (hs : isS_r1 a L)
    (hleg : L + a ≤ H0 a)
    :
    isE_r1 a (L + a) ∧ phi37 a (L + a) .east = addPoint (phi37 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h8t : (L + a) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + a) % 4 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X37 a L = -3 := X37_r1_of0_low a L ha h4s hls
      have hXt : X37 a (L + a) = -2 := X37_r1_of1 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L + a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + a) % 4 = 3 := by omega
      have hXs : X37 a L = -1 := X37_r1_of2 a L ha h4s
      have hXt : X37 a (L + a) = 0 := X37_r1_of3 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    omega
  · 
    constructor
    · right; right; right
      have h8t : (L + a) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + a) % 4 = 2 := by omega
      have hXs : X37 a L = -2 := X37_r1_of1 a L ha h4s
      have hXt : X37 a (L + a) = -1 := X37_r1_of2 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L + a) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + a) % 4 = 0 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXs : X37 a L = 0 := X37_r1_of3 a L ha h4s
      have hXt : X37 a (L + a) = 1 := X37_r1_of0_high a (L + a) ha h4t hlt
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r1 a (L + a) ha
        have hy := Y37_mul4_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_E_white_r3 {a L : Int} (ha : a % 8 = 3) (ha8 : 8 < a) (hs : isE_r3 a L)
    :
    isS_r3 a (L - 4) ∧ phi37 a (L - 4) .south = addPoint (phi37 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; right; left
      have h8t : (L - 4) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - 4) % 4 = 2 := by omega
      have hls : a ≤ L := by omega
      have hlt : a ≤ (L - 4) := by omega
      have hXs : X37 a L = 3 := X37_r3_of2_high a L ha h4s hls
      have hXt : X37 a (L - 4) = 3 := X37_r3_of2_high a (L - 4) ha h4t hlt
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L - 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - 4) % 4 = 3 := by omega
      have hXs : X37 a L = 2 := X37_r3_of3 a L ha h4s
      have hXt : X37 a (L - 4) = 2 := X37_r3_of3 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L - 4) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - 4) % 4 = 0 := by omega
      have hXs : X37 a L = 1 := X37_r3_of0 a L ha h4s
      have hXt : X37 a (L - 4) = 1 := X37_r3_of0 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L - 4) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - 4) % 4 = 1 := by omega
      have hXs : X37 a L = 0 := X37_r3_of1 a L ha h4s
      have hXt : X37 a (L - 4) = 0 := X37_r3_of1 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r3 {a L : Int} (ha : a % 8 = 3) (ha8 : 8 < a) (hs : isE_r3 a L)
    (hleg : L + 4 ≤ H0 a)
    :
    isN_r3 a (L + 4) ∧ phi37 a (L + 4) .north = addPoint (phi37 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; right; left
      have h8t : (L + 4) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + 4) % 4 = 2 := by omega
      have hls : a ≤ L := by omega
      have hlt : a ≤ (L + 4) := by omega
      have hXs : X37 a L = 3 := X37_r3_of2_high a L ha h4s hls
      have hXt : X37 a (L + 4) = 3 := X37_r3_of2_high a (L + 4) ha h4t hlt
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L + 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + 4) % 4 = 3 := by omega
      have hXs : X37 a L = 2 := X37_r3_of3 a L ha h4s
      have hXt : X37 a (L + 4) = 2 := X37_r3_of3 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L + 4) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + 4) % 4 = 0 := by omega
      have hXs : X37 a L = 1 := X37_r3_of0 a L ha h4s
      have hXt : X37 a (L + 4) = 1 := X37_r3_of0 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L + 4) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + 4) % 4 = 1 := by omega
      have hXs : X37 a L = 0 := X37_r3_of1 a L ha h4s
      have hXt : X37 a (L + 4) = 0 := X37_r3_of1 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r3 {a L : Int} (ha : a % 8 = 3) (ha8 : 8 < a) (hs : isN_r3 a L)
    (hleg : L + a ≤ H0 a)
    :
    isE_r3 a (L + a) ∧ phi37 a (L + a) .east = addPoint (phi37 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h8t : (L + a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + a) % 4 = 3 := by omega
      have hXs : X37 a L = 1 := X37_r3_of0 a L ha h4s
      have hXt : X37 a (L + a) = 2 := X37_r3_of3 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L + a) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + a) % 4 = 0 := by omega
      have hXs : X37 a L = 0 := X37_r3_of1 a L ha h4s
      have hXt : X37 a (L + a) = 1 := X37_r3_of0 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h8t : (L + a) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + a) % 4 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X37 a L = -1 := X37_r3_of2_low a L ha h4s hls
      have hXt : X37 a (L + a) = 0 := X37_r3_of1 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    omega
  · 
    constructor
    · left
      have h8t : (L + a) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + a) % 4 = 2 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXs : X37 a L = 2 := X37_r3_of3 a L ha h4s
      have hXt : X37 a (L + a) = 3 := X37_r3_of2_high a (L + a) ha h4t hlt
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r3 {a L : Int} (ha : a % 8 = 3) (ha8 : 8 < a) (hs : isN_r3 a L)
    (hleg : 0 ≤ L - a)
    :
    isW_r3 a (L - a) ∧ phi37 a (L - a) .west = addPoint (phi37 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h8t : (L - a) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - a) % 4 = 1 := by omega
      have hXs : X37 a L = 1 := X37_r3_of0 a L ha h4s
      have hXt : X37 a (L - a) = 0 := X37_r3_of1 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h8t : (L - a) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - a) % 4 = 2 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXs : X37 a L = 0 := X37_r3_of1 a L ha h4s
      have hXt : X37 a (L - a) = -1 := X37_r3_of2_low a (L - a) ha h4t hlt
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    omega
  · 
    constructor
    · left
      have h8t : (L - a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - a) % 4 = 3 := by omega
      have hls : a ≤ L := by omega
      have hXs : X37 a L = 3 := X37_r3_of2_high a L ha h4s hls
      have hXt : X37 a (L - a) = 2 := X37_r3_of3 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L - a) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - a) % 4 = 0 := by omega
      have hXs : X37 a L = 2 := X37_r3_of3 a L ha h4s
      have hXt : X37 a (L - a) = 1 := X37_r3_of0 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r3 {a L : Int} (ha : a % 8 = 3) (ha8 : 8 < a) (hs : isW_r3 a L)
    :
    isN_r3 a (L + 4) ∧ phi37 a (L + 4) .north = addPoint (phi37 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; right; right
      have h8t : (L + 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + 4) % 4 = 3 := by omega
      have hXs : X37 a L = 2 := X37_r3_of3 a L ha h4s
      have hXt : X37 a (L + 4) = 2 := X37_r3_of3 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L + 4) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + 4) % 4 = 0 := by omega
      have hXs : X37 a L = 1 := X37_r3_of0 a L ha h4s
      have hXt : X37 a (L + 4) = 1 := X37_r3_of0 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L + 4) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + 4) % 4 = 1 := by omega
      have hXs : X37 a L = 0 := X37_r3_of1 a L ha h4s
      have hXt : X37 a (L + 4) = 0 := X37_r3_of1 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L + 4) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + 4) % 4 = 2 := by omega
      have hls : L ≤ a - 1 := by omega
      have hlt : (L + 4) ≤ a - 1 := by omega
      have hXs : X37 a L = -1 := X37_r3_of2_low a L ha h4s hls
      have hXt : X37 a (L + 4) = -1 := X37_r3_of2_low a (L + 4) ha h4t hlt
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r3 {a L : Int} (ha : a % 8 = 3) (ha8 : 8 < a) (hs : isW_r3 a L)
    (hleg : 0 ≤ L - 4)
    :
    isS_r3 a (L - 4) ∧ phi37 a (L - 4) .south = addPoint (phi37 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; right; right
      have h8t : (L - 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - 4) % 4 = 3 := by omega
      have hXs : X37 a L = 2 := X37_r3_of3 a L ha h4s
      have hXt : X37 a (L - 4) = 2 := X37_r3_of3 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L - 4) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - 4) % 4 = 0 := by omega
      have hXs : X37 a L = 1 := X37_r3_of0 a L ha h4s
      have hXt : X37 a (L - 4) = 1 := X37_r3_of0 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L - 4) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - 4) % 4 = 1 := by omega
      have hXs : X37 a L = 0 := X37_r3_of1 a L ha h4s
      have hXt : X37 a (L - 4) = 0 := X37_r3_of1 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L - 4) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - 4) % 4 = 2 := by omega
      have hls : L ≤ a - 1 := by omega
      have hlt : (L - 4) ≤ a - 1 := by omega
      have hXs : X37 a L = -1 := X37_r3_of2_low a L ha h4s hls
      have hXt : X37 a (L - 4) = -1 := X37_r3_of2_low a (L - 4) ha h4t hlt
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - 4) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r3 {a L : Int} (ha : a % 8 = 3) (ha8 : 8 < a) (hs : isS_r3 a L)
    (hleg : 0 ≤ L - a)
    :
    isW_r3 a (L - a) ∧ phi37 a (L - a) .west = addPoint (phi37 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h8t : (L - a) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - a) % 4 = 1 := by omega
      have hXs : X37 a L = 1 := X37_r3_of0 a L ha h4s
      have hXt : X37 a (L - a) = 0 := X37_r3_of1 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h8t : (L - a) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - a) % 4 = 2 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXs : X37 a L = 0 := X37_r3_of1 a L ha h4s
      have hXt : X37 a (L - a) = -1 := X37_r3_of2_low a (L - a) ha h4t hlt
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    omega
  · 
    constructor
    · left
      have h8t : (L - a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - a) % 4 = 3 := by omega
      have hls : a ≤ L := by omega
      have hXs : X37 a L = 3 := X37_r3_of2_high a L ha h4s hls
      have hXt : X37 a (L - a) = 2 := X37_r3_of3 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L - a) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - a) % 4 = 0 := by omega
      have hXs : X37 a L = 2 := X37_r3_of3 a L ha h4s
      have hXt : X37 a (L - a) = 1 := X37_r3_of0 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L - a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r3 {a L : Int} (ha : a % 8 = 3) (ha8 : 8 < a) (hs : isS_r3 a L)
    (hleg : L + a ≤ H0 a)
    :
    isE_r3 a (L + a) ∧ phi37 a (L + a) .east = addPoint (phi37 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h8t : (L + a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + a) % 4 = 3 := by omega
      have hXs : X37 a L = 1 := X37_r3_of0 a L ha h4s
      have hXt : X37 a (L + a) = 2 := X37_r3_of3 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L + a) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + a) % 4 = 0 := by omega
      have hXs : X37 a L = 0 := X37_r3_of1 a L ha h4s
      have hXt : X37 a (L + a) = 1 := X37_r3_of0 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h8t : (L + a) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + a) % 4 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X37 a L = -1 := X37_r3_of2_low a L ha h4s hls
      have hXt : X37 a (L + a) = 0 := X37_r3_of1 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    omega
  · 
    constructor
    · left
      have h8t : (L + a) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + a) % 4 = 2 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXs : X37 a L = 2 := X37_r3_of3 a L ha h4s
      have hXt : X37 a (L + a) = 3 := X37_r3_of2_high a (L + a) ha h4t hlt
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r3 a (L + a) ha
        have hy := Y37_mul4_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_E_white_r5 {a L : Int} (ha : a % 8 = 5) (ha8 : 8 < a) (hs : isE_r5 a L)
    :
    isS_r5 a (L - 4) ∧ phi37 a (L - 4) .south = addPoint (phi37 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h8t : (L - 4) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - 4) % 4 = 1 := by omega
      have hXs : X37 a L = -3 := X37_r5_of1 a L ha h4s
      have hXt : X37 a (L - 4) = -3 := X37_r5_of1 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h8t : (L - 4) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - 4) % 4 = 2 := by omega
      have hXs : X37 a L = -2 := X37_r5_of2 a L ha h4s
      have hXt : X37 a (L - 4) = -2 := X37_r5_of2 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L - 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - 4) % 4 = 3 := by omega
      have hXs : X37 a L = -1 := X37_r5_of3 a L ha h4s
      have hXt : X37 a (L - 4) = -1 := X37_r5_of3 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L - 4) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - 4) % 4 = 0 := by omega
      have hls : a ≤ L := by omega
      have hlt : a ≤ (L - 4) := by omega
      have hXs : X37 a L = 0 := X37_r5_of0_high a L ha h4s hls
      have hXt : X37 a (L - 4) = 0 := X37_r5_of0_high a (L - 4) ha h4t hlt
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r5 {a L : Int} (ha : a % 8 = 5) (ha8 : 8 < a) (hs : isE_r5 a L)
    (hleg : L + 4 ≤ H0 a)
    :
    isN_r5 a (L + 4) ∧ phi37 a (L + 4) .north = addPoint (phi37 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h8t : (L + 4) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + 4) % 4 = 1 := by omega
      have hXs : X37 a L = -3 := X37_r5_of1 a L ha h4s
      have hXt : X37 a (L + 4) = -3 := X37_r5_of1 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h8t : (L + 4) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + 4) % 4 = 2 := by omega
      have hXs : X37 a L = -2 := X37_r5_of2 a L ha h4s
      have hXt : X37 a (L + 4) = -2 := X37_r5_of2 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L + 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + 4) % 4 = 3 := by omega
      have hXs : X37 a L = -1 := X37_r5_of3 a L ha h4s
      have hXt : X37 a (L + 4) = -1 := X37_r5_of3 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L + 4) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + 4) % 4 = 0 := by omega
      have hls : a ≤ L := by omega
      have hlt : a ≤ (L + 4) := by omega
      have hXs : X37 a L = 0 := X37_r5_of0_high a L ha h4s hls
      have hXt : X37 a (L + 4) = 0 := X37_r5_of0_high a (L + 4) ha h4t hlt
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r5 {a L : Int} (ha : a % 8 = 5) (ha8 : 8 < a) (hs : isN_r5 a L)
    (hleg : L + a ≤ H0 a)
    :
    isE_r5 a (L + a) ∧ phi37 a (L + a) .east = addPoint (phi37 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    exfalso
    omega
  · 
    constructor
    · left
      have h8t : (L + a) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + a) % 4 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X37 a L = -4 := X37_r5_of0_low a L ha h4s hls
      have hXt : X37 a (L + a) = -3 := X37_r5_of1 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L + a) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + a) % 4 = 2 := by omega
      have hXs : X37 a L = -3 := X37_r5_of1 a L ha h4s
      have hXt : X37 a (L + a) = -2 := X37_r5_of2 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L + a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + a) % 4 = 3 := by omega
      have hXs : X37 a L = -2 := X37_r5_of2 a L ha h4s
      have hXt : X37 a (L + a) = -1 := X37_r5_of3 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h8t : (L + a) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + a) % 4 = 0 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXs : X37 a L = -1 := X37_r5_of3 a L ha h4s
      have hXt : X37 a (L + a) = 0 := X37_r5_of0_high a (L + a) ha h4t hlt
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r5 {a L : Int} (ha : a % 8 = 5) (ha8 : 8 < a) (hs : isN_r5 a L)
    (hleg : 0 ≤ L - a)
    :
    isW_r5 a (L - a) ∧ phi37 a (L - a) .west = addPoint (phi37 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; right
      have h8t : (L - a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - a) % 4 = 3 := by omega
      have hls : a ≤ L := by omega
      have hXs : X37 a L = 0 := X37_r5_of0_high a L ha h4s hls
      have hXt : X37 a (L - a) = -1 := X37_r5_of3 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    omega
  · 
    constructor
    · left
      have h8t : (L - a) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - a) % 4 = 0 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXs : X37 a L = -3 := X37_r5_of1 a L ha h4s
      have hXt : X37 a (L - a) = -4 := X37_r5_of0_low a (L - a) ha h4t hlt
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L - a) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - a) % 4 = 1 := by omega
      have hXs : X37 a L = -2 := X37_r5_of2 a L ha h4s
      have hXt : X37 a (L - a) = -3 := X37_r5_of1 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L - a) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - a) % 4 = 2 := by omega
      have hXs : X37 a L = -1 := X37_r5_of3 a L ha h4s
      have hXt : X37 a (L - a) = -2 := X37_r5_of2 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r5 {a L : Int} (ha : a % 8 = 5) (ha8 : 8 < a) (hs : isW_r5 a L)
    :
    isN_r5 a (L + 4) ∧ phi37 a (L + 4) .north = addPoint (phi37 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h8t : (L + 4) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + 4) % 4 = 0 := by omega
      have hls : L ≤ a - 1 := by omega
      have hlt : (L + 4) ≤ a - 1 := by omega
      have hXs : X37 a L = -4 := X37_r5_of0_low a L ha h4s hls
      have hXt : X37 a (L + 4) = -4 := X37_r5_of0_low a (L + 4) ha h4t hlt
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L + 4) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + 4) % 4 = 1 := by omega
      have hXs : X37 a L = -3 := X37_r5_of1 a L ha h4s
      have hXt : X37 a (L + 4) = -3 := X37_r5_of1 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h8t : (L + 4) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + 4) % 4 = 2 := by omega
      have hXs : X37 a L = -2 := X37_r5_of2 a L ha h4s
      have hXt : X37 a (L + 4) = -2 := X37_r5_of2 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L + 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + 4) % 4 = 3 := by omega
      have hXs : X37 a L = -1 := X37_r5_of3 a L ha h4s
      have hXt : X37 a (L + 4) = -1 := X37_r5_of3 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r5 {a L : Int} (ha : a % 8 = 5) (ha8 : 8 < a) (hs : isW_r5 a L)
    (hleg : 0 ≤ L - 4)
    :
    isS_r5 a (L - 4) ∧ phi37 a (L - 4) .south = addPoint (phi37 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h8t : (L - 4) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - 4) % 4 = 0 := by omega
      have hls : L ≤ a - 1 := by omega
      have hlt : (L - 4) ≤ a - 1 := by omega
      have hXs : X37 a L = -4 := X37_r5_of0_low a L ha h4s hls
      have hXt : X37 a (L - 4) = -4 := X37_r5_of0_low a (L - 4) ha h4t hlt
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L - 4) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - 4) % 4 = 1 := by omega
      have hXs : X37 a L = -3 := X37_r5_of1 a L ha h4s
      have hXt : X37 a (L - 4) = -3 := X37_r5_of1 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h8t : (L - 4) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - 4) % 4 = 2 := by omega
      have hXs : X37 a L = -2 := X37_r5_of2 a L ha h4s
      have hXt : X37 a (L - 4) = -2 := X37_r5_of2 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L - 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - 4) % 4 = 3 := by omega
      have hXs : X37 a L = -1 := X37_r5_of3 a L ha h4s
      have hXt : X37 a (L - 4) = -1 := X37_r5_of3 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - 4) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r5 {a L : Int} (ha : a % 8 = 5) (ha8 : 8 < a) (hs : isS_r5 a L)
    (hleg : 0 ≤ L - a)
    :
    isW_r5 a (L - a) ∧ phi37 a (L - a) .west = addPoint (phi37 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; right
      have h8t : (L - a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - a) % 4 = 3 := by omega
      have hls : a ≤ L := by omega
      have hXs : X37 a L = 0 := X37_r5_of0_high a L ha h4s hls
      have hXt : X37 a (L - a) = -1 := X37_r5_of3 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    omega
  · 
    constructor
    · left
      have h8t : (L - a) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - a) % 4 = 0 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXs : X37 a L = -3 := X37_r5_of1 a L ha h4s
      have hXt : X37 a (L - a) = -4 := X37_r5_of0_low a (L - a) ha h4t hlt
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L - a) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - a) % 4 = 1 := by omega
      have hXs : X37 a L = -2 := X37_r5_of2 a L ha h4s
      have hXt : X37 a (L - a) = -3 := X37_r5_of1 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L - a) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - a) % 4 = 2 := by omega
      have hXs : X37 a L = -1 := X37_r5_of3 a L ha h4s
      have hXt : X37 a (L - a) = -2 := X37_r5_of2 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L - a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r5 {a L : Int} (ha : a % 8 = 5) (ha8 : 8 < a) (hs : isS_r5 a L)
    (hleg : L + a ≤ H0 a)
    :
    isE_r5 a (L + a) ∧ phi37 a (L + a) .east = addPoint (phi37 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    exfalso
    omega
  · 
    constructor
    · left
      have h8t : (L + a) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + a) % 4 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X37 a L = -4 := X37_r5_of0_low a L ha h4s hls
      have hXt : X37 a (L + a) = -3 := X37_r5_of1 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L + a) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + a) % 4 = 2 := by omega
      have hXs : X37 a L = -3 := X37_r5_of1 a L ha h4s
      have hXt : X37 a (L + a) = -2 := X37_r5_of2 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L + a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + a) % 4 = 3 := by omega
      have hXs : X37 a L = -2 := X37_r5_of2 a L ha h4s
      have hXt : X37 a (L + a) = -1 := X37_r5_of3 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h8t : (L + a) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + a) % 4 = 0 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXs : X37 a L = -1 := X37_r5_of3 a L ha h4s
      have hXt : X37 a (L + a) = 0 := X37_r5_of0_high a (L + a) ha h4t hlt
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r5 a (L + a) ha
        have hy := Y37_mul4_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_E_white_r7 {a L : Int} (ha : a % 8 = 7) (ha8 : 8 < a) (hs : isE_r7 a L)
    :
    isS_r7 a (L - 4) ∧ phi37 a (L - 4) .south = addPoint (phi37 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h8t : (L - 4) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - 4) % 4 = 0 := by omega
      have hXs : X37 a L = 0 := X37_r7_of0 a L ha h4s
      have hXt : X37 a (L - 4) = 0 := X37_r7_of0 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L - 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - 4) % 4 = 3 := by omega
      have hXs : X37 a L = 1 := X37_r7_of3 a L ha h4s
      have hXt : X37 a (L - 4) = 1 := X37_r7_of3 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L - 4) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - 4) % 4 = 1 := by omega
      have hXs : X37 a L = -1 := X37_r7_of1 a L ha h4s
      have hXt : X37 a (L - 4) = -1 := X37_r7_of1 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L - 4) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - 4) % 4 = 2 := by omega
      have hls : a ≤ L := by omega
      have hlt : a ≤ (L - 4) := by omega
      have hXs : X37 a L = 2 := X37_r7_of2_high a L ha h4s hls
      have hXt : X37 a (L - 4) = 2 := X37_r7_of2_high a (L - 4) ha h4t hlt
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r7 {a L : Int} (ha : a % 8 = 7) (ha8 : 8 < a) (hs : isE_r7 a L)
    (hleg : L + 4 ≤ H0 a)
    :
    isN_r7 a (L + 4) ∧ phi37 a (L + 4) .north = addPoint (phi37 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h8t : (L + 4) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + 4) % 4 = 0 := by omega
      have hXs : X37 a L = 0 := X37_r7_of0 a L ha h4s
      have hXt : X37 a (L + 4) = 0 := X37_r7_of0 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L + 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + 4) % 4 = 3 := by omega
      have hXs : X37 a L = 1 := X37_r7_of3 a L ha h4s
      have hXt : X37 a (L + 4) = 1 := X37_r7_of3 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L + 4) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + 4) % 4 = 1 := by omega
      have hXs : X37 a L = -1 := X37_r7_of1 a L ha h4s
      have hXt : X37 a (L + 4) = -1 := X37_r7_of1 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h8t : (L + 4) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + 4) % 4 = 2 := by omega
      have hls : a ≤ L := by omega
      have hlt : a ≤ (L + 4) := by omega
      have hXs : X37 a L = 2 := X37_r7_of2_high a L ha h4s hls
      have hXt : X37 a (L + 4) = 2 := X37_r7_of2_high a (L + 4) ha h4t hlt
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r7 {a L : Int} (ha : a % 8 = 7) (ha8 : 8 < a) (hs : isN_r7 a L)
    (hleg : L + a ≤ H0 a)
    :
    isE_r7 a (L + a) ∧ phi37 a (L + a) .east = addPoint (phi37 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · left
      have h8t : (L + a) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + a) % 4 = 0 := by omega
      have hXs : X37 a L = -1 := X37_r7_of1 a L ha h4s
      have hXt : X37 a (L + a) = 0 := X37_r7_of0 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    omega
  · 
    constructor
    · right; left
      have h8t : (L + a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + a) % 4 = 3 := by omega
      have hXs : X37 a L = 0 := X37_r7_of0 a L ha h4s
      have hXt : X37 a (L + a) = 1 := X37_r7_of3 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L + a) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + a) % 4 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X37 a L = -2 := X37_r7_of2_low a L ha h4s hls
      have hXt : X37 a (L + a) = -1 := X37_r7_of1 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h8t : (L + a) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + a) % 4 = 2 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXs : X37 a L = 1 := X37_r7_of3 a L ha h4s
      have hXt : X37 a (L + a) = 2 := X37_r7_of2_high a (L + a) ha h4t hlt
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r7 {a L : Int} (ha : a % 8 = 7) (ha8 : 8 < a) (hs : isN_r7 a L)
    (hleg : 0 ≤ L - a)
    :
    isW_r7 a (L - a) ∧ phi37 a (L - a) .west = addPoint (phi37 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h8t : (L - a) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - a) % 4 = 2 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXs : X37 a L = -1 := X37_r7_of1 a L ha h4s
      have hXt : X37 a (L - a) = -2 := X37_r7_of2_low a (L - a) ha h4t hlt
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L - a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - a) % 4 = 3 := by omega
      have hls : a ≤ L := by omega
      have hXs : X37 a L = 2 := X37_r7_of2_high a L ha h4s hls
      have hXt : X37 a (L - a) = 1 := X37_r7_of3 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h8t : (L - a) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - a) % 4 = 1 := by omega
      have hXs : X37 a L = 0 := X37_r7_of0 a L ha h4s
      have hXt : X37 a (L - a) = -1 := X37_r7_of1 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    omega
  · 
    constructor
    · left
      have h8t : (L - a) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - a) % 4 = 0 := by omega
      have hXs : X37 a L = 1 := X37_r7_of3 a L ha h4s
      have hXt : X37 a (L - a) = 0 := X37_r7_of0 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r7 {a L : Int} (ha : a % 8 = 7) (ha8 : 8 < a) (hs : isW_r7 a L)
    :
    isN_r7 a (L + 4) ∧ phi37 a (L + 4) .north = addPoint (phi37 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h8t : (L + 4) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + 4) % 4 = 0 := by omega
      have hXs : X37 a L = 0 := X37_r7_of0 a L ha h4s
      have hXt : X37 a (L + 4) = 0 := X37_r7_of0 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h8t : (L + 4) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + 4) % 4 = 2 := by omega
      have hls : L ≤ a - 1 := by omega
      have hlt : (L + 4) ≤ a - 1 := by omega
      have hXs : X37 a L = -2 := X37_r7_of2_low a L ha h4s hls
      have hXt : X37 a (L + 4) = -2 := X37_r7_of2_low a (L + 4) ha h4t hlt
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L + 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + 4) % 4 = 3 := by omega
      have hXs : X37 a L = 1 := X37_r7_of3 a L ha h4s
      have hXt : X37 a (L + 4) = 1 := X37_r7_of3 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L + 4) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + 4) % 4 = 1 := by omega
      have hXs : X37 a L = -1 := X37_r7_of1 a L ha h4s
      have hXt : X37 a (L + 4) = -1 := X37_r7_of1 a (L + 4) ha h4t
      have hX : X37 a (L + 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + 4) - (Y37 a L + 1)) = 0 := by omega
        have hz : Y37 a (L + 4) - (Y37 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r7 {a L : Int} (ha : a % 8 = 7) (ha8 : 8 < a) (hs : isW_r7 a L)
    (hleg : 0 ≤ L - 4)
    :
    isS_r7 a (L - 4) ∧ phi37 a (L - 4) .south = addPoint (phi37 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h8t : (L - 4) % 8 = 4 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - 4) % 4 = 0 := by omega
      have hXs : X37 a L = 0 := X37_r7_of0 a L ha h4s
      have hXt : X37 a (L - 4) = 0 := X37_r7_of0 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h8t : (L - 4) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - 4) % 4 = 2 := by omega
      have hls : L ≤ a - 1 := by omega
      have hlt : (L - 4) ≤ a - 1 := by omega
      have hXs : X37 a L = -2 := X37_r7_of2_low a L ha h4s hls
      have hXt : X37 a (L - 4) = -2 := X37_r7_of2_low a (L - 4) ha h4t hlt
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h8t : (L - 4) % 8 = 7 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - 4) % 4 = 3 := by omega
      have hXs : X37 a L = 1 := X37_r7_of3 a L ha h4s
      have hXt : X37 a (L - 4) = 1 := X37_r7_of3 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h8t : (L - 4) % 8 = 1 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - 4) % 4 = 1 := by omega
      have hXs : X37 a L = -1 := X37_r7_of1 a L ha h4s
      have hXt : X37 a (L - 4) = -1 := X37_r7_of1 a (L - 4) ha h4t
      have hX : X37 a (L - 4) = X37 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - 4) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - 4) - (Y37 a L + -1)) = 0 := by omega
        have hz : Y37 a (L - 4) - (Y37 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r7 {a L : Int} (ha : a % 8 = 7) (ha8 : 8 < a) (hs : isS_r7 a L)
    (hleg : 0 ≤ L - a)
    :
    isW_r7 a (L - a) ∧ phi37 a (L - a) .west = addPoint (phi37 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h8t : (L - a) % 8 = 2 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L - a) % 4 = 2 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXs : X37 a L = -1 := X37_r7_of1 a L ha h4s
      have hXt : X37 a (L - a) = -2 := X37_r7_of2_low a (L - a) ha h4t hlt
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L - a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L - a) % 4 = 3 := by omega
      have hls : a ≤ L := by omega
      have hXs : X37 a L = 2 := X37_r7_of2_high a L ha h4s hls
      have hXt : X37 a (L - a) = 1 := X37_r7_of3 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h8t : (L - a) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L - a) % 4 = 1 := by omega
      have hXs : X37 a L = 0 := X37_r7_of0 a L ha h4s
      have hXt : X37 a (L - a) = -1 := X37_r7_of1 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    omega
  · 
    constructor
    · left
      have h8t : (L - a) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L - a) % 4 = 0 := by omega
      have hXs : X37 a L = 1 := X37_r7_of3 a L ha h4s
      have hXt : X37 a (L - a) = 0 := X37_r7_of0 a (L - a) ha h4t
      have hX : X37 a (L - a) = X37 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L - a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L - a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L - a) - (Y37 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r7 {a L : Int} (ha : a % 8 = 7) (ha8 : 8 < a) (hs : isS_r7 a L)
    (hleg : L + a ≤ H0 a)
    :
    isE_r7 a (L + a) ∧ phi37 a (L + a) .east = addPoint (phi37 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩ | ⟨h8, hlo, hhi⟩
  · 
    constructor
    · left
      have h8t : (L + a) % 8 = 0 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 1 := by omega
      have h4t : (L + a) % 4 = 0 := by omega
      have hXs : X37 a L = -1 := X37_r7_of1 a L ha h4s
      have hXt : X37 a (L + a) = 0 := X37_r7_of0 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    omega
  · 
    constructor
    · right; left
      have h8t : (L + a) % 8 = 3 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 0 := by omega
      have h4t : (L + a) % 4 = 3 := by omega
      have hXs : X37 a L = 0 := X37_r7_of0 a L ha h4s
      have hXt : X37 a (L + a) = 1 := X37_r7_of3 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h8t : (L + a) % 8 = 5 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 2 := by omega
      have h4t : (L + a) % 4 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X37 a L = -2 := X37_r7_of2_low a L ha h4s hls
      have hXt : X37 a (L + a) = -1 := X37_r7_of1 a (L + a) ha h4t
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h8t : (L + a) % 8 = 6 := by omega
      exact ⟨h8t, by omega, by omega⟩
    · have h4s : L % 4 = 3 := by omega
      have h4t : (L + a) % 4 = 2 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXs : X37 a L = 1 := X37_r7_of3 a L ha h4s
      have hXt : X37 a (L + a) = 2 := X37_r7_of2_high a (L + a) ha h4t hlt
      have hX : X37 a (L + a) = X37 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi37, addPoint, hX]
      · simp [phi37, addPoint]
        have hy' := Y37_mul4_r7 a (L + a) ha
        have hy := Y37_mul4_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 4 * (Y37 a (L + a) - (Y37 a L + 0)) = 0 := by omega
        have hz : Y37 a (L + a) - (Y37 a L + 0) = 0 := by omega
        omega

/-! ## 6. Closure and recurrence of the parametric potential -/

theorem closure_r1 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 8 = 1) (ha8 : 8 < a) (hs : S37 a s)
    (hleg : 0 ≤ (succPQ a 4 s c).1 ∧ (succPQ a 4 s c).1 ≤ H0 a) :
    S37 a (succPQ a 4 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r1 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r1 ha ha8 hsE
          have hsuc : succPQ a 4 (L, .east) false = (L - 4, .south) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_E_black_r1 ha ha8 hsE (by have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
  | west =>
      have hsW : isW_r1 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r1 ha ha8 hsW
          have hsuc : succPQ a 4 (L, .west) false = (L + 4, .north) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_W_black_r1 ha ha8 hsW (by have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
  | north =>
      have hsN : isN_r1 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r1 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_N_black_r1 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
  | south =>
      have hsS : isS_r1 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r1 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_S_black_r1 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1

theorem closure_r3 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 8 = 3) (ha8 : 8 < a) (hs : S37 a s)
    (hleg : 0 ≤ (succPQ a 4 s c).1 ∧ (succPQ a 4 s c).1 ≤ H0 a) :
    S37 a (succPQ a 4 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r3 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r3 ha ha8 hsE
          have hsuc : succPQ a 4 (L, .east) false = (L - 4, .south) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_E_black_r3 ha ha8 hsE (by have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
  | west =>
      have hsW : isW_r3 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r3 ha ha8 hsW
          have hsuc : succPQ a 4 (L, .west) false = (L + 4, .north) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_W_black_r3 ha ha8 hsW (by have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
  | north =>
      have hsN : isN_r3 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r3 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_N_black_r3 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
  | south =>
      have hsS : isS_r3 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r3 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_S_black_r3 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1

theorem closure_r5 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 8 = 5) (ha8 : 8 < a) (hs : S37 a s)
    (hleg : 0 ≤ (succPQ a 4 s c).1 ∧ (succPQ a 4 s c).1 ≤ H0 a) :
    S37 a (succPQ a 4 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r5 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r5 ha ha8 hsE
          have hsuc : succPQ a 4 (L, .east) false = (L - 4, .south) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_E_black_r5 ha ha8 hsE (by have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
  | west =>
      have hsW : isW_r5 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r5 ha ha8 hsW
          have hsuc : succPQ a 4 (L, .west) false = (L + 4, .north) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_W_black_r5 ha ha8 hsW (by have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
  | north =>
      have hsN : isN_r5 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r5 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_N_black_r5 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
  | south =>
      have hsS : isS_r5 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r5 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_S_black_r5 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1

theorem closure_r7 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 8 = 7) (ha8 : 8 < a) (hs : S37 a s)
    (hleg : 0 ≤ (succPQ a 4 s c).1 ∧ (succPQ a 4 s c).1 ≤ H0 a) :
    S37 a (succPQ a 4 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r7 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r7 ha ha8 hsE
          have hsuc : succPQ a 4 (L, .east) false = (L - 4, .south) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_E_black_r7 ha ha8 hsE (by have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
  | west =>
      have hsW : isW_r7 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r7 ha ha8 hsW
          have hsuc : succPQ a 4 (L, .west) false = (L + 4, .north) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_W_black_r7 ha ha8 hsW (by have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
  | north =>
      have hsN : isN_r7 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r7 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_N_black_r7 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
  | south =>
      have hsS : isS_r7 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r7 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1
      | true =>
          have h := trans_S_black_r7 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl
          rw [hsuc]
          simpa [S37, ha] using h.1


theorem recurrence_r1 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 8 = 1) (ha8 : 8 < a) (hs : S37 a s)
    (hleg : 0 ≤ (succPQ a 4 s c).1 ∧ (succPQ a 4 s c).1 ≤ H0 a) :
    phi37 a (succPQ a 4 s c).1 (succPQ a 4 s c).2 = addPoint (phi37 a s.1 s.2) (u37 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r1 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r1 ha ha8 hsE
          have hsuc : succPQ a 4 (L, .east) false = (L - 4, .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r1 ha ha8 hsE (by have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r1 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r1 ha ha8 hsW
          have hsuc : succPQ a 4 (L, .west) false = (L + 4, .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r1 ha ha8 hsW (by have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r1 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r1 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r1 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r1 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r1 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r1 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl
          rw [hsuc]
          exact h.2

theorem recurrence_r3 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 8 = 3) (ha8 : 8 < a) (hs : S37 a s)
    (hleg : 0 ≤ (succPQ a 4 s c).1 ∧ (succPQ a 4 s c).1 ≤ H0 a) :
    phi37 a (succPQ a 4 s c).1 (succPQ a 4 s c).2 = addPoint (phi37 a s.1 s.2) (u37 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r3 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r3 ha ha8 hsE
          have hsuc : succPQ a 4 (L, .east) false = (L - 4, .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r3 ha ha8 hsE (by have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r3 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r3 ha ha8 hsW
          have hsuc : succPQ a 4 (L, .west) false = (L + 4, .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r3 ha ha8 hsW (by have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r3 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r3 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r3 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r3 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r3 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r3 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl
          rw [hsuc]
          exact h.2

theorem recurrence_r5 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 8 = 5) (ha8 : 8 < a) (hs : S37 a s)
    (hleg : 0 ≤ (succPQ a 4 s c).1 ∧ (succPQ a 4 s c).1 ≤ H0 a) :
    phi37 a (succPQ a 4 s c).1 (succPQ a 4 s c).2 = addPoint (phi37 a s.1 s.2) (u37 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r5 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r5 ha ha8 hsE
          have hsuc : succPQ a 4 (L, .east) false = (L - 4, .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r5 ha ha8 hsE (by have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r5 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r5 ha ha8 hsW
          have hsuc : succPQ a 4 (L, .west) false = (L + 4, .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r5 ha ha8 hsW (by have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r5 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r5 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r5 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r5 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r5 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r5 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl
          rw [hsuc]
          exact h.2

theorem recurrence_r7 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 8 = 7) (ha8 : 8 < a) (hs : S37 a s)
    (hleg : 0 ≤ (succPQ a 4 s c).1 ∧ (succPQ a 4 s c).1 ≤ H0 a) :
    phi37 a (succPQ a 4 s c).1 (succPQ a 4 s c).2 = addPoint (phi37 a s.1 s.2) (u37 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r7 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r7 ha ha8 hsE
          have hsuc : succPQ a 4 (L, .east) false = (L - 4, .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r7 ha ha8 hsE (by have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .east) true = (L + 4, .north) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r7 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r7 ha ha8 hsW
          have hsuc : succPQ a 4 (L, .west) false = (L + 4, .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r7 ha ha8 hsW (by have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .west) true = (L - 4, .south) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r7 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r7 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .north) false = (L + a, .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r7 ha ha8 hsN (by have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .north) true = (L - a, .west) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r7 a L := by simpa [S37, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r7 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 4 (L, .south) false = (L - a, .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r7 ha ha8 hsS (by have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 4 (L, .south) true = (L + a, .east) := rfl
          rw [hsuc]
          exact h.2


/-! ## 7. Bridge to the real trajectory -/

theorem lvl_move_generic (p q : Int) (x : Point) (d : Direction) :
    lvl p q (move x d) = lvl p q x + lamPQ p q d := by
  cases d <;> simp only [lamPQ, lvl, move, Int.mul_add, Int.mul_sub, Int.mul_one] <;> omega

theorem subPoint_move_u (x : Point) (d : Direction) :
    subPoint (move x d) x = u37 d := by
  cases d <;> apply Prod.ext <;> simp only [u37, move, subPoint] <;> omega

/-- The trajectory state, at phase `n0 + n`, expressed in level-above-floor
coordinates for the window `[M - H, M]`. -/
def sigmaPQ (p q H : Int) (w : Nat → Bool) (M : Int) (n0 n : Nat) : Int × Direction :=
  (lvl p q (wordPos w (n0 + n)) - (M - H), (wordTrace w (n0 + n)).2)

/-- The abstract successor coincides with the real step. -/
theorem sigmaPQ_succ (p q H : Int) (w : Nat → Bool) (M : Int) (n0 n : Nat) :
    sigmaPQ p q H w M n0 (n + 1) = succPQ p q (sigmaPQ p q H w M n0 n) (w (n0 + n)) := by
  unfold sigmaPQ succPQ
  have harg : n0 + (n + 1) = n0 + n + 1 := by omega
  rw [harg]
  have hpos : wordPos w (n0 + n + 1) =
      move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
  have hdir : (wordTrace w (n0 + n + 1)).2 =
      turn (w (n0 + n)) ((wordTrace w (n0 + n)).2) := rfl
  apply Prod.ext
  · rw [hpos, lvl_move_generic]
    dsimp
    omega
  · simpa using hdir

/-! ## 8. Boundary depth is impossible, per residue -/

theorem isE_r1_H0 (a : Int) (ha : a % 8 = 1) (ha8 : 8 < a) : isE_r1 a (H0 a) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rw [hH]
  right; right; left
  constructor <;> omega

theorem isE_r3_H0 (a : Int) (ha : a % 8 = 3) (ha8 : 8 < a) : isE_r3 a (H0 a) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rw [hH]
  right; right; right
  constructor <;> omega

theorem isE_r5_H0 (a : Int) (ha : a % 8 = 5) (ha8 : 8 < a) : isE_r5 a (H0 a) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rw [hH]
  right; right; right
  constructor <;> omega

theorem isE_r7_H0 (a : Int) (ha : a % 8 = 7) (ha8 : 8 < a) : isE_r7 a (H0 a) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rw [hH]
  left
  constructor <;> omega

theorem no_drift_q4_r1_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 8 = 1) (ha8 : 8 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (4, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 4 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 4 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a + 1) ≤ lvl a 4 (wordPos w m)) :
    False := by
  let H : Int := 2 * a + 1
  have hmem : ∀ n, S37 a (sigmaPQ a 4 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r1 a ha).symm
        rw [hHH]
        exact (by simpa [S37, ha] using isE_r1_H0 a ha ha8)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 4 H w M n0 n
        rw [hσ]
        exact closure_r1 (a := a) (s := sigmaPQ a 4 H w M n0 n) (c := w (n0 + n)) ha ha8 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            have hH0 : H0 a = 2 * a + 1 := H0_r1 a ha
            constructor
            · have := hmin (n0 + (n + 1))
              dsimp [H]
              omega
            · have := hmax (n0 + (n + 1))
              dsimp [H]
              omega)
  have hstep : ∀ n, phi37 a (sigmaPQ a 4 H w M n0 (n + 1)).1 (sigmaPQ a 4 H w M n0 (n + 1)).2 =
      addPoint (phi37 a (sigmaPQ a 4 H w M n0 n).1 (sigmaPQ a 4 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 4 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r1 (a := a) (s := sigmaPQ a 4 H w M n0 n) (c := w (n0 + n)) ha ha8 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        have hH0 : H0 a = 2 * a + 1 := H0_r1 a ha
        constructor
        · have := hmin (n0 + (n + 1))
          dsimp [H]
          omega
        · have := hmax (n0 + (n + 1))
          dsimp [H]
          omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi37 a (sigmaPQ a 4 H w M n0 n).1 (sigmaPQ a 4 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u37 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 4 H w M n0 P = sigmaPQ a 4 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (4, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 4 (addPoint (4, -a) (wordPos w n0)) = lvl a 4 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (4, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (4, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 4 H w M n0 n)
    (Φ := phi37 a) (P := P) (w := w) (v := (4, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 1`.** -/
theorem q4_depth_bound_r1 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 8 = 1) (ha8 : 8 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (4, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 4 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 4 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 4 (wordPos (repeatWord P w) m)) :
    2 * a + 2 ≤ H := by
  by_cases hlt : H < 2 * a + 2
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 4) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a + 1) ≤ lvl a 4 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a + 1 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (4, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q4_r1_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha8 hper hdir0 hlev0 hmax hminH0
  · omega


theorem no_drift_q4_r3_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 8 = 3) (ha8 : 8 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (4, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 4 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 4 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a - 1) ≤ lvl a 4 (wordPos w m)) :
    False := by
  let H : Int := 2 * a - 1
  have hmem : ∀ n, S37 a (sigmaPQ a 4 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r3 a ha).symm
        rw [hHH]
        exact (by simpa [S37, ha] using isE_r3_H0 a ha ha8)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 4 H w M n0 n
        rw [hσ]
        exact closure_r3 (a := a) (s := sigmaPQ a 4 H w M n0 n) (c := w (n0 + n)) ha ha8 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            have hH0 : H0 a = 2 * a - 1 := H0_r3 a ha
            constructor
            · have := hmin (n0 + (n + 1))
              dsimp [H]
              omega
            · have := hmax (n0 + (n + 1))
              dsimp [H]
              omega)
  have hstep : ∀ n, phi37 a (sigmaPQ a 4 H w M n0 (n + 1)).1 (sigmaPQ a 4 H w M n0 (n + 1)).2 =
      addPoint (phi37 a (sigmaPQ a 4 H w M n0 n).1 (sigmaPQ a 4 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 4 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r3 (a := a) (s := sigmaPQ a 4 H w M n0 n) (c := w (n0 + n)) ha ha8 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        have hH0 : H0 a = 2 * a - 1 := H0_r3 a ha
        constructor
        · have := hmin (n0 + (n + 1))
          dsimp [H]
          omega
        · have := hmax (n0 + (n + 1))
          dsimp [H]
          omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi37 a (sigmaPQ a 4 H w M n0 n).1 (sigmaPQ a 4 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u37 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 4 H w M n0 P = sigmaPQ a 4 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (4, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 4 (addPoint (4, -a) (wordPos w n0)) = lvl a 4 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (4, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (4, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 4 H w M n0 n)
    (Φ := phi37 a) (P := P) (w := w) (v := (4, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 3`.** -/
theorem q4_depth_bound_r3 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 8 = 3) (ha8 : 8 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (4, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 4 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 4 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 4 (wordPos (repeatWord P w) m)) :
    2 * a ≤ H := by
  by_cases hlt : H < 2 * a
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 4) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a - 1) ≤ lvl a 4 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a - 1 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (4, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q4_r3_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha8 hper hdir0 hlev0 hmax hminH0
  · omega


theorem no_drift_q4_r5_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 8 = 5) (ha8 : 8 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (4, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 4 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 4 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a + 2) ≤ lvl a 4 (wordPos w m)) :
    False := by
  let H : Int := 2 * a + 2
  have hmem : ∀ n, S37 a (sigmaPQ a 4 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r5 a ha).symm
        rw [hHH]
        exact (by simpa [S37, ha] using isE_r5_H0 a ha ha8)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 4 H w M n0 n
        rw [hσ]
        exact closure_r5 (a := a) (s := sigmaPQ a 4 H w M n0 n) (c := w (n0 + n)) ha ha8 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            have hH0 : H0 a = 2 * a + 2 := H0_r5 a ha
            constructor
            · have := hmin (n0 + (n + 1))
              dsimp [H]
              omega
            · have := hmax (n0 + (n + 1))
              dsimp [H]
              omega)
  have hstep : ∀ n, phi37 a (sigmaPQ a 4 H w M n0 (n + 1)).1 (sigmaPQ a 4 H w M n0 (n + 1)).2 =
      addPoint (phi37 a (sigmaPQ a 4 H w M n0 n).1 (sigmaPQ a 4 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 4 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r5 (a := a) (s := sigmaPQ a 4 H w M n0 n) (c := w (n0 + n)) ha ha8 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        have hH0 : H0 a = 2 * a + 2 := H0_r5 a ha
        constructor
        · have := hmin (n0 + (n + 1))
          dsimp [H]
          omega
        · have := hmax (n0 + (n + 1))
          dsimp [H]
          omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi37 a (sigmaPQ a 4 H w M n0 n).1 (sigmaPQ a 4 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u37 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 4 H w M n0 P = sigmaPQ a 4 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (4, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 4 (addPoint (4, -a) (wordPos w n0)) = lvl a 4 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (4, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (4, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 4 H w M n0 n)
    (Φ := phi37 a) (P := P) (w := w) (v := (4, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 5`.** -/
theorem q4_depth_bound_r5 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 8 = 5) (ha8 : 8 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (4, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 4 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 4 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 4 (wordPos (repeatWord P w) m)) :
    2 * a + 3 ≤ H := by
  by_cases hlt : H < 2 * a + 3
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 4) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a + 2) ≤ lvl a 4 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a + 2 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (4, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q4_r5_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha8 hper hdir0 hlev0 hmax hminH0
  · omega


theorem no_drift_q4_r7_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 8 = 7) (ha8 : 8 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (4, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 4 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 4 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a + 2) ≤ lvl a 4 (wordPos w m)) :
    False := by
  let H : Int := 2 * a + 2
  have hmem : ∀ n, S37 a (sigmaPQ a 4 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r7 a ha).symm
        rw [hHH]
        exact (by simpa [S37, ha] using isE_r7_H0 a ha ha8)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 4 H w M n0 n
        rw [hσ]
        exact closure_r7 (a := a) (s := sigmaPQ a 4 H w M n0 n) (c := w (n0 + n)) ha ha8 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            have hH0 : H0 a = 2 * a + 2 := H0_r7 a ha
            constructor
            · have := hmin (n0 + (n + 1))
              dsimp [H]
              omega
            · have := hmax (n0 + (n + 1))
              dsimp [H]
              omega)
  have hstep : ∀ n, phi37 a (sigmaPQ a 4 H w M n0 (n + 1)).1 (sigmaPQ a 4 H w M n0 (n + 1)).2 =
      addPoint (phi37 a (sigmaPQ a 4 H w M n0 n).1 (sigmaPQ a 4 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 4 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r7 (a := a) (s := sigmaPQ a 4 H w M n0 n) (c := w (n0 + n)) ha ha8 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        have hH0 : H0 a = 2 * a + 2 := H0_r7 a ha
        constructor
        · have := hmin (n0 + (n + 1))
          dsimp [H]
          omega
        · have := hmax (n0 + (n + 1))
          dsimp [H]
          omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi37 a (sigmaPQ a 4 H w M n0 n).1 (sigmaPQ a 4 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u37 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 4 H w M n0 P = sigmaPQ a 4 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (4, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 4 (addPoint (4, -a) (wordPos w n0)) = lvl a 4 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (4, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (4, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 4 H w M n0 n)
    (Φ := phi37 a) (P := P) (w := w) (v := (4, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 7`.** -/
theorem q4_depth_bound_r7 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 8 = 7) (ha8 : 8 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (4, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 4 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 4 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 4 (wordPos (repeatWord P w) m)) :
    2 * a + 3 ≤ H := by
  by_cases hlt : H < 2 * a + 3
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 4) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a + 2) ≤ lvl a 4 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a + 2 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (4, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q4_r7_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha8 hper hdir0 hlev0 hmax hminH0
  · omega

/-- **Combined tight parametric `q = 4` depth bound.**  For every odd `a > 8`,
every `ConsistentWord` of drift `(4, -a)` has level depth at least
`2a + (if a%8=1 then 2 else if a%8=3 then 0 else 3)`. -/
theorem q4_depth_bound {a : Int} {P : Nat} {w : Nat → Bool}
    (haodd : a % 2 = 1) (ha8 : 8 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (4, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 4 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 4 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 4 (wordPos (repeatWord P w) m)) :
    2 * a + (if a % 8 = 1 then 2 else if a % 8 = 3 then 0 else 3) ≤ H := by
  by_cases h1 : a % 8 = 1
  · have hb := q4_depth_bound_r1 (a := a) (P := P) (w := w) h1 ha8 h hdrift hMex hmaxP hH
    omega
  · by_cases h3 : a % 8 = 3
    · have hb := q4_depth_bound_r3 (a := a) (P := P) (w := w) h3 ha8 h hdrift hMex hmaxP hH
      omega
    · by_cases h5 : a % 8 = 5
      · have hb := q4_depth_bound_r5 (a := a) (P := P) (w := w) h5 ha8 h hdrift hMex hmaxP hH
        omega
      · have h7 : a % 8 = 7 := by omega
        have hb := q4_depth_bound_r7 (a := a) (P := P) (w := w) h7 ha8 h hdrift hMex hmaxP hH
        omega

end Structural37Q4
end LangtonsAnt
