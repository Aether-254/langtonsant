/-
Structural36Q3.lean -- Front D R36: infinite parametric `q = 3` tight potential bound.

For every integer `a` with `6 < a` and `gcd(a, 3) = 1` (equivalently
`a % 6 ∈ {1, 2, 4, 5}`), the level-walk with weights `(p, q) = (a, 3)` and
oblique drift `(3, -a)` has tight depth bound

    r = a % 6 = 1 :  H >= 2*a
    r = a % 6 = 2 :  H >= 2*a
    r = a % 6 = 4 :  H >= 2*a + 2
    r = a % 6 = 5 :  H >= 2*a + 1

The engine is the Round 33 generic potential lemma `no_drift_of_potential`.
The new content is an *infinite parametric* potential `phi36 a` on the reachable
state set at the boundary depth `H0 a` (per residue), proved to satisfy the
recurrence purely by `omega` -- no finite lookup table, no `decide` over a list,
no `native_decide`.

The potential is level-only: `phi36 a L d = (X36 a L, Y36 a L)` with
`a * X36 a L + 3 * Y36 a L = L - H0 a`.  `X36` depends only on `L % 3` (with a
single low/high split for `r = 2` and `r = 4`); `Y36` is then forced by the
divisibility relation and is defined by exact integer division.

Everything below is pure kernel: no `sorry`, no `axiom`, no `native_decide`,
no Mathlib.
-/

import Structural33Pot

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace Structural36Q3

open Structural29 Structural30 Structural31 Structural32 Structural33Pot

/-! ## 1. Generic level-walk helpers -/

/-- Unit point displacement of one step in direction `d`. -/
def u36 (d : Direction) : Point :=
  match d with
  | .east => (1, 0) | .north => (0, 1) | .west => (-1, 0) | .south => (0, -1)

/-- Level change of one step in direction `d` for weights `(p, q)`. -/
def lamPQ (p q : Int) (d : Direction) : Int :=
  match d with
  | .east => p | .north => q | .west => -p | .south => -q

/-- Abstract successor in the level-walk graph for weights `(p, q)`. -/
def succPQ (p q : Int) (s : Int × Direction) (c : Bool) : Int × Direction :=
  (s.1 + lamPQ p q (turn c s.2), turn c s.2)

/-- The boundary depth for the `q = 3` family, periodic in `r = a % 6`. -/
def H0 (a : Int) : Int :=
  if a % 6 = 1 ∨ a % 6 = 2 then 2 * a - 1
  else if a % 6 = 4 then 2 * a + 1
  else 2 * a

/-- The `x`-coordinate of the `q = 3` potential, a function of `L % 3` only. -/
def X36 (a L : Int) : Int :=
  if a % 6 = 1 then L % 3 - 1
  else if a % 6 = 2 then
    (if L % 3 = 0 then 0 else if L % 3 = 2 then 1 else (if L ≤ a - 1 then -1 else 2))
  else if a % 6 = 4 then
    (if L % 3 = 1 then -2 else if L % 3 = 2 then -1 else (if L ≤ a - 1 then -3 else 0))
  else
    (if L % 3 = 0 then -2 else if L % 3 = 1 then 0 else -1)

/-- The `y`-coordinate, forced by `a * X + 3 * Y = L - H0 a`. -/
def Y36 (a L : Int) : Int := (L - H0 a - a * X36 a L) / 3

/-- The level-only potential. -/
def phi36 (a L : Int) (_d : Direction) : Point := (X36 a L, Y36 a L)


/-! ## 2. Reachable state predicates (per residue, per direction) -/

/-- `r = 1` (`a % 6 = 1`): reachable directions at boundary depth. -/
abbrev isE_r1 (a L : Int) : Prop :=
  (L % 6 = 1 ∧ a ≤ L ∧ L ≤ 2 * a - 1) ∨
  (L % 6 = 5 ∧ a + 4 ≤ L ∧ L ≤ 2 * a - 3)
abbrev isN_r1 (a L : Int) : Prop :=
  (L % 6 = 0 ∧ 6 ≤ L ∧ L ≤ a - 1) ∨
  (L % 6 = 2 ∧ a + 7 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 6 = 4 ∧ 4 ≤ L ∧ L ≤ 2 * a - 4)
abbrev isW_r1 (a L : Int) : Prop :=
  (L % 6 = 1 ∧ 1 ≤ L ∧ L ≤ a - 6) ∨
  (L % 6 = 3 ∧ 3 ≤ L ∧ L ≤ a - 4)
abbrev isS_r1 (a L : Int) : Prop :=
  (L % 6 = 0 ∧ 0 ≤ L ∧ L ≤ a - 7) ∨
  (L % 6 = 2 ∧ a + 1 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 6 = 4 ∧ 4 ≤ L ∧ L ≤ 2 * a - 4)

/-- `r = 2` (`a % 6 = 2`): reachable directions at boundary depth. -/
abbrev isE_r2 (a L : Int) : Prop :=
  (L % 6 = 1 ∧ a + 5 ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 6 = 2 ∧ a ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 6 = 3 ∧ a + 1 ≤ L ∧ L ≤ 2 * a - 1)
abbrev isN_r2 (a L : Int) : Prop :=
  (L % 6 = 0 ∧ 6 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 6 = 1 ∧ 7 ≤ L ∧ L ≤ a - 1) ∨
  (L % 6 = 4 ∧ a + 8 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 6 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a - 5)
abbrev isW_r2 (a L : Int) : Prop :=
  (L % 6 = 2 ∧ 2 ≤ L ∧ L ≤ a - 6) ∨
  (L % 6 = 3 ∧ 3 ≤ L ∧ L ≤ a - 5) ∨
  (L % 6 = 4 ∧ 4 ≤ L ∧ L ≤ a - 4)
abbrev isS_r2 (a L : Int) : Prop :=
  (L % 6 = 0 ∧ 0 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 6 = 1 ∧ 1 ≤ L ∧ L ≤ a - 7) ∨
  (L % 6 = 4 ∧ a + 2 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 6 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a - 5)

/-- `r = 4` (`a % 6 = 4`): reachable directions at boundary depth. -/
abbrev isE_r4 (a L : Int) : Prop :=
  (L % 6 = 1 ∧ a + 3 ≤ L ∧ L ≤ 2 * a - 1) ∨
  (L % 6 = 2 ∧ a + 4 ≤ L ∧ L ≤ 2 * a) ∨
  (L % 6 = 3 ∧ a + 5 ≤ L ∧ L ≤ 2 * a + 1)
abbrev isN_r4 (a L : Int) : Prop :=
  (L % 6 = 0 ∧ a + 8 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 6 = 3 ∧ 3 ≤ L ∧ L ≤ a - 1) ∨
  (L % 6 = 4 ∧ 4 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 6 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a - 3)
abbrev isW_r4 (a L : Int) : Prop :=
  (L % 6 = 0 ∧ 0 ≤ L ∧ L ≤ a - 4) ∨
  (L % 6 = 1 ∧ 1 ≤ L ∧ L ≤ a - 3) ∨
  (L % 6 = 2 ∧ 2 ≤ L ∧ L ≤ a - 2)
abbrev isS_r4 (a L : Int) : Prop :=
  (L % 6 = 0 ∧ a + 2 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 6 = 3 ∧ 3 ≤ L ∧ L ≤ a - 7) ∨
  (L % 6 = 4 ∧ 4 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 6 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a - 3)

/-- `r = 5` (`a % 6 = 5`): reachable directions at boundary depth. -/
abbrev isE_r5 (a L : Int) : Prop :=
  (L % 6 = 2 ∧ a + 3 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 6 = 4 ∧ a + 5 ≤ L ∧ L ≤ 2 * a)
abbrev isN_r5 (a L : Int) : Prop :=
  (L % 6 = 1 ∧ a + 8 ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 6 = 3 ∧ 3 ≤ L ∧ L ≤ a - 2) ∨
  (L % 6 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a - 5)
abbrev isW_r5 (a L : Int) : Prop :=
  (L % 6 = 0 ∧ 0 ≤ L ∧ L ≤ a - 5) ∨
  (L % 6 = 2 ∧ 2 ≤ L ∧ L ≤ a - 3)
abbrev isS_r5 (a L : Int) : Prop :=
  (L % 6 = 1 ∧ a + 2 ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 6 = 3 ∧ 3 ≤ L ∧ L ≤ a - 8) ∨
  (L % 6 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a - 5)

/-- The reachable state set of the `q = 3` level walk at depth `H0 a`. -/
def S36 (a : Int) (s : Int × Direction) : Prop :=
  if a % 6 = 1 then
    match s.2 with
    | .east => isE_r1 a s.1
    | .north => isN_r1 a s.1
    | .west => isW_r1 a s.1
    | .south => isS_r1 a s.1

  else if a % 6 = 2 then
    match s.2 with
    | .east => isE_r2 a s.1
    | .north => isN_r2 a s.1
    | .west => isW_r2 a s.1
    | .south => isS_r2 a s.1

  else if a % 6 = 4 then
    match s.2 with
    | .east => isE_r4 a s.1
    | .north => isN_r4 a s.1
    | .west => isW_r4 a s.1
    | .south => isS_r4 a s.1

  else
    match s.2 with
    | .east => isE_r5 a s.1
    | .north => isN_r5 a s.1
    | .west => isW_r5 a s.1
    | .south => isS_r5 a s.1

/-! ## 3. Simplification lemmas for `H0` and `X36` -/
theorem H0_r1 (a : Int) (ha : a % 6 = 1) : H0 a = 2 * a - 1 := by simp [H0, ha]
theorem H0_r2 (a : Int) (ha : a % 6 = 2) : H0 a = 2 * a - 1 := by simp [H0, ha]
theorem H0_r4 (a : Int) (ha : a % 6 = 4) : H0 a = 2 * a + 1 := by simp [H0, ha]
theorem H0_r5 (a : Int) (ha : a % 6 = 5) : H0 a = 2 * a := by simp [H0, ha]

theorem X36_r1_of0 (a L : Int) (ha : a % 6 = 1) (h : L % 3 = 0) : X36 a L = -1 := by
  simp [X36, ha, h]
theorem X36_r1_of1 (a L : Int) (ha : a % 6 = 1) (h : L % 3 = 1) : X36 a L = 0 := by
  simp [X36, ha, h]
theorem X36_r1_of2 (a L : Int) (ha : a % 6 = 1) (h : L % 3 = 2) : X36 a L = 1 := by
  simp [X36, ha, h]

theorem X36_r2_of0 (a L : Int) (ha : a % 6 = 2) (h : L % 3 = 0) : X36 a L = 0 := by
  simp [X36, ha, h]
theorem X36_r2_of1_low (a L : Int) (ha : a % 6 = 2) (h : L % 3 = 1) (hl : L ≤ a - 1) :
    X36 a L = -1 := by
  simp [X36, ha, h, hl]
theorem X36_r2_of1_high (a L : Int) (ha : a % 6 = 2) (h : L % 3 = 1) (hl : a ≤ L) :
    X36 a L = 2 := by
  have hnot : ¬ L ≤ a - 1 := by omega
  simp [X36, ha, h, hnot]
theorem X36_r2_of2 (a L : Int) (ha : a % 6 = 2) (h : L % 3 = 2) : X36 a L = 1 := by
  simp [X36, ha, h]

theorem X36_r4_of0_low (a L : Int) (ha : a % 6 = 4) (h : L % 3 = 0) (hl : L ≤ a - 1) :
    X36 a L = -3 := by
  simp [X36, ha, h, hl]
theorem X36_r4_of0_high (a L : Int) (ha : a % 6 = 4) (h : L % 3 = 0) (hl : a ≤ L) :
    X36 a L = 0 := by
  have hnot : ¬ L ≤ a - 1 := by omega
  simp [X36, ha, h, hnot]
theorem X36_r4_of1 (a L : Int) (ha : a % 6 = 4) (h : L % 3 = 1) : X36 a L = -2 := by
  simp [X36, ha, h]
theorem X36_r4_of2 (a L : Int) (ha : a % 6 = 4) (h : L % 3 = 2) : X36 a L = -1 := by
  simp [X36, ha, h]

theorem X36_r5_of0 (a L : Int) (ha : a % 6 = 5) (h : L % 3 = 0) : X36 a L = -2 := by
  simp [X36, ha, h]
theorem X36_r5_of1 (a L : Int) (ha : a % 6 = 5) (h : L % 3 = 1) : X36 a L = 0 := by
  simp [X36, ha, h]
theorem X36_r5_of2 (a L : Int) (ha : a % 6 = 5) (h : L % 3 = 2) : X36 a L = -1 := by
  simp [X36, ha, h]


/-! ## 4. The divisibility relation `3 * Y36 = L - H0 - a * X36` -/
theorem Y36_mul3_r1 (a L : Int) (ha : a % 6 = 1) : 3 * Y36 a L = L - H0 a - a * X36 a L := by
  unfold Y36
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rw [hH]
  have ha3 : a % 3 = 1 := by omega
  have hd : (L - (2 * a - 1) - a * X36 a L) % 3 = 0 := by
    have hL : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
    rcases hL with h0 | h1 | h2
    · simp [X36, ha, h0]
      omega
    · simp [X36, ha, h1]
      omega
    · simp [X36, ha, h2]
      omega
  have hd' : 3 ∣ (L - (2 * a - 1) - a * X36 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a - 1) - a * X36 a L) hd'
  omega

theorem Y36_mul3_r2 (a L : Int) (ha : a % 6 = 2) : 3 * Y36 a L = L - H0 a - a * X36 a L := by
  unfold Y36
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rw [hH]
  have ha3 : a % 3 = 2 := by omega
  have hd : (L - (2 * a - 1) - a * X36 a L) % 3 = 0 := by
    have hL : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
    rcases hL with h0 | h1 | h2
    · simp [X36, ha, h0]
      omega
    · by_cases hle : L ≤ a - 1
      · simp [X36, ha, h1, hle]
        omega
      · have hge : a ≤ L := by omega
        have hnot : ¬ L ≤ a - 1 := by omega
        simp [X36, ha, h1, hnot]
        omega
    · simp [X36, ha, h2]
      omega
  have hd' : 3 ∣ (L - (2 * a - 1) - a * X36 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a - 1) - a * X36 a L) hd'
  omega

theorem Y36_mul3_r4 (a L : Int) (ha : a % 6 = 4) : 3 * Y36 a L = L - H0 a - a * X36 a L := by
  unfold Y36
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rw [hH]
  have ha3 : a % 3 = 1 := by omega
  have hd : (L - (2 * a + 1) - a * X36 a L) % 3 = 0 := by
    have hL : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
    rcases hL with h0 | h1 | h2
    · by_cases hle : L ≤ a - 1
      · simp [X36, ha, h0, hle]
        omega
      · have hge : a ≤ L := by omega
        have hnot : ¬ L ≤ a - 1 := by omega
        simp [X36, ha, h0, hnot]
        omega
    · simp [X36, ha, h1]
      omega
    · simp [X36, ha, h2]
      omega
  have hd' : 3 ∣ (L - (2 * a + 1) - a * X36 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a + 1) - a * X36 a L) hd'
  omega

theorem Y36_mul3_r5 (a L : Int) (ha : a % 6 = 5) : 3 * Y36 a L = L - H0 a - a * X36 a L := by
  unfold Y36
  have hH : H0 a = 2 * a := by simp [H0, ha]
  rw [hH]
  have ha3 : a % 3 = 2 := by omega
  have hd : (L - (2 * a) - a * X36 a L) % 3 = 0 := by
    have hL : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
    rcases hL with h0 | h1 | h2
    · simp [X36, ha, h0]
      omega
    · simp [X36, ha, h1]
      omega
    · simp [X36, ha, h2]
      omega
  have hd' : 3 ∣ (L - (2 * a) - a * X36 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a) - a * X36 a L) hd'
  omega


/-! ## Transition lemmas for `r = 1` (`a % 6 = 1`) -/

theorem trans_E_white_r1 {a L : Int} (ha : a % 6 = 1) (ha6 : 6 < a) (hs : isE_r1 a L)
    :
    isS_r1 a ((L - 3)) ∧ phi36 a ((L - 3)) .south = addPoint (phi36 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h6t : (L - 3) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - 3) % 3 = 1 := by omega
      have hXs : X36 a L = 0 := X36_r1_of1 a L ha h3s
      have hXt : X36 a (L - 3) = 0 := X36_r1_of1 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L - 3) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h6t : (L - 3) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - 3) % 3 = 2 := by omega
      have hXs : X36 a L = 1 := X36_r1_of2 a L ha h3s
      have hXt : X36 a (L - 3) = 1 := X36_r1_of2 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L - 3) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r1 {a L : Int} (ha : a % 6 = 1) (ha6 : 6 < a) (hs : isE_r1 a L)
    (hleg : L + 3 ≤ H0 a) :
    isN_r1 a ((L + 3)) ∧ phi36 a ((L + 3)) .north = addPoint (phi36 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h6t : (L + 3) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L + 3) % 3 = 1 := by omega
      have hXs : X36 a L = 0 := X36_r1_of1 a L ha h3s
      have hXt : X36 a (L + 3) = 0 := X36_r1_of1 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L + 3) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h6t : (L + 3) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L + 3) % 3 = 2 := by omega
      have hXs : X36 a L = 1 := X36_r1_of2 a L ha h3s
      have hXt : X36 a (L + 3) = 1 := X36_r1_of2 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L + 3) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r1 {a L : Int} (ha : a % 6 = 1) (ha6 : 6 < a) (hs : isN_r1 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r1 a ((L + a)) ∧ phi36 a ((L + a)) .east = addPoint (phi36 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · left
      have h6t : (L + a) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + a) % 3 = 1 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hXs : X36 a L = -1 := X36_r1_of0 a L ha h3s
      have hXt : X36 a (L + a) = 0 := X36_r1_of1 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L + a) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · right
      have h6t : (L + a) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L + a) % 3 = 2 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hXs : X36 a L = 0 := X36_r1_of1 a L ha h3s
      have hXt : X36 a (L + a) = 1 := X36_r1_of2 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L + a) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r1 {a L : Int} (ha : a % 6 = 1) (ha6 : 6 < a) (hs : isN_r1 a L)
    (hleg : 0 ≤ L - a) :
    isW_r1 a ((L - a)) ∧ phi36 a ((L - a)) .west = addPoint (phi36 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h6t : (L - a) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - a) % 3 = 1 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hXs : X36 a L = 1 := X36_r1_of2 a L ha h3s
      have hXt : X36 a (L - a) = 0 := X36_r1_of1 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L - a) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right
      have h6t : (L - a) % 6 = 3 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - a) % 3 = 0 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hXs : X36 a L = 0 := X36_r1_of1 a L ha h3s
      have hXt : X36 a (L - a) = -1 := X36_r1_of0 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L - a) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r1 {a L : Int} (ha : a % 6 = 1) (ha6 : 6 < a) (hs : isW_r1 a L)
    :
    isN_r1 a ((L + 3)) ∧ phi36 a ((L + 3)) .north = addPoint (phi36 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h6t : (L + 3) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L + 3) % 3 = 1 := by omega
      have hXs : X36 a L = 0 := X36_r1_of1 a L ha h3s
      have hXt : X36 a (L + 3) = 0 := X36_r1_of1 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L + 3) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h6t : (L + 3) % 6 = 0 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + 3) % 3 = 0 := by omega
      have hXs : X36 a L = -1 := X36_r1_of0 a L ha h3s
      have hXt : X36 a (L + 3) = -1 := X36_r1_of0 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L + 3) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r1 {a L : Int} (ha : a % 6 = 1) (ha6 : 6 < a) (hs : isW_r1 a L)
    (hleg : 0 ≤ L - 3) :
    isS_r1 a ((L - 3)) ∧ phi36 a ((L - 3)) .south = addPoint (phi36 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h6t : (L - 3) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - 3) % 3 = 1 := by omega
      have hXs : X36 a L = 0 := X36_r1_of1 a L ha h3s
      have hXt : X36 a (L - 3) = 0 := X36_r1_of1 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L - 3) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h6t : (L - 3) % 6 = 0 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L - 3) % 3 = 0 := by omega
      have hXs : X36 a L = -1 := X36_r1_of0 a L ha h3s
      have hXt : X36 a (L - 3) = -1 := X36_r1_of0 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L - 3) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r1 {a L : Int} (ha : a % 6 = 1) (ha6 : 6 < a) (hs : isS_r1 a L)
    (hleg : 0 ≤ L - a) :
    isW_r1 a ((L - a)) ∧ phi36 a ((L - a)) .west = addPoint (phi36 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h6t : (L - a) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - a) % 3 = 1 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hXs : X36 a L = 1 := X36_r1_of2 a L ha h3s
      have hXt : X36 a (L - a) = 0 := X36_r1_of1 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L - a) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right
      have h6t : (L - a) % 6 = 3 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - a) % 3 = 0 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hXs : X36 a L = 0 := X36_r1_of1 a L ha h3s
      have hXt : X36 a (L - a) = -1 := X36_r1_of0 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L - a) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r1 {a L : Int} (ha : a % 6 = 1) (ha6 : 6 < a) (hs : isS_r1 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r1 a ((L + a)) ∧ phi36 a ((L + a)) .east = addPoint (phi36 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · left
      have h6t : (L + a) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + a) % 3 = 1 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hXs : X36 a L = -1 := X36_r1_of0 a L ha h3s
      have hXt : X36 a (L + a) = 0 := X36_r1_of1 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L + a) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · right
      have h6t : (L + a) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L + a) % 3 = 2 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hXs : X36 a L = 0 := X36_r1_of1 a L ha h3s
      have hXt : X36 a (L + a) = 1 := X36_r1_of2 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r1 a (L + a) ha
        have hy := Y36_mul3_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega

/-! ## Transition lemmas for `r = 2` (`a % 6 = 2`) -/

theorem trans_E_white_r2 {a L : Int} (ha : a % 6 = 2) (ha6 : 6 < a) (hs : isE_r2 a L)
    :
    isS_r2 a ((L - 3)) ∧ phi36 a ((L - 3)) .south = addPoint (phi36 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h6t : (L - 3) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - 3) % 3 = 1 := by omega
      have hls : a ≤ L := by omega
      have hlt : a ≤ (L - 3) := by omega
      have hXs : X36 a L = 2 := X36_r2_of1_high a L ha h3s hls
      have hXt : X36 a (L - 3) = 2 := X36_r2_of1_high a (L - 3) ha h3t hlt
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L - 3) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h6t : (L - 3) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - 3) % 3 = 2 := by omega
      have hXs : X36 a L = 1 := X36_r2_of2 a L ha h3s
      have hXt : X36 a (L - 3) = 1 := X36_r2_of2 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L - 3) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h6t : (L - 3) % 6 = 0 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L - 3) % 3 = 0 := by omega
      have hXs : X36 a L = 0 := X36_r2_of0 a L ha h3s
      have hXt : X36 a (L - 3) = 0 := X36_r2_of0 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L - 3) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r2 {a L : Int} (ha : a % 6 = 2) (ha6 : 6 < a) (hs : isE_r2 a L)
    (hleg : L + 3 ≤ H0 a) :
    isN_r2 a ((L + 3)) ∧ phi36 a ((L + 3)) .north = addPoint (phi36 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h6t : (L + 3) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L + 3) % 3 = 1 := by omega
      have hls : a ≤ L := by omega
      have hlt : a ≤ (L + 3) := by omega
      have hXs : X36 a L = 2 := X36_r2_of1_high a L ha h3s hls
      have hXt : X36 a (L + 3) = 2 := X36_r2_of1_high a (L + 3) ha h3t hlt
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L + 3) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h6t : (L + 3) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L + 3) % 3 = 2 := by omega
      have hXs : X36 a L = 1 := X36_r2_of2 a L ha h3s
      have hXt : X36 a (L + 3) = 1 := X36_r2_of2 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L + 3) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h6t : (L + 3) % 6 = 0 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + 3) % 3 = 0 := by omega
      have hXs : X36 a L = 0 := X36_r2_of0 a L ha h3s
      have hXt : X36 a (L + 3) = 0 := X36_r2_of0 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L + 3) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r2 {a L : Int} (ha : a % 6 = 2) (ha6 : 6 < a) (hs : isN_r2 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r2 a ((L + a)) ∧ phi36 a ((L + a)) .east = addPoint (phi36 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h6t : (L + a) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + a) % 3 = 2 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hXs : X36 a L = 0 := X36_r2_of0 a L ha h3s
      have hXt : X36 a (L + a) = 1 := X36_r2_of2 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L + a) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right
      have h6t : (L + a) % 6 = 3 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L + a) % 3 = 0 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X36 a L = -1 := X36_r2_of1_low a L ha h3s hls
      have hXt : X36 a (L + a) = 0 := X36_r2_of0 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L + a) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h6t : (L + a) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L + a) % 3 = 1 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXs : X36 a L = 1 := X36_r2_of2 a L ha h3s
      have hXt : X36 a (L + a) = 2 := X36_r2_of1_high a (L + a) ha h3t hlt
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L + a) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r2 {a L : Int} (ha : a % 6 = 2) (ha6 : 6 < a) (hs : isN_r2 a L)
    (hleg : 0 ≤ L - a) :
    isW_r2 a ((L - a)) ∧ phi36 a ((L - a)) .west = addPoint (phi36 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h6t : (L - a) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L - a) % 3 = 1 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXs : X36 a L = 0 := X36_r2_of0 a L ha h3s
      have hXt : X36 a (L - a) = -1 := X36_r2_of1_low a (L - a) ha h3t hlt
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L - a) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h6t : (L - a) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - a) % 3 = 2 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hls : a ≤ L := by omega
      have hXs : X36 a L = 2 := X36_r2_of1_high a L ha h3s hls
      have hXt : X36 a (L - a) = 1 := X36_r2_of2 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L - a) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h6t : (L - a) % 6 = 3 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - a) % 3 = 0 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hXs : X36 a L = 1 := X36_r2_of2 a L ha h3s
      have hXt : X36 a (L - a) = 0 := X36_r2_of0 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L - a) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r2 {a L : Int} (ha : a % 6 = 2) (ha6 : 6 < a) (hs : isW_r2 a L)
    :
    isN_r2 a ((L + 3)) ∧ phi36 a ((L + 3)) .north = addPoint (phi36 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right; right
      have h6t : (L + 3) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L + 3) % 3 = 2 := by omega
      have hXs : X36 a L = 1 := X36_r2_of2 a L ha h3s
      have hXt : X36 a (L + 3) = 1 := X36_r2_of2 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L + 3) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h6t : (L + 3) % 6 = 0 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + 3) % 3 = 0 := by omega
      have hXs : X36 a L = 0 := X36_r2_of0 a L ha h3s
      have hXt : X36 a (L + 3) = 0 := X36_r2_of0 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L + 3) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h6t : (L + 3) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L + 3) % 3 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hlt : (L + 3) ≤ a - 1 := by omega
      have hXs : X36 a L = -1 := X36_r2_of1_low a L ha h3s hls
      have hXt : X36 a (L + 3) = -1 := X36_r2_of1_low a (L + 3) ha h3t hlt
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L + 3) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r2 {a L : Int} (ha : a % 6 = 2) (ha6 : 6 < a) (hs : isW_r2 a L)
    (hleg : 0 ≤ L - 3) :
    isS_r2 a ((L - 3)) ∧ phi36 a ((L - 3)) .south = addPoint (phi36 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right; right
      have h6t : (L - 3) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - 3) % 3 = 2 := by omega
      have hXs : X36 a L = 1 := X36_r2_of2 a L ha h3s
      have hXt : X36 a (L - 3) = 1 := X36_r2_of2 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L - 3) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h6t : (L - 3) % 6 = 0 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L - 3) % 3 = 0 := by omega
      have hXs : X36 a L = 0 := X36_r2_of0 a L ha h3s
      have hXt : X36 a (L - 3) = 0 := X36_r2_of0 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L - 3) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h6t : (L - 3) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - 3) % 3 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hlt : (L - 3) ≤ a - 1 := by omega
      have hXs : X36 a L = -1 := X36_r2_of1_low a L ha h3s hls
      have hXt : X36 a (L - 3) = -1 := X36_r2_of1_low a (L - 3) ha h3t hlt
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L - 3) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r2 {a L : Int} (ha : a % 6 = 2) (ha6 : 6 < a) (hs : isS_r2 a L)
    (hleg : 0 ≤ L - a) :
    isW_r2 a ((L - a)) ∧ phi36 a ((L - a)) .west = addPoint (phi36 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h6t : (L - a) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L - a) % 3 = 1 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXs : X36 a L = 0 := X36_r2_of0 a L ha h3s
      have hXt : X36 a (L - a) = -1 := X36_r2_of1_low a (L - a) ha h3t hlt
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L - a) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h6t : (L - a) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - a) % 3 = 2 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hls : a ≤ L := by omega
      have hXs : X36 a L = 2 := X36_r2_of1_high a L ha h3s hls
      have hXt : X36 a (L - a) = 1 := X36_r2_of2 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L - a) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h6t : (L - a) % 6 = 3 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - a) % 3 = 0 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hXs : X36 a L = 1 := X36_r2_of2 a L ha h3s
      have hXt : X36 a (L - a) = 0 := X36_r2_of0 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L - a) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r2 {a L : Int} (ha : a % 6 = 2) (ha6 : 6 < a) (hs : isS_r2 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r2 a ((L + a)) ∧ phi36 a ((L + a)) .east = addPoint (phi36 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h6t : (L + a) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + a) % 3 = 2 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hXs : X36 a L = 0 := X36_r2_of0 a L ha h3s
      have hXt : X36 a (L + a) = 1 := X36_r2_of2 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L + a) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right
      have h6t : (L + a) % 6 = 3 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L + a) % 3 = 0 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X36 a L = -1 := X36_r2_of1_low a L ha h3s hls
      have hXt : X36 a (L + a) = 0 := X36_r2_of0 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L + a) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h6t : (L + a) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L + a) % 3 = 1 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXs : X36 a L = 1 := X36_r2_of2 a L ha h3s
      have hXt : X36 a (L + a) = 2 := X36_r2_of1_high a (L + a) ha h3t hlt
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r2 a (L + a) ha
        have hy := Y36_mul3_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega

/-! ## Transition lemmas for `r = 4` (`a % 6 = 4`) -/

theorem trans_E_white_r4 {a L : Int} (ha : a % 6 = 4) (ha6 : 6 < a) (hs : isE_r4 a L)
    :
    isS_r4 a ((L - 3)) ∧ phi36 a ((L - 3)) .south = addPoint (phi36 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h6t : (L - 3) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - 3) % 3 = 1 := by omega
      have hXs : X36 a L = -2 := X36_r4_of1 a L ha h3s
      have hXt : X36 a (L - 3) = -2 := X36_r4_of1 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L - 3) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h6t : (L - 3) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - 3) % 3 = 2 := by omega
      have hXs : X36 a L = -1 := X36_r4_of2 a L ha h3s
      have hXt : X36 a (L - 3) = -1 := X36_r4_of2 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L - 3) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h6t : (L - 3) % 6 = 0 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L - 3) % 3 = 0 := by omega
      have hls : a ≤ L := by omega
      have hlt : a ≤ (L - 3) := by omega
      have hXs : X36 a L = 0 := X36_r4_of0_high a L ha h3s hls
      have hXt : X36 a (L - 3) = 0 := X36_r4_of0_high a (L - 3) ha h3t hlt
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L - 3) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r4 {a L : Int} (ha : a % 6 = 4) (ha6 : 6 < a) (hs : isE_r4 a L)
    (hleg : L + 3 ≤ H0 a) :
    isN_r4 a ((L + 3)) ∧ phi36 a ((L + 3)) .north = addPoint (phi36 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h6t : (L + 3) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L + 3) % 3 = 1 := by omega
      have hXs : X36 a L = -2 := X36_r4_of1 a L ha h3s
      have hXt : X36 a (L + 3) = -2 := X36_r4_of1 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L + 3) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h6t : (L + 3) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L + 3) % 3 = 2 := by omega
      have hXs : X36 a L = -1 := X36_r4_of2 a L ha h3s
      have hXt : X36 a (L + 3) = -1 := X36_r4_of2 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L + 3) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h6t : (L + 3) % 6 = 0 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + 3) % 3 = 0 := by omega
      have hls : a ≤ L := by omega
      have hlt : a ≤ (L + 3) := by omega
      have hXs : X36 a L = 0 := X36_r4_of0_high a L ha h3s hls
      have hXt : X36 a (L + 3) = 0 := X36_r4_of0_high a (L + 3) ha h3t hlt
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L + 3) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r4 {a L : Int} (ha : a % 6 = 4) (ha6 : 6 < a) (hs : isN_r4 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r4 a ((L + a)) ∧ phi36 a ((L + a)) .east = addPoint (phi36 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h6t : (L + a) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + a) % 3 = 1 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X36 a L = -3 := X36_r4_of0_low a L ha h3s hls
      have hXt : X36 a (L + a) = -2 := X36_r4_of1 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L + a) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h6t : (L + a) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L + a) % 3 = 2 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hXs : X36 a L = -2 := X36_r4_of1 a L ha h3s
      have hXt : X36 a (L + a) = -1 := X36_r4_of2 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L + a) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right
      have h6t : (L + a) % 6 = 3 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L + a) % 3 = 0 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXs : X36 a L = -1 := X36_r4_of2 a L ha h3s
      have hXt : X36 a (L + a) = 0 := X36_r4_of0_high a (L + a) ha h3t hlt
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L + a) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r4 {a L : Int} (ha : a % 6 = 4) (ha6 : 6 < a) (hs : isN_r4 a L)
    (hleg : 0 ≤ L - a) :
    isW_r4 a ((L - a)) ∧ phi36 a ((L - a)) .west = addPoint (phi36 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h6t : (L - a) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L - a) % 3 = 2 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hls : a ≤ L := by omega
      have hXs : X36 a L = 0 := X36_r4_of0_high a L ha h3s hls
      have hXt : X36 a (L - a) = -1 := X36_r4_of2 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L - a) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h6t : (L - a) % 6 = 0 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - a) % 3 = 0 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXs : X36 a L = -2 := X36_r4_of1 a L ha h3s
      have hXt : X36 a (L - a) = -3 := X36_r4_of0_low a (L - a) ha h3t hlt
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L - a) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h6t : (L - a) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - a) % 3 = 1 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hXs : X36 a L = -1 := X36_r4_of2 a L ha h3s
      have hXt : X36 a (L - a) = -2 := X36_r4_of1 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L - a) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r4 {a L : Int} (ha : a % 6 = 4) (ha6 : 6 < a) (hs : isW_r4 a L)
    :
    isN_r4 a ((L + 3)) ∧ phi36 a ((L + 3)) .north = addPoint (phi36 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h6t : (L + 3) % 6 = 3 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + 3) % 3 = 0 := by omega
      have hls : L ≤ a - 1 := by omega
      have hlt : (L + 3) ≤ a - 1 := by omega
      have hXs : X36 a L = -3 := X36_r4_of0_low a L ha h3s hls
      have hXt : X36 a (L + 3) = -3 := X36_r4_of0_low a (L + 3) ha h3t hlt
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L + 3) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h6t : (L + 3) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L + 3) % 3 = 1 := by omega
      have hXs : X36 a L = -2 := X36_r4_of1 a L ha h3s
      have hXt : X36 a (L + 3) = -2 := X36_r4_of1 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L + 3) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h6t : (L + 3) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L + 3) % 3 = 2 := by omega
      have hXs : X36 a L = -1 := X36_r4_of2 a L ha h3s
      have hXt : X36 a (L + 3) = -1 := X36_r4_of2 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L + 3) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r4 {a L : Int} (ha : a % 6 = 4) (ha6 : 6 < a) (hs : isW_r4 a L)
    (hleg : 0 ≤ L - 3) :
    isS_r4 a ((L - 3)) ∧ phi36 a ((L - 3)) .south = addPoint (phi36 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h6t : (L - 3) % 6 = 3 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L - 3) % 3 = 0 := by omega
      have hls : L ≤ a - 1 := by omega
      have hlt : (L - 3) ≤ a - 1 := by omega
      have hXs : X36 a L = -3 := X36_r4_of0_low a L ha h3s hls
      have hXt : X36 a (L - 3) = -3 := X36_r4_of0_low a (L - 3) ha h3t hlt
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L - 3) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h6t : (L - 3) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - 3) % 3 = 1 := by omega
      have hXs : X36 a L = -2 := X36_r4_of1 a L ha h3s
      have hXt : X36 a (L - 3) = -2 := X36_r4_of1 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L - 3) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h6t : (L - 3) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - 3) % 3 = 2 := by omega
      have hXs : X36 a L = -1 := X36_r4_of2 a L ha h3s
      have hXt : X36 a (L - 3) = -1 := X36_r4_of2 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L - 3) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r4 {a L : Int} (ha : a % 6 = 4) (ha6 : 6 < a) (hs : isS_r4 a L)
    (hleg : 0 ≤ L - a) :
    isW_r4 a ((L - a)) ∧ phi36 a ((L - a)) .west = addPoint (phi36 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h6t : (L - a) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L - a) % 3 = 2 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hls : a ≤ L := by omega
      have hXs : X36 a L = 0 := X36_r4_of0_high a L ha h3s hls
      have hXt : X36 a (L - a) = -1 := X36_r4_of2 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L - a) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h6t : (L - a) % 6 = 0 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - a) % 3 = 0 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXs : X36 a L = -2 := X36_r4_of1 a L ha h3s
      have hXt : X36 a (L - a) = -3 := X36_r4_of0_low a (L - a) ha h3t hlt
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L - a) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h6t : (L - a) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - a) % 3 = 1 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hXs : X36 a L = -1 := X36_r4_of2 a L ha h3s
      have hXt : X36 a (L - a) = -2 := X36_r4_of1 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L - a) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r4 {a L : Int} (ha : a % 6 = 4) (ha6 : 6 < a) (hs : isS_r4 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r4 a ((L + a)) ∧ phi36 a ((L + a)) .east = addPoint (phi36 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h6t : (L + a) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + a) % 3 = 1 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X36 a L = -3 := X36_r4_of0_low a L ha h3s hls
      have hXt : X36 a (L + a) = -2 := X36_r4_of1 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L + a) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h6t : (L + a) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L + a) % 3 = 2 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hXs : X36 a L = -2 := X36_r4_of1 a L ha h3s
      have hXt : X36 a (L + a) = -1 := X36_r4_of2 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L + a) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right
      have h6t : (L + a) % 6 = 3 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L + a) % 3 = 0 := by omega
      have ha3 : a % 3 = 1 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXs : X36 a L = -1 := X36_r4_of2 a L ha h3s
      have hXt : X36 a (L + a) = 0 := X36_r4_of0_high a (L + a) ha h3t hlt
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r4 a (L + a) ha
        have hy := Y36_mul3_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega

/-! ## Transition lemmas for `r = 5` (`a % 6 = 5`) -/

theorem trans_E_white_r5 {a L : Int} (ha : a % 6 = 5) (ha6 : 6 < a) (hs : isE_r5 a L)
    :
    isS_r5 a ((L - 3)) ∧ phi36 a ((L - 3)) .south = addPoint (phi36 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h6t : (L - 3) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - 3) % 3 = 2 := by omega
      have hXs : X36 a L = -1 := X36_r5_of2 a L ha h3s
      have hXt : X36 a (L - 3) = -1 := X36_r5_of2 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L - 3) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h6t : (L - 3) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - 3) % 3 = 1 := by omega
      have hXs : X36 a L = 0 := X36_r5_of1 a L ha h3s
      have hXt : X36 a (L - 3) = 0 := X36_r5_of1 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L - 3) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r5 {a L : Int} (ha : a % 6 = 5) (ha6 : 6 < a) (hs : isE_r5 a L)
    (hleg : L + 3 ≤ H0 a) :
    isN_r5 a ((L + 3)) ∧ phi36 a ((L + 3)) .north = addPoint (phi36 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h6t : (L + 3) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L + 3) % 3 = 2 := by omega
      have hXs : X36 a L = -1 := X36_r5_of2 a L ha h3s
      have hXt : X36 a (L + 3) = -1 := X36_r5_of2 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L + 3) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h6t : (L + 3) % 6 = 1 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L + 3) % 3 = 1 := by omega
      have hXs : X36 a L = 0 := X36_r5_of1 a L ha h3s
      have hXt : X36 a (L + 3) = 0 := X36_r5_of1 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L + 3) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r5 {a L : Int} (ha : a % 6 = 5) (ha6 : 6 < a) (hs : isN_r5 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r5 a ((L + a)) ∧ phi36 a ((L + a)) .east = addPoint (phi36 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h6t : (L + a) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + a) % 3 = 2 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hXs : X36 a L = -2 := X36_r5_of0 a L ha h3s
      have hXt : X36 a (L + a) = -1 := X36_r5_of2 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L + a) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right
      have h6t : (L + a) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L + a) % 3 = 1 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hXs : X36 a L = -1 := X36_r5_of2 a L ha h3s
      have hXt : X36 a (L + a) = 0 := X36_r5_of1 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L + a) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r5 {a L : Int} (ha : a % 6 = 5) (ha6 : 6 < a) (hs : isN_r5 a L)
    (hleg : 0 ≤ L - a) :
    isW_r5 a ((L - a)) ∧ phi36 a ((L - a)) .west = addPoint (phi36 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right
      have h6t : (L - a) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - a) % 3 = 2 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hXs : X36 a L = 0 := X36_r5_of1 a L ha h3s
      have hXt : X36 a (L - a) = -1 := X36_r5_of2 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L - a) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h6t : (L - a) % 6 = 0 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - a) % 3 = 0 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hXs : X36 a L = -1 := X36_r5_of2 a L ha h3s
      have hXt : X36 a (L - a) = -2 := X36_r5_of0 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L - a) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r5 {a L : Int} (ha : a % 6 = 5) (ha6 : 6 < a) (hs : isW_r5 a L)
    :
    isN_r5 a ((L + 3)) ∧ phi36 a ((L + 3)) .north = addPoint (phi36 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h6t : (L + 3) % 6 = 3 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + 3) % 3 = 0 := by omega
      have hXs : X36 a L = -2 := X36_r5_of0 a L ha h3s
      have hXt : X36 a (L + 3) = -2 := X36_r5_of0 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L + 3) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right
      have h6t : (L + 3) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L + 3) % 3 = 2 := by omega
      have hXs : X36 a L = -1 := X36_r5_of2 a L ha h3s
      have hXt : X36 a (L + 3) = -1 := X36_r5_of2 a (L + 3) ha h3t
      have hX : X36 a (L + 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L + 3) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + 3) - (Y36 a L + 1)) = 0 := by omega
        have hz : Y36 a (L + 3) - (Y36 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r5 {a L : Int} (ha : a % 6 = 5) (ha6 : 6 < a) (hs : isW_r5 a L)
    (hleg : 0 ≤ L - 3) :
    isS_r5 a ((L - 3)) ∧ phi36 a ((L - 3)) .south = addPoint (phi36 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h6t : (L - 3) % 6 = 3 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L - 3) % 3 = 0 := by omega
      have hXs : X36 a L = -2 := X36_r5_of0 a L ha h3s
      have hXt : X36 a (L - 3) = -2 := X36_r5_of0 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L - 3) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right
      have h6t : (L - 3) % 6 = 5 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - 3) % 3 = 2 := by omega
      have hXs : X36 a L = -1 := X36_r5_of2 a L ha h3s
      have hXt : X36 a (L - 3) = -1 := X36_r5_of2 a (L - 3) ha h3t
      have hX : X36 a (L - 3) = X36 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L - 3) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - 3) - (Y36 a L + -1)) = 0 := by omega
        have hz : Y36 a (L - 3) - (Y36 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r5 {a L : Int} (ha : a % 6 = 5) (ha6 : 6 < a) (hs : isS_r5 a L)
    (hleg : 0 ≤ L - a) :
    isW_r5 a ((L - a)) ∧ phi36 a ((L - a)) .west = addPoint (phi36 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    constructor
    · right
      have h6t : (L - a) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 1 := by omega
      have h3t : (L - a) % 3 = 2 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hXs : X36 a L = 0 := X36_r5_of1 a L ha h3s
      have hXt : X36 a (L - a) = -1 := X36_r5_of2 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L - a) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h6t : (L - a) % 6 = 0 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L - a) % 3 = 0 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hXs : X36 a L = -1 := X36_r5_of2 a L ha h3s
      have hXt : X36 a (L - a) = -2 := X36_r5_of0 a (L - a) ha h3t
      have hX : X36 a (L - a) = X36 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L - a) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L - a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L - a) - (Y36 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r5 {a L : Int} (ha : a % 6 = 5) (ha6 : 6 < a) (hs : isS_r5 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r5 a ((L + a)) ∧ phi36 a ((L + a)) .east = addPoint (phi36 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a := by simp [H0, ha]
  rcases hs with ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩ | ⟨h6, hlo, hhi⟩
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h6t : (L + a) % 6 = 2 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 0 := by omega
      have h3t : (L + a) % 3 = 2 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hXs : X36 a L = -2 := X36_r5_of0 a L ha h3s
      have hXt : X36 a (L + a) = -1 := X36_r5_of2 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L + a) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right
      have h6t : (L + a) % 6 = 4 := by omega
      exact ⟨h6t, by omega, by omega⟩
    · have h3s : L % 3 = 2 := by omega
      have h3t : (L + a) % 3 = 1 := by omega
      have ha3 : a % 3 = 2 := by omega
      have hXs : X36 a L = -1 := X36_r5_of2 a L ha h3s
      have hXt : X36 a (L + a) = 0 := X36_r5_of1 a (L + a) ha h3t
      have hX : X36 a (L + a) = X36 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi36, addPoint, hX]
      · simp [phi36, addPoint]
        have hy' := Y36_mul3_r5 a (L + a) ha
        have hy := Y36_mul3_r5 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 3 * (Y36 a (L + a) - (Y36 a L + 0)) = 0 := by omega
        have hz : Y36 a (L + a) - (Y36 a L + 0) = 0 := by omega
        omega


/-! ## Closure and recurrence for `r = 1` -/

theorem closure_r1 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 6 = 1) (ha6 : 6 < a) (hs : S36 a s)
    (hleg : 0 ≤ (succPQ a 3 s c).1 ∧ (succPQ a 3 s c).1 ≤ H0 a) :
    S36 a (succPQ a 3 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r1 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r1 ha ha6 hsE
          have hsuc : succPQ a 3 (L, .east) false = ((L - 3), .south) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_E_black_r1 ha ha6 hsE (by have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
  | north =>
      have hsN : isN_r1 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r1 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_N_black_r1 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
  | west =>
      have hsW : isW_r1 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r1 ha ha6 hsW
          have hsuc : succPQ a 3 (L, .west) false = ((L + 3), .north) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_W_black_r1 ha ha6 hsW (by have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
  | south =>
      have hsS : isS_r1 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r1 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_S_black_r1 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1

theorem recurrence_r1 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 6 = 1) (ha6 : 6 < a) (hs : S36 a s)
    (hleg : 0 ≤ (succPQ a 3 s c).1 ∧ (succPQ a 3 s c).1 ≤ H0 a) :
    phi36 a (succPQ a 3 s c).1 (succPQ a 3 s c).2 =
      addPoint (phi36 a s.1 s.2) (u36 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r1 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r1 ha ha6 hsE
          have hsuc : succPQ a 3 (L, .east) false = ((L - 3), .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r1 ha ha6 hsE (by have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r1 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r1 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r1 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r1 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r1 ha ha6 hsW
          have hsuc : succPQ a 3 (L, .west) false = ((L + 3), .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r1 ha ha6 hsW (by have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r1 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r1 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r1 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2

/-! ## Closure and recurrence for `r = 2` -/

theorem closure_r2 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 6 = 2) (ha6 : 6 < a) (hs : S36 a s)
    (hleg : 0 ≤ (succPQ a 3 s c).1 ∧ (succPQ a 3 s c).1 ≤ H0 a) :
    S36 a (succPQ a 3 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r2 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r2 ha ha6 hsE
          have hsuc : succPQ a 3 (L, .east) false = ((L - 3), .south) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_E_black_r2 ha ha6 hsE (by have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
  | north =>
      have hsN : isN_r2 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r2 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_N_black_r2 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
  | west =>
      have hsW : isW_r2 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r2 ha ha6 hsW
          have hsuc : succPQ a 3 (L, .west) false = ((L + 3), .north) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_W_black_r2 ha ha6 hsW (by have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
  | south =>
      have hsS : isS_r2 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r2 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_S_black_r2 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1

theorem recurrence_r2 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 6 = 2) (ha6 : 6 < a) (hs : S36 a s)
    (hleg : 0 ≤ (succPQ a 3 s c).1 ∧ (succPQ a 3 s c).1 ≤ H0 a) :
    phi36 a (succPQ a 3 s c).1 (succPQ a 3 s c).2 =
      addPoint (phi36 a s.1 s.2) (u36 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r2 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r2 ha ha6 hsE
          have hsuc : succPQ a 3 (L, .east) false = ((L - 3), .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r2 ha ha6 hsE (by have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r2 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r2 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r2 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r2 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r2 ha ha6 hsW
          have hsuc : succPQ a 3 (L, .west) false = ((L + 3), .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r2 ha ha6 hsW (by have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r2 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r2 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r2 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2

/-! ## Closure and recurrence for `r = 4` -/

theorem closure_r4 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 6 = 4) (ha6 : 6 < a) (hs : S36 a s)
    (hleg : 0 ≤ (succPQ a 3 s c).1 ∧ (succPQ a 3 s c).1 ≤ H0 a) :
    S36 a (succPQ a 3 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r4 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r4 ha ha6 hsE
          have hsuc : succPQ a 3 (L, .east) false = ((L - 3), .south) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_E_black_r4 ha ha6 hsE (by have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
  | north =>
      have hsN : isN_r4 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r4 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_N_black_r4 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
  | west =>
      have hsW : isW_r4 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r4 ha ha6 hsW
          have hsuc : succPQ a 3 (L, .west) false = ((L + 3), .north) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_W_black_r4 ha ha6 hsW (by have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
  | south =>
      have hsS : isS_r4 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r4 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_S_black_r4 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1

theorem recurrence_r4 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 6 = 4) (ha6 : 6 < a) (hs : S36 a s)
    (hleg : 0 ≤ (succPQ a 3 s c).1 ∧ (succPQ a 3 s c).1 ≤ H0 a) :
    phi36 a (succPQ a 3 s c).1 (succPQ a 3 s c).2 =
      addPoint (phi36 a s.1 s.2) (u36 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r4 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r4 ha ha6 hsE
          have hsuc : succPQ a 3 (L, .east) false = ((L - 3), .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r4 ha ha6 hsE (by have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r4 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r4 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r4 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r4 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r4 ha ha6 hsW
          have hsuc : succPQ a 3 (L, .west) false = ((L + 3), .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r4 ha ha6 hsW (by have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r4 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r4 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r4 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2

/-! ## Closure and recurrence for `r = 5` -/

theorem closure_r5 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 6 = 5) (ha6 : 6 < a) (hs : S36 a s)
    (hleg : 0 ≤ (succPQ a 3 s c).1 ∧ (succPQ a 3 s c).1 ≤ H0 a) :
    S36 a (succPQ a 3 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r5 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r5 ha ha6 hsE
          have hsuc : succPQ a 3 (L, .east) false = ((L - 3), .south) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_E_black_r5 ha ha6 hsE (by have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
  | north =>
      have hsN : isN_r5 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r5 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_N_black_r5 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
  | west =>
      have hsW : isW_r5 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r5 ha ha6 hsW
          have hsuc : succPQ a 3 (L, .west) false = ((L + 3), .north) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_W_black_r5 ha ha6 hsW (by have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
  | south =>
      have hsS : isS_r5 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r5 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1
      | true =>
          have h := trans_S_black_r5 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S36, ha] using h.1

theorem recurrence_r5 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 6 = 5) (ha6 : 6 < a) (hs : S36 a s)
    (hleg : 0 ≤ (succPQ a 3 s c).1 ∧ (succPQ a 3 s c).1 ≤ H0 a) :
    phi36 a (succPQ a 3 s c).1 (succPQ a 3 s c).2 =
      addPoint (phi36 a s.1 s.2) (u36 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r5 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r5 ha ha6 hsE
          have hsuc : succPQ a 3 (L, .east) false = ((L - 3), .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r5 ha ha6 hsE (by have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .east) true = ((L + 3), .north) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r5 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r5 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r5 ha ha6 hsN (by have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r5 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r5 ha ha6 hsW
          have hsuc : succPQ a 3 (L, .west) false = ((L + 3), .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r5 ha ha6 hsW (by have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .west) true = ((L - 3), .south) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r5 a L := by simpa [S36, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r5 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 3 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r5 ha ha6 hsS (by have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 3 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2


/-! ## Bridge to the real trajectory -/

theorem lvl_move_generic (p q : Int) (x : Point) (d : Direction) :
    lvl p q (move x d) = lvl p q x + lamPQ p q d := by
  cases d <;> simp only [lamPQ, lvl, move, Int.mul_add, Int.mul_sub, Int.mul_one] <;> omega

theorem subPoint_move_u (x : Point) (d : Direction) :
    subPoint (move x d) x = u36 d := by
  cases d <;> apply Prod.ext <;> simp only [u36, move, subPoint] <;> omega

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

/-! ## Boundary depth is impossible for `r = 1` -/

theorem isE_r1_H0 (a : Int) (ha : a % 6 = 1) (ha6 : 6 < a) : isE_r1 a (H0 a) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rw [hH]
  left
  constructor <;> omega

/-- **Boundary depth is impossible, `r = 1`.** -/
theorem no_drift_q3_r1_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 6 = 1) (ha6 : 6 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (3, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 3 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 3 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a - 1) ≤ lvl a 3 (wordPos w m)) :
    False := by
  let H : Int := 2 * a - 1
  have hH0 : H0 a = 2 * a - 1 := by simp [H0, ha]
  have hmem : ∀ n, S36 a (sigmaPQ a 3 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r1 a ha).symm
        rw [hHH]
        exact (by simpa [S36, ha] using isE_r1_H0 a ha ha6)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 3 H w M n0 n
        rw [hσ]
        exact closure_r1 (a := a) (s := sigmaPQ a 3 H w M n0 n) (c := w (n0 + n)) ha ha6 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1)); dsimp [H]; omega
            · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
  have hstep : ∀ n, phi36 a (sigmaPQ a 3 H w M n0 (n + 1)).1 (sigmaPQ a 3 H w M n0 (n + 1)).2 =
      addPoint (phi36 a (sigmaPQ a 3 H w M n0 n).1 (sigmaPQ a 3 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 3 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r1 (a := a) (s := sigmaPQ a 3 H w M n0 n) (c := w (n0 + n)) ha ha6 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1)); dsimp [H]; omega
        · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi36 a (sigmaPQ a 3 H w M n0 n).1 (sigmaPQ a 3 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u36 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 3 H w M n0 P = sigmaPQ a 3 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 3 (addPoint (3, -a) (wordPos w n0)) = lvl a 3 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (3, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 3 H w M n0 n)
    (Φ := phi36 a) (P := P) (w := w) (v := (3, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 1`.** -/
theorem q3_depth_bound_r1 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 6 = 1) (ha6 : 6 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 3 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 3 (wordPos (repeatWord P w) m)) :
    2 * a ≤ H := by
  by_cases hlt : H < 2 * a
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 3) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a - 1) ≤ lvl a 3 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a - 1 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (3, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q3_r1_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha6 hper hdir0 hlev0 hmax hminH0
  · omega

/-! ## Boundary depth is impossible for `r = 2` -/

theorem isE_r2_H0 (a : Int) (ha : a % 6 = 2) (ha6 : 6 < a) : isE_r2 a (H0 a) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rw [hH]
  right; right
  constructor <;> omega

/-- **Boundary depth is impossible, `r = 2`.** -/
theorem no_drift_q3_r2_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 6 = 2) (ha6 : 6 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (3, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 3 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 3 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a - 1) ≤ lvl a 3 (wordPos w m)) :
    False := by
  let H : Int := 2 * a - 1
  have hH0 : H0 a = 2 * a - 1 := by simp [H0, ha]
  have hmem : ∀ n, S36 a (sigmaPQ a 3 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r2 a ha).symm
        rw [hHH]
        exact (by simpa [S36, ha] using isE_r2_H0 a ha ha6)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 3 H w M n0 n
        rw [hσ]
        exact closure_r2 (a := a) (s := sigmaPQ a 3 H w M n0 n) (c := w (n0 + n)) ha ha6 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1)); dsimp [H]; omega
            · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
  have hstep : ∀ n, phi36 a (sigmaPQ a 3 H w M n0 (n + 1)).1 (sigmaPQ a 3 H w M n0 (n + 1)).2 =
      addPoint (phi36 a (sigmaPQ a 3 H w M n0 n).1 (sigmaPQ a 3 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 3 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r2 (a := a) (s := sigmaPQ a 3 H w M n0 n) (c := w (n0 + n)) ha ha6 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1)); dsimp [H]; omega
        · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi36 a (sigmaPQ a 3 H w M n0 n).1 (sigmaPQ a 3 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u36 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 3 H w M n0 P = sigmaPQ a 3 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 3 (addPoint (3, -a) (wordPos w n0)) = lvl a 3 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (3, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 3 H w M n0 n)
    (Φ := phi36 a) (P := P) (w := w) (v := (3, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 2`.** -/
theorem q3_depth_bound_r2 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 6 = 2) (ha6 : 6 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 3 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 3 (wordPos (repeatWord P w) m)) :
    2 * a ≤ H := by
  by_cases hlt : H < 2 * a
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 3) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a - 1) ≤ lvl a 3 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a - 1 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (3, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q3_r2_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha6 hper hdir0 hlev0 hmax hminH0
  · omega

/-! ## Boundary depth is impossible for `r = 4` -/

theorem isE_r4_H0 (a : Int) (ha : a % 6 = 4) (ha6 : 6 < a) : isE_r4 a (H0 a) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rw [hH]
  right; right
  constructor <;> omega

/-- **Boundary depth is impossible, `r = 4`.** -/
theorem no_drift_q3_r4_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 6 = 4) (ha6 : 6 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (3, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 3 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 3 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a + 1) ≤ lvl a 3 (wordPos w m)) :
    False := by
  let H : Int := 2 * a + 1
  have hH0 : H0 a = 2 * a + 1 := by simp [H0, ha]
  have hmem : ∀ n, S36 a (sigmaPQ a 3 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r4 a ha).symm
        rw [hHH]
        exact (by simpa [S36, ha] using isE_r4_H0 a ha ha6)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 3 H w M n0 n
        rw [hσ]
        exact closure_r4 (a := a) (s := sigmaPQ a 3 H w M n0 n) (c := w (n0 + n)) ha ha6 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1)); dsimp [H]; omega
            · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
  have hstep : ∀ n, phi36 a (sigmaPQ a 3 H w M n0 (n + 1)).1 (sigmaPQ a 3 H w M n0 (n + 1)).2 =
      addPoint (phi36 a (sigmaPQ a 3 H w M n0 n).1 (sigmaPQ a 3 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 3 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r4 (a := a) (s := sigmaPQ a 3 H w M n0 n) (c := w (n0 + n)) ha ha6 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1)); dsimp [H]; omega
        · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi36 a (sigmaPQ a 3 H w M n0 n).1 (sigmaPQ a 3 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u36 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 3 H w M n0 P = sigmaPQ a 3 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 3 (addPoint (3, -a) (wordPos w n0)) = lvl a 3 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (3, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 3 H w M n0 n)
    (Φ := phi36 a) (P := P) (w := w) (v := (3, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 4`.** -/
theorem q3_depth_bound_r4 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 6 = 4) (ha6 : 6 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 3 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 3 (wordPos (repeatWord P w) m)) :
    2 * a + 2 ≤ H := by
  by_cases hlt : H < 2 * a + 2
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 3) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a + 1) ≤ lvl a 3 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a + 1 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (3, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q3_r4_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha6 hper hdir0 hlev0 hmax hminH0
  · omega

/-! ## Boundary depth is impossible for `r = 5` -/

theorem isE_r5_H0 (a : Int) (ha : a % 6 = 5) (ha6 : 6 < a) : isE_r5 a (H0 a) := by
  have hH : H0 a = 2 * a := by simp [H0, ha]
  rw [hH]
  right
  constructor <;> omega

/-- **Boundary depth is impossible, `r = 5`.** -/
theorem no_drift_q3_r5_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 6 = 5) (ha6 : 6 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (3, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 3 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 3 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a) ≤ lvl a 3 (wordPos w m)) :
    False := by
  let H : Int := 2 * a
  have hH0 : H0 a = 2 * a := by simp [H0, ha]
  have hmem : ∀ n, S36 a (sigmaPQ a 3 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r5 a ha).symm
        rw [hHH]
        exact (by simpa [S36, ha] using isE_r5_H0 a ha ha6)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 3 H w M n0 n
        rw [hσ]
        exact closure_r5 (a := a) (s := sigmaPQ a 3 H w M n0 n) (c := w (n0 + n)) ha ha6 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1)); dsimp [H]; omega
            · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
  have hstep : ∀ n, phi36 a (sigmaPQ a 3 H w M n0 (n + 1)).1 (sigmaPQ a 3 H w M n0 (n + 1)).2 =
      addPoint (phi36 a (sigmaPQ a 3 H w M n0 n).1 (sigmaPQ a 3 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 3 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r5 (a := a) (s := sigmaPQ a 3 H w M n0 n) (c := w (n0 + n)) ha ha6 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1)); dsimp [H]; omega
        · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi36 a (sigmaPQ a 3 H w M n0 n).1 (sigmaPQ a 3 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u36 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 3 H w M n0 P = sigmaPQ a 3 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 3 (addPoint (3, -a) (wordPos w n0)) = lvl a 3 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (3, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 3 H w M n0 n)
    (Φ := phi36 a) (P := P) (w := w) (v := (3, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 5`.** -/
theorem q3_depth_bound_r5 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 6 = 5) (ha6 : 6 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 3 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 3 (wordPos (repeatWord P w) m)) :
    2 * a + 1 ≤ H := by
  by_cases hlt : H < 2 * a + 1
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 3) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a) ≤ lvl a 3 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (3, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q3_r5_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha6 hper hdir0 hlev0 hmax hminH0
  · omega


/-! ## Final combined theorem -/

/-- **Tight parametric `q = 3` depth bound.**  For every `a` with `6 < a` and
`a % 6 ∈ {1, 2, 4, 5}` (equivalently `gcd(a, 3) = 1`), every `ConsistentWord` of
drift `(3, -a)` has level depth at least `H0 a + 1`. -/
theorem q3_depth_bound {a : Int} {P : Nat} {w : Nat → Bool}
    (ha6 : 6 < a) (hres : a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 4 ∨ a % 6 = 5)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 3 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 3 (wordPos (repeatWord P w) m)) :
    (if a % 6 = 1 ∨ a % 6 = 2 then 2 * a else if a % 6 = 4 then 2 * a + 2 else 2 * a + 1) ≤ H := by
  rcases hres with h1 | h2 | h4 | h5
  · have bd := q3_depth_bound_r1 (a := a) (P := P) (w := w) h1 ha6 h hdrift hMex hmaxP hH
    simpa [h1] using bd
  · have bd := q3_depth_bound_r2 (a := a) (P := P) (w := w) h2 ha6 h hdrift hMex hmaxP hH
    simpa [h2] using bd
  · have bd := q3_depth_bound_r4 (a := a) (P := P) (w := w) h4 ha6 h hdrift hMex hmaxP hH
    simpa [h4] using bd
  · have bd := q3_depth_bound_r5 (a := a) (P := P) (w := w) h5 ha6 h hdrift hMex hmaxP hH
    simpa [h5] using bd

end Structural36Q3
end LangtonsAnt

