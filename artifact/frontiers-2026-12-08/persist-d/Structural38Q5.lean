/-
Structural38Q5.lean -- Front D R38 (part B): residues `r ∈ {7, 8, 9}`, bridge and the final tight depth bound.
-/
import Structural38Q5A

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace Structural38Q5

open Structural29 Structural30 Structural31 Structural32 Structural33Pot

/-! ## Transition lemmas for `r = 7` (`a % 10 = 7`) -/

theorem trans_E_white_r7 {a L : Int} (ha : a % 10 = 7) (ha10 : 10 < a) (hs : isE_r7 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r7 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -2 := X5_r7_of2 a L ha h5s
      have h5t : (L - 5) % 5 = 2 := by omega
      have hXt : X5 a (L - 5) = -2 := X5_r7_of2 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L - 5) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L - 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r7_of4 a L ha h5s
      have h5t : (L - 5) % 5 = 4 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r7_of4 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L - 5) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L - 5) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 0 := X5_r7_of1 a L ha h5s
      have h5t : (L - 5) % 5 = 1 := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r7_of1 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L - 5) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r7 {a L : Int} (ha : a % 10 = 7) (ha10 : 10 < a) (hs : isE_r7 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r7 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -2 := X5_r7_of2 a L ha h5s
      have h5t : (L + 5) % 5 = 2 := by omega
      have hXt : X5 a (L + 5) = -2 := X5_r7_of2 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L + 5) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L + 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r7_of4 a L ha h5s
      have h5t : (L + 5) % 5 = 4 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r7_of4 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L + 5) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L + 5) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 0 := X5_r7_of1 a L ha h5s
      have h5t : (L + 5) % 5 = 1 := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r7_of1 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L + 5) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r7 {a L : Int} (ha : a % 10 = 7) (ha10 : 10 < a) (hs : isN_r7 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r7 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -3 := X5_r7_of0 a L ha h5s
      have h5t : (L + a) % 5 = 2 := by omega
      have hXt : X5 a (L + a) = -2 := X5_r7_of2 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L + a) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -2 := X5_r7_of2 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = -1 := X5_r7_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L + a) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right
      have h10t : (L + a) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r7_of4 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r7_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L + a) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r7 {a L : Int} (ha : a % 10 = 7) (ha10 : 10 < a) (hs : isN_r7 a L)
    (hleg : 0 ≤ L - a) :
    isW_r7 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h10t : (L - a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 0 := X5_r7_of1 a L ha h5s
      have h5t : (L - a) % 5 = 4 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r7_of4 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L - a) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -2 := X5_r7_of2 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = -3 := X5_r7_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L - a) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r7_of4 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = -2 := X5_r7_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L - a) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r7 {a L : Int} (ha : a % 10 = 7) (ha10 : 10 < a) (hs : isW_r7 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r7 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h10t : (L + 5) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -3 := X5_r7_of0 a L ha h5s
      have h5t : (L + 5) % 5 = 0 := by omega
      have hXt : X5 a (L + 5) = -3 := X5_r7_of0 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L + 5) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -2 := X5_r7_of2 a L ha h5s
      have h5t : (L + 5) % 5 = 2 := by omega
      have hXt : X5 a (L + 5) = -2 := X5_r7_of2 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L + 5) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L + 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r7_of4 a L ha h5s
      have h5t : (L + 5) % 5 = 4 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r7_of4 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L + 5) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r7 {a L : Int} (ha : a % 10 = 7) (ha10 : 10 < a) (hs : isW_r7 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r7 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h10t : (L - 5) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -3 := X5_r7_of0 a L ha h5s
      have h5t : (L - 5) % 5 = 0 := by omega
      have hXt : X5 a (L - 5) = -3 := X5_r7_of0 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L - 5) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -2 := X5_r7_of2 a L ha h5s
      have h5t : (L - 5) % 5 = 2 := by omega
      have hXt : X5 a (L - 5) = -2 := X5_r7_of2 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L - 5) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L - 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r7_of4 a L ha h5s
      have h5t : (L - 5) % 5 = 4 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r7_of4 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L - 5) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r7 {a L : Int} (ha : a % 10 = 7) (ha10 : 10 < a) (hs : isS_r7 a L)
    (hleg : 0 ≤ L - a) :
    isW_r7 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h10t : (L - a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 0 := X5_r7_of1 a L ha h5s
      have h5t : (L - a) % 5 = 4 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r7_of4 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L - a) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -2 := X5_r7_of2 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = -3 := X5_r7_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L - a) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r7_of4 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = -2 := X5_r7_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L - a) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r7 {a L : Int} (ha : a % 10 = 7) (ha10 : 10 < a) (hs : isS_r7 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r7 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -3 := X5_r7_of0 a L ha h5s
      have h5t : (L + a) % 5 = 2 := by omega
      have hXt : X5 a (L + a) = -2 := X5_r7_of2 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L + a) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -2 := X5_r7_of2 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = -1 := X5_r7_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L + a) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right
      have h10t : (L + a) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r7_of4 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r7_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r7 a (L + a) ha
        have hy := Y5_mul5_r7 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

/-! ## Transition lemmas for `r = 8` (`a % 10 = 8`) -/

theorem trans_E_white_r8 {a L : Int} (ha : a % 10 = 8) (ha10 : 10 < a) (hs : isE_r8 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r8 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; left
      have h10t : (L - 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r8_of1 a L ha h5s
      have h5t : (L - 5) % 5 = 1 := by omega
      have hXt : X5 a (L - 5) = 1 := X5_r8_of1 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L - 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 2 := X5_r8_of4 a L ha h5s
      have h5t : (L - 5) % 5 = 4 := by omega
      have hXt : X5 a (L - 5) = 2 := X5_r8_of4 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L - 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r8_of0 a L ha h5s
      have h5t : (L - 5) % 5 = 0 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r8_of0 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 3 := X5_r8_of2_high a L ha h5s hls
      have h5t : (L - 5) % 5 = 2 := by omega
      have hlt : a ≤ (L - 5) := by omega
      have hXt : X5 a (L - 5) = 3 := X5_r8_of2_high a (L - 5) ha h5t hlt
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r8_of3 a L ha h5s
      have h5t : (L - 5) % 5 = 3 := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r8_of3 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r8 {a L : Int} (ha : a % 10 = 8) (ha10 : 10 < a) (hs : isE_r8 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r8 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; left
      have h10t : (L + 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r8_of1 a L ha h5s
      have h5t : (L + 5) % 5 = 1 := by omega
      have hXt : X5 a (L + 5) = 1 := X5_r8_of1 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L + 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 2 := X5_r8_of4 a L ha h5s
      have h5t : (L + 5) % 5 = 4 := by omega
      have hXt : X5 a (L + 5) = 2 := X5_r8_of4 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L + 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r8_of0 a L ha h5s
      have h5t : (L + 5) % 5 = 0 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r8_of0 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 3 := X5_r8_of2_high a L ha h5s hls
      have h5t : (L + 5) % 5 = 2 := by omega
      have hlt : a ≤ (L + 5) := by omega
      have hXt : X5 a (L + 5) = 3 := X5_r8_of2_high a (L + 5) ha h5t hlt
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r8_of3 a L ha h5s
      have h5t : (L + 5) % 5 = 3 := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r8_of3 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r8 {a L : Int} (ha : a % 10 = 8) (ha10 : 10 < a) (hs : isN_r8 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r8 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; right
      have h10t : (L + a) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r8_of0 a L ha h5s
      have h5t : (L + a) % 5 = 3 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r8_of3 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r8_of3 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = 1 := X5_r8_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r8_of1 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = 2 := X5_r8_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -2 := X5_r8_of2_low a L ha h5s hls
      have h5t : (L + a) % 5 = 0 := by omega
      have hXt : X5 a (L + a) = -1 := X5_r8_of0 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L + a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 2 := X5_r8_of4 a L ha h5s
      have h5t : (L + a) % 5 = 2 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXt : X5 a (L + a) = 3 := X5_r8_of2_high a (L + a) ha h5t hlt
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r8 {a L : Int} (ha : a % 10 = 8) (ha10 : 10 < a) (hs : isN_r8 a L)
    (hleg : 0 ≤ L - a) :
    isW_r8 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r8_of0 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXt : X5 a (L - a) = -2 := X5_r8_of2_low a (L - a) ha h5t hlt
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 3 := X5_r8_of2_high a L ha h5s hls
      have h5t : (L - a) % 5 = 4 := by omega
      have hXt : X5 a (L - a) = 2 := X5_r8_of4 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L - a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r8_of3 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r8_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L - a) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r8_of1 a L ha h5s
      have h5t : (L - a) % 5 = 3 := by omega
      have hXt : X5 a (L - a) = 0 := X5_r8_of3 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 2 := X5_r8_of4 a L ha h5s
      have h5t : (L - a) % 5 = 1 := by omega
      have hXt : X5 a (L - a) = 1 := X5_r8_of1 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r8 {a L : Int} (ha : a % 10 = 8) (ha10 : 10 < a) (hs : isW_r8 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r8 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; left
      have h10t : (L + 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r8_of1 a L ha h5s
      have h5t : (L + 5) % 5 = 1 := by omega
      have hXt : X5 a (L + 5) = 1 := X5_r8_of1 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; left
      have h10t : (L + 5) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -2 := X5_r8_of2_low a L ha h5s hls
      have h5t : (L + 5) % 5 = 2 := by omega
      have hlt : (L + 5) ≤ a - 1 := by omega
      have hXt : X5 a (L + 5) = -2 := X5_r8_of2_low a (L + 5) ha h5t hlt
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L + 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 2 := X5_r8_of4 a L ha h5s
      have h5t : (L + 5) % 5 = 4 := by omega
      have hXt : X5 a (L + 5) = 2 := X5_r8_of4 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L + 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r8_of0 a L ha h5s
      have h5t : (L + 5) % 5 = 0 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r8_of0 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r8_of3 a L ha h5s
      have h5t : (L + 5) % 5 = 3 := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r8_of3 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r8 {a L : Int} (ha : a % 10 = 8) (ha10 : 10 < a) (hs : isW_r8 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r8 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; left
      have h10t : (L - 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r8_of1 a L ha h5s
      have h5t : (L - 5) % 5 = 1 := by omega
      have hXt : X5 a (L - 5) = 1 := X5_r8_of1 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; left
      have h10t : (L - 5) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -2 := X5_r8_of2_low a L ha h5s hls
      have h5t : (L - 5) % 5 = 2 := by omega
      have hlt : (L - 5) ≤ a - 1 := by omega
      have hXt : X5 a (L - 5) = -2 := X5_r8_of2_low a (L - 5) ha h5t hlt
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L - 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 2 := X5_r8_of4 a L ha h5s
      have h5t : (L - 5) % 5 = 4 := by omega
      have hXt : X5 a (L - 5) = 2 := X5_r8_of4 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L - 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r8_of0 a L ha h5s
      have h5t : (L - 5) % 5 = 0 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r8_of0 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r8_of3 a L ha h5s
      have h5t : (L - 5) % 5 = 3 := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r8_of3 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - 5) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r8 {a L : Int} (ha : a % 10 = 8) (ha10 : 10 < a) (hs : isS_r8 a L)
    (hleg : 0 ≤ L - a) :
    isW_r8 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r8_of0 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXt : X5 a (L - a) = -2 := X5_r8_of2_low a (L - a) ha h5t hlt
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 3 := X5_r8_of2_high a L ha h5s hls
      have h5t : (L - a) % 5 = 4 := by omega
      have hXt : X5 a (L - a) = 2 := X5_r8_of4 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L - a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r8_of3 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r8_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L - a) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r8_of1 a L ha h5s
      have h5t : (L - a) % 5 = 3 := by omega
      have hXt : X5 a (L - a) = 0 := X5_r8_of3 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 2 := X5_r8_of4 a L ha h5s
      have h5t : (L - a) % 5 = 1 := by omega
      have hXt : X5 a (L - a) = 1 := X5_r8_of1 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L - a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r8 {a L : Int} (ha : a % 10 = 8) (ha10 : 10 < a) (hs : isS_r8 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r8 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; right
      have h10t : (L + a) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r8_of0 a L ha h5s
      have h5t : (L + a) % 5 = 3 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r8_of3 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r8_of3 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = 1 := X5_r8_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r8_of1 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = 2 := X5_r8_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -2 := X5_r8_of2_low a L ha h5s hls
      have h5t : (L + a) % 5 = 0 := by omega
      have hXt : X5 a (L + a) = -1 := X5_r8_of0 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L + a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 2 := X5_r8_of4 a L ha h5s
      have h5t : (L + a) % 5 = 2 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXt : X5 a (L + a) = 3 := X5_r8_of2_high a (L + a) ha h5t hlt
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r8 a (L + a) ha
        have hy := Y5_mul5_r8 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

/-! ## Transition lemmas for `r = 9` (`a % 10 = 9`) -/

theorem trans_E_white_r9 {a L : Int} (ha : a % 10 = 9) (ha10 : 10 < a) (hs : isE_r9 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r9 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r9_of0 a L ha h5s
      have h5t : (L - 5) % 5 = 0 := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r9_of0 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L - 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r9_of4 a L ha h5s
      have h5t : (L - 5) % 5 = 4 := by omega
      have hXt : X5 a (L - 5) = 1 := X5_r9_of4 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L - 5) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -1 := X5_r9_of1 a L ha h5s
      have h5t : (L - 5) % 5 = 1 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r9_of1 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - 5) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 2 := X5_r9_of3 a L ha h5s
      have h5t : (L - 5) % 5 = 3 := by omega
      have hXt : X5 a (L - 5) = 2 := X5_r9_of3 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r9 {a L : Int} (ha : a % 10 = 9) (ha10 : 10 < a) (hs : isE_r9 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r9 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r9_of0 a L ha h5s
      have h5t : (L + 5) % 5 = 0 := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r9_of0 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L + 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r9_of4 a L ha h5s
      have h5t : (L + 5) % 5 = 4 := by omega
      have hXt : X5 a (L + 5) = 1 := X5_r9_of4 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L + 5) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -1 := X5_r9_of1 a L ha h5s
      have h5t : (L + 5) % 5 = 1 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r9_of1 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + 5) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 2 := X5_r9_of3 a L ha h5s
      have h5t : (L + 5) % 5 = 3 := by omega
      have hXt : X5 a (L + 5) = 2 := X5_r9_of3 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r9 {a L : Int} (ha : a % 10 = 9) (ha10 : 10 < a) (hs : isN_r9 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r9 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -1 := X5_r9_of1 a L ha h5s
      have h5t : (L + a) % 5 = 0 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r9_of0 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r9_of0 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = 1 := X5_r9_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + a) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -2 := X5_r9_of2 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = -1 := X5_r9_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L + a) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r9_of4 a L ha h5s
      have h5t : (L + a) % 5 = 3 := by omega
      have hXt : X5 a (L + a) = 2 := X5_r9_of3 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r9 {a L : Int} (ha : a % 10 = 9) (ha10 : 10 < a) (hs : isN_r9 a L)
    (hleg : 0 ≤ L - a) :
    isW_r9 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -1 := X5_r9_of1 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = -2 := X5_r9_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 2 := X5_r9_of3 a L ha h5s
      have h5t : (L - a) % 5 = 4 := by omega
      have hXt : X5 a (L - a) = 1 := X5_r9_of4 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L - a) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r9_of0 a L ha h5s
      have h5t : (L - a) % 5 = 1 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r9_of1 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r9_of4 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = 0 := X5_r9_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r9 {a L : Int} (ha : a % 10 = 9) (ha10 : 10 < a) (hs : isW_r9 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r9 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r9_of0 a L ha h5s
      have h5t : (L + 5) % 5 = 0 := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r9_of0 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L + 5) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -2 := X5_r9_of2 a L ha h5s
      have h5t : (L + 5) % 5 = 2 := by omega
      have hXt : X5 a (L + 5) = -2 := X5_r9_of2 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L + 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r9_of4 a L ha h5s
      have h5t : (L + 5) % 5 = 4 := by omega
      have hXt : X5 a (L + 5) = 1 := X5_r9_of4 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L + 5) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -1 := X5_r9_of1 a L ha h5s
      have h5t : (L + 5) % 5 = 1 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r9_of1 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r9 {a L : Int} (ha : a % 10 = 9) (ha10 : 10 < a) (hs : isW_r9 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r9 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r9_of0 a L ha h5s
      have h5t : (L - 5) % 5 = 0 := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r9_of0 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L - 5) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -2 := X5_r9_of2 a L ha h5s
      have h5t : (L - 5) % 5 = 2 := by omega
      have hXt : X5 a (L - 5) = -2 := X5_r9_of2 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L - 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r9_of4 a L ha h5s
      have h5t : (L - 5) % 5 = 4 := by omega
      have hXt : X5 a (L - 5) = 1 := X5_r9_of4 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L - 5) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -1 := X5_r9_of1 a L ha h5s
      have h5t : (L - 5) % 5 = 1 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r9_of1 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - 5) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r9 {a L : Int} (ha : a % 10 = 9) (ha10 : 10 < a) (hs : isS_r9 a L)
    (hleg : 0 ≤ L - a) :
    isW_r9 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -1 := X5_r9_of1 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = -2 := X5_r9_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 2 := X5_r9_of3 a L ha h5s
      have h5t : (L - a) % 5 = 4 := by omega
      have hXt : X5 a (L - a) = 1 := X5_r9_of4 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L - a) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r9_of0 a L ha h5s
      have h5t : (L - a) % 5 = 1 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r9_of1 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r9_of4 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = 0 := X5_r9_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L - a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r9 {a L : Int} (ha : a % 10 = 9) (ha10 : 10 < a) (hs : isS_r9 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r9 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -1 := X5_r9_of1 a L ha h5s
      have h5t : (L + a) % 5 = 0 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r9_of0 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r9_of0 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = 1 := X5_r9_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + a) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -2 := X5_r9_of2 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = -1 := X5_r9_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L + a) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r9_of4 a L ha h5s
      have h5t : (L + a) % 5 = 3 := by omega
      have hXt : X5 a (L + a) = 2 := X5_r9_of3 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r9 a (L + a) ha
        have hy := Y5_mul5_r9 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

/-! ## Closure and recurrence for `r = 7` -/

theorem closure_r7 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 7) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    S38 a (succPQ a 5 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r7 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r7 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_E_black_r7 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | north =>
      have hsN : isN_r7 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r7 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_N_black_r7 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | west =>
      have hsW : isW_r7 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r7 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_W_black_r7 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | south =>
      have hsS : isS_r7 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r7 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_S_black_r7 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1

theorem recurrence_r7 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 7) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    phi5 a (succPQ a 5 s c).1 (succPQ a 5 s c).2 =
      addPoint (phi5 a s.1 s.2) (u38 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r7 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r7 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r7 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r7 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r7 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r7 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r7 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r7 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r7 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r7 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r7 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r7 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2

/-! ## Closure and recurrence for `r = 8` -/

theorem closure_r8 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 8) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    S38 a (succPQ a 5 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r8 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r8 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_E_black_r8 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | north =>
      have hsN : isN_r8 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r8 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_N_black_r8 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | west =>
      have hsW : isW_r8 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r8 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_W_black_r8 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | south =>
      have hsS : isS_r8 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r8 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_S_black_r8 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1

theorem recurrence_r8 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 8) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    phi5 a (succPQ a 5 s c).1 (succPQ a 5 s c).2 =
      addPoint (phi5 a s.1 s.2) (u38 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r8 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r8 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r8 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r8 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r8 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r8 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r8 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r8 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r8 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r8 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r8 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r8 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2

/-! ## Closure and recurrence for `r = 9` -/

theorem closure_r9 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 9) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    S38 a (succPQ a 5 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r9 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r9 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_E_black_r9 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | north =>
      have hsN : isN_r9 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r9 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_N_black_r9 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | west =>
      have hsW : isW_r9 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r9 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_W_black_r9 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | south =>
      have hsS : isS_r9 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r9 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_S_black_r9 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1

theorem recurrence_r9 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 9) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    phi5 a (succPQ a 5 s c).1 (succPQ a 5 s c).2 =
      addPoint (phi5 a s.1 s.2) (u38 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r9 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r9 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r9 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r9 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r9 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r9 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r9 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r9 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r9 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r9 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r9 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r9 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2


/-! ## Bridge to the real trajectory -/

theorem lvl_move_generic (p q : Int) (x : Point) (d : Direction) :
    lvl p q (move x d) = lvl p q x + lamPQ p q d := by
  cases d <;> simp only [lamPQ, lvl, move, Int.mul_add, Int.mul_sub, Int.mul_one] <;> omega

theorem subPoint_move_u (x : Point) (d : Direction) :
    subPoint (move x d) x = u38 d := by
  cases d <;> apply Prod.ext <;> simp only [u38, move, subPoint] <;> omega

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

theorem isE_r1_H0 (a : Int) (ha : a % 10 = 1) (ha10 : 10 < a) : isE_r1 a (H0 a) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rw [hH]
  right; left
  constructor <;> omega

/-- **Boundary depth is impossible, `r = 1`.** -/
theorem no_drift_q5_r1_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 10 = 1) (ha10 : 10 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (5, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 5 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 5 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a + 1) ≤ lvl a 5 (wordPos w m)) :
    False := by
  let H : Int := 2 * a + 1
  have hH0 : H0 a = 2 * a + 1 := by simp [H0, ha]
  have hmem : ∀ n, S38 a (sigmaPQ a 5 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r1 a ha).symm
        rw [hHH]
        exact (by simpa [S38, ha] using isE_r1_H0 a ha ha10)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 5 H w M n0 n
        rw [hσ]
        exact closure_r1 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1)); dsimp [H]; omega
            · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
  have hstep : ∀ n, phi5 a (sigmaPQ a 5 H w M n0 (n + 1)).1 (sigmaPQ a 5 H w M n0 (n + 1)).2 =
      addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 5 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r1 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1)); dsimp [H]; omega
        · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u38 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 5 H w M n0 P = sigmaPQ a 5 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 5 (addPoint (5, -a) (wordPos w n0)) = lvl a 5 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (5, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 5 H w M n0 n)
    (Φ := phi5 a) (P := P) (w := w) (v := (5, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 1`.** -/
theorem q5_depth_bound_r1 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 10 = 1) (ha10 : 10 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (5, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 5 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 5 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 5 (wordPos (repeatWord P w) m)) :
    2 * a + 2 ≤ H := by
  by_cases hlt : H < 2 * a + 2
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 5) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a + 1) ≤ lvl a 5 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a + 1 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (5, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q5_r1_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha10 hper hdir0 hlev0 hmax hminH0
  · omega

/-! ## Boundary depth is impossible for `r = 2` -/

theorem isE_r2_H0 (a : Int) (ha : a % 10 = 2) (ha10 : 10 < a) : isE_r2 a (H0 a) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rw [hH]
  right; right; right; right
  constructor <;> omega

/-- **Boundary depth is impossible, `r = 2`.** -/
theorem no_drift_q5_r2_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 10 = 2) (ha10 : 10 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (5, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 5 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 5 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a + 3) ≤ lvl a 5 (wordPos w m)) :
    False := by
  let H : Int := 2 * a + 3
  have hH0 : H0 a = 2 * a + 3 := by simp [H0, ha]
  have hmem : ∀ n, S38 a (sigmaPQ a 5 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r2 a ha).symm
        rw [hHH]
        exact (by simpa [S38, ha] using isE_r2_H0 a ha ha10)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 5 H w M n0 n
        rw [hσ]
        exact closure_r2 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1)); dsimp [H]; omega
            · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
  have hstep : ∀ n, phi5 a (sigmaPQ a 5 H w M n0 (n + 1)).1 (sigmaPQ a 5 H w M n0 (n + 1)).2 =
      addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 5 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r2 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1)); dsimp [H]; omega
        · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u38 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 5 H w M n0 P = sigmaPQ a 5 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 5 (addPoint (5, -a) (wordPos w n0)) = lvl a 5 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (5, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 5 H w M n0 n)
    (Φ := phi5 a) (P := P) (w := w) (v := (5, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 2`.** -/
theorem q5_depth_bound_r2 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 10 = 2) (ha10 : 10 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (5, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 5 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 5 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 5 (wordPos (repeatWord P w) m)) :
    2 * a + 4 ≤ H := by
  by_cases hlt : H < 2 * a + 4
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 5) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a + 3) ≤ lvl a 5 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a + 3 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (5, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q5_r2_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha10 hper hdir0 hlev0 hmax hminH0
  · omega

/-! ## Boundary depth is impossible for `r = 3` -/

theorem isE_r3_H0 (a : Int) (ha : a % 10 = 3) (ha10 : 10 < a) : isE_r3 a (H0 a) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rw [hH]
  right; right
  constructor <;> omega

/-- **Boundary depth is impossible, `r = 3`.** -/
theorem no_drift_q5_r3_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 10 = 3) (ha10 : 10 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (5, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 5 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 5 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a - 1) ≤ lvl a 5 (wordPos w m)) :
    False := by
  let H : Int := 2 * a - 1
  have hH0 : H0 a = 2 * a - 1 := by simp [H0, ha]
  have hmem : ∀ n, S38 a (sigmaPQ a 5 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r3 a ha).symm
        rw [hHH]
        exact (by simpa [S38, ha] using isE_r3_H0 a ha ha10)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 5 H w M n0 n
        rw [hσ]
        exact closure_r3 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1)); dsimp [H]; omega
            · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
  have hstep : ∀ n, phi5 a (sigmaPQ a 5 H w M n0 (n + 1)).1 (sigmaPQ a 5 H w M n0 (n + 1)).2 =
      addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 5 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r3 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1)); dsimp [H]; omega
        · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u38 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 5 H w M n0 P = sigmaPQ a 5 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 5 (addPoint (5, -a) (wordPos w n0)) = lvl a 5 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (5, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 5 H w M n0 n)
    (Φ := phi5 a) (P := P) (w := w) (v := (5, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 3`.** -/
theorem q5_depth_bound_r3 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 10 = 3) (ha10 : 10 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (5, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 5 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 5 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 5 (wordPos (repeatWord P w) m)) :
    2 * a ≤ H := by
  by_cases hlt : H < 2 * a
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 5) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a - 1) ≤ lvl a 5 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a - 1 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (5, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q5_r3_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha10 hper hdir0 hlev0 hmax hminH0
  · omega

/-! ## Boundary depth is impossible for `r = 4` -/

theorem isE_r4_H0 (a : Int) (ha : a % 10 = 4) (ha10 : 10 < a) : isE_r4 a (H0 a) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rw [hH]
  right; right; right; right
  constructor <;> omega

/-- **Boundary depth is impossible, `r = 4`.** -/
theorem no_drift_q5_r4_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 10 = 4) (ha10 : 10 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (5, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 5 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 5 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a - 1) ≤ lvl a 5 (wordPos w m)) :
    False := by
  let H : Int := 2 * a - 1
  have hH0 : H0 a = 2 * a - 1 := by simp [H0, ha]
  have hmem : ∀ n, S38 a (sigmaPQ a 5 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r4 a ha).symm
        rw [hHH]
        exact (by simpa [S38, ha] using isE_r4_H0 a ha ha10)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 5 H w M n0 n
        rw [hσ]
        exact closure_r4 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1)); dsimp [H]; omega
            · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
  have hstep : ∀ n, phi5 a (sigmaPQ a 5 H w M n0 (n + 1)).1 (sigmaPQ a 5 H w M n0 (n + 1)).2 =
      addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 5 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r4 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1)); dsimp [H]; omega
        · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u38 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 5 H w M n0 P = sigmaPQ a 5 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 5 (addPoint (5, -a) (wordPos w n0)) = lvl a 5 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (5, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 5 H w M n0 n)
    (Φ := phi5 a) (P := P) (w := w) (v := (5, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 4`.** -/
theorem q5_depth_bound_r4 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 10 = 4) (ha10 : 10 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (5, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 5 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 5 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 5 (wordPos (repeatWord P w) m)) :
    2 * a ≤ H := by
  by_cases hlt : H < 2 * a
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 5) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a - 1) ≤ lvl a 5 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a - 1 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (5, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q5_r4_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha10 hper hdir0 hlev0 hmax hminH0
  · omega

/-! ## Boundary depth is impossible for `r = 6` -/

theorem isE_r6_H0 (a : Int) (ha : a % 10 = 6) (ha10 : 10 < a) : isE_r6 a (H0 a) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rw [hH]
  right; right; right; right
  constructor <;> omega

/-- **Boundary depth is impossible, `r = 6`.** -/
theorem no_drift_q5_r6_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 10 = 6) (ha10 : 10 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (5, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 5 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 5 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a + 3) ≤ lvl a 5 (wordPos w m)) :
    False := by
  let H : Int := 2 * a + 3
  have hH0 : H0 a = 2 * a + 3 := by simp [H0, ha]
  have hmem : ∀ n, S38 a (sigmaPQ a 5 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r6 a ha).symm
        rw [hHH]
        exact (by simpa [S38, ha] using isE_r6_H0 a ha ha10)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 5 H w M n0 n
        rw [hσ]
        exact closure_r6 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1)); dsimp [H]; omega
            · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
  have hstep : ∀ n, phi5 a (sigmaPQ a 5 H w M n0 (n + 1)).1 (sigmaPQ a 5 H w M n0 (n + 1)).2 =
      addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 5 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r6 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1)); dsimp [H]; omega
        · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u38 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 5 H w M n0 P = sigmaPQ a 5 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 5 (addPoint (5, -a) (wordPos w n0)) = lvl a 5 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (5, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 5 H w M n0 n)
    (Φ := phi5 a) (P := P) (w := w) (v := (5, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 6`.** -/
theorem q5_depth_bound_r6 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 10 = 6) (ha10 : 10 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (5, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 5 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 5 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 5 (wordPos (repeatWord P w) m)) :
    2 * a + 4 ≤ H := by
  by_cases hlt : H < 2 * a + 4
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 5) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a + 3) ≤ lvl a 5 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a + 3 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (5, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q5_r6_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha10 hper hdir0 hlev0 hmax hminH0
  · omega

/-! ## Boundary depth is impossible for `r = 7` -/

theorem isE_r7_H0 (a : Int) (ha : a % 10 = 7) (ha10 : 10 < a) : isE_r7 a (H0 a) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rw [hH]
  right; right
  constructor <;> omega

/-- **Boundary depth is impossible, `r = 7`.** -/
theorem no_drift_q5_r7_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 10 = 7) (ha10 : 10 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (5, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 5 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 5 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a + 2) ≤ lvl a 5 (wordPos w m)) :
    False := by
  let H : Int := 2 * a + 2
  have hH0 : H0 a = 2 * a + 2 := by simp [H0, ha]
  have hmem : ∀ n, S38 a (sigmaPQ a 5 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r7 a ha).symm
        rw [hHH]
        exact (by simpa [S38, ha] using isE_r7_H0 a ha ha10)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 5 H w M n0 n
        rw [hσ]
        exact closure_r7 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1)); dsimp [H]; omega
            · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
  have hstep : ∀ n, phi5 a (sigmaPQ a 5 H w M n0 (n + 1)).1 (sigmaPQ a 5 H w M n0 (n + 1)).2 =
      addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 5 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r7 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1)); dsimp [H]; omega
        · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u38 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 5 H w M n0 P = sigmaPQ a 5 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 5 (addPoint (5, -a) (wordPos w n0)) = lvl a 5 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (5, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 5 H w M n0 n)
    (Φ := phi5 a) (P := P) (w := w) (v := (5, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 7`.** -/
theorem q5_depth_bound_r7 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 10 = 7) (ha10 : 10 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (5, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 5 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 5 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 5 (wordPos (repeatWord P w) m)) :
    2 * a + 3 ≤ H := by
  by_cases hlt : H < 2 * a + 3
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 5) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a + 2) ≤ lvl a 5 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a + 2 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (5, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q5_r7_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha10 hper hdir0 hlev0 hmax hminH0
  · omega

/-! ## Boundary depth is impossible for `r = 8` -/

theorem isE_r8_H0 (a : Int) (ha : a % 10 = 8) (ha10 : 10 < a) : isE_r8 a (H0 a) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rw [hH]
  right; right; right; right
  constructor <;> omega

/-- **Boundary depth is impossible, `r = 8`.** -/
theorem no_drift_q5_r8_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 10 = 8) (ha10 : 10 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (5, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 5 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 5 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a + 2) ≤ lvl a 5 (wordPos w m)) :
    False := by
  let H : Int := 2 * a + 2
  have hH0 : H0 a = 2 * a + 2 := by simp [H0, ha]
  have hmem : ∀ n, S38 a (sigmaPQ a 5 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r8 a ha).symm
        rw [hHH]
        exact (by simpa [S38, ha] using isE_r8_H0 a ha ha10)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 5 H w M n0 n
        rw [hσ]
        exact closure_r8 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1)); dsimp [H]; omega
            · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
  have hstep : ∀ n, phi5 a (sigmaPQ a 5 H w M n0 (n + 1)).1 (sigmaPQ a 5 H w M n0 (n + 1)).2 =
      addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 5 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r8 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1)); dsimp [H]; omega
        · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u38 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 5 H w M n0 P = sigmaPQ a 5 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 5 (addPoint (5, -a) (wordPos w n0)) = lvl a 5 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (5, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 5 H w M n0 n)
    (Φ := phi5 a) (P := P) (w := w) (v := (5, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 8`.** -/
theorem q5_depth_bound_r8 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 10 = 8) (ha10 : 10 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (5, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 5 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 5 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 5 (wordPos (repeatWord P w) m)) :
    2 * a + 3 ≤ H := by
  by_cases hlt : H < 2 * a + 3
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 5) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a + 2) ≤ lvl a 5 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a + 2 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (5, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q5_r8_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha10 hper hdir0 hlev0 hmax hminH0
  · omega

/-! ## Boundary depth is impossible for `r = 9` -/

theorem isE_r9_H0 (a : Int) (ha : a % 10 = 9) (ha10 : 10 < a) : isE_r9 a (H0 a) := by
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rw [hH]
  left
  constructor <;> omega

/-- **Boundary depth is impossible, `r = 9`.** -/
theorem no_drift_q5_r9_of_depth {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : a % 10 = 9) (ha10 : 10 < a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (5, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 5 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 5 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a + 2) ≤ lvl a 5 (wordPos w m)) :
    False := by
  let H : Int := 2 * a + 2
  have hH0 : H0 a = 2 * a + 2 := by simp [H0, ha]
  have hmem : ∀ n, S38 a (sigmaPQ a 5 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        have hHH : H = H0 a := by dsimp [H]; exact (H0_r9 a ha).symm
        rw [hHH]
        exact (by simpa [S38, ha] using isE_r9_H0 a ha ha10)
    | succ n ih =>
        have hσ := sigmaPQ_succ a 5 H w M n0 n
        rw [hσ]
        exact closure_r9 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1)); dsimp [H]; omega
            · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
  have hstep : ∀ n, phi5 a (sigmaPQ a 5 H w M n0 (n + 1)).1 (sigmaPQ a 5 H w M n0 (n + 1)).2 =
      addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 5 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence_r9 (a := a) (s := sigmaPQ a 5 H w M n0 n) (c := w (n0 + n)) ha ha10 (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1)); dsimp [H]; omega
        · have := hmax (n0 + (n + 1)); dsimp [H]; omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi5 a (sigmaPQ a 5 H w M n0 n).1 (sigmaPQ a 5 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u38 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 5 H w M n0 P = sigmaPQ a 5 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 5 (addPoint (5, -a) (wordPos w n0)) = lvl a 5 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (5, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (5, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 5 H w M n0 n)
    (Φ := phi5 a) (P := P) (w := w) (v := (5, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight depth bound for `r = 9`.** -/
theorem q5_depth_bound_r9 {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : a % 10 = 9) (ha10 : 10 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (5, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 5 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 5 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 5 (wordPos (repeatWord P w) m)) :
    2 * a + 3 ≤ H := by
  by_cases hlt : H < 2 * a + 3
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 5) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a + 2) ≤ lvl a 5 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a + 2 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (5, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q5_r9_of_depth (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha ha10 hper hdir0 hlev0 hmax hminH0
  · omega


/-! ## Final combined theorem -/

/-- **Tight parametric `q = 5` depth bound.**  For every `a` with `10 < a` and
`a % 10 ∈ {1, 2, 3, 4, 6, 7, 8, 9}` (equivalently `gcd(a, 5) = 1`), every
`ConsistentWord` of drift `(5, -a)` has level depth at least `H0 a + 1`. -/
theorem q5_depth_bound {a : Int} {P : Nat} {w : Nat → Bool}
    (ha10 : 10 < a)
    (hres : a % 10 = 1 ∨ a % 10 = 2 ∨ a % 10 = 3 ∨ a % 10 = 4 ∨
            a % 10 = 6 ∨ a % 10 = 7 ∨ a % 10 = 8 ∨ a % 10 = 9)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (5, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 5 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 5 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 5 (wordPos (repeatWord P w) m)) :
    (if a % 10 = 1 then 2 * a + 2 else if a % 10 = 2 then 2 * a + 4
     else if a % 10 = 3 then 2 * a else if a % 10 = 4 then 2 * a
     else if a % 10 = 6 then 2 * a + 4 else if a % 10 = 7 then 2 * a + 3
     else if a % 10 = 8 then 2 * a + 3 else 2 * a + 3) ≤ H := by
  rcases hres with h1 | h2 | h3 | h4 | h6 | h7 | h8 | h9
  · have bd := q5_depth_bound_r1 (a := a) (P := P) (w := w) h1 ha10 h hdrift hMex hmaxP hH
    simpa [h1] using bd
  · have bd := q5_depth_bound_r2 (a := a) (P := P) (w := w) h2 ha10 h hdrift hMex hmaxP hH
    simpa [h2] using bd
  · have bd := q5_depth_bound_r3 (a := a) (P := P) (w := w) h3 ha10 h hdrift hMex hmaxP hH
    simpa [h3] using bd
  · have bd := q5_depth_bound_r4 (a := a) (P := P) (w := w) h4 ha10 h hdrift hMex hmaxP hH
    simpa [h4] using bd
  · have bd := q5_depth_bound_r6 (a := a) (P := P) (w := w) h6 ha10 h hdrift hMex hmaxP hH
    simpa [h6] using bd
  · have bd := q5_depth_bound_r7 (a := a) (P := P) (w := w) h7 ha10 h hdrift hMex hmaxP hH
    simpa [h7] using bd
  · have bd := q5_depth_bound_r8 (a := a) (P := P) (w := w) h8 ha10 h hdrift hMex hmaxP hH
    simpa [h8] using bd
  · have bd := q5_depth_bound_r9 (a := a) (P := P) (w := w) h9 ha10 h hdrift hMex hmaxP hH
    simpa [h9] using bd

end Structural38Q5
end LangtonsAnt

