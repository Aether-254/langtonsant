/-
Structural30.lean -- Round 30 pure-kernel results for research track D.

Mission (Round 29 handoff, action 1): close the `ConsistentWord` bridge for the
oblique drift family `v = (b, -a)` with `0 < b < a`, i.e. the family called
`(i_3)` in Round 25, *without* a separate `dir_0 = north` branch.

Conventions.  For `(i_3)` the level form is `F(x,y) = a*x + b*y` with
`0 < b < a` (east weight `a`, north weight `b`), and the drift is
`v = (b, -a)`, so that `F(v) = a*b + b*(-a) = 0`: the level is *invariant along
the drift*.  In `Structural29` notation `lvl p q (x,y) = p*x + q*y`, this is
`p = a`, `q = b`, and `0 < q < p`, exactly the hypothesis `hqp : q < p` of the
Round 29 unit-square forcing theorem.  The unit square of `Structural29` is
`S, W, N, E`, so its vertices `(0,0), (0,-1), (-1,-1), (-1,0)` all have level
`0`; they are exactly the level-neutral unit steps.

Contents
  Section 1  level arithmetic: `lvl` is additive, scales, kills `SameClass`
             when the drift is level-neutral, and is periodic on the periodic
             extension `repeatWord P w`.
  Section 2  `dir_east_of_top_white`: at the top level, a white read with a
             predecessor forces the heading to be east.  (`north` / `west` exit
             the top level at once; `south` would have entered it from above.)
  Section 3  the `P`-free versions `step1' .. step4'` of the Round 29 forcing
             steps, and `trace_block`: a full period of blocks returns the pose.
  Section 4  `drift_mem_unit_square_shift`: the Round 29 vertex conclusion for
             a trajectory started at an arbitrary index `n0`.
  Section 5  argmax / argmin of the level over one period (list fold).
  Section 6  the main Round 30 theorem `oblique_drift_level_gap` (a `P`-
             independent lower bound `min (2a) (a + 2b)` on the level depth),
             and the self-contained `oblique_drift_spread`.
  Section 7  explicit instances `(3,-5)` and `(1,-3)`.
-/

import Structural29

namespace LangtonsAnt
namespace Structural30

open Structural29

/-! ## 1. Level arithmetic -/

theorem lvl_addPoint (p q : Int) (x y : Point) :
    lvl p q (addPoint x y) = lvl p q x + lvl p q y := by
  simp only [lvl, addPoint, Int.mul_add]
  omega

theorem lvl_zero_zero (p q : Int) : lvl p q (0, 0) = 0 := by
  simp only [lvl]
  omega

theorem lvl_scalePoint (p q : Int) (v : Point) (z : Int) :
    lvl p q (scalePoint v z) = z * lvl p q v := by
  simp only [lvl, scalePoint, Int.mul_add]
  rw [Int.mul_left_comm p z v.1, Int.mul_left_comm q z v.2]

theorem lvl_subPoint (p q : Int) (x y : Point) :
    lvl p q (subPoint x y) = lvl p q x - lvl p q y := by
  simp only [lvl, subPoint, Int.mul_sub]
  omega

/-- A level-neutral drift makes `lvl` constant on translation classes. -/
theorem lvl_sameClass {p q : Int} {v x y : Point} (hv : lvl p q v = 0)
    (h : Drift.SameClass v x y) : lvl p q x = lvl p q y := by
  obtain ⟨z, rfl⟩ := h
  rw [lvl_addPoint, lvl_scalePoint, hv]
  simp

/-- On the periodic extension the level only depends on the phase `n % P`. -/
theorem lvl_repeatWord_mod {p q : Int} {P : Nat} {w : Nat → Bool}
    (hd : (wordTrace w P).2 = .north) (hv : lvl p q (wordDrift P w) = 0) (n : Nat) :
    lvl p q (wordPos (repeatWord P w) n) =
      lvl p q (wordPos (repeatWord P w) (n % P)) := by
  rw [repeatWord_position hd n, lvl_addPoint, lvl_scalePoint, hv]
  simp

theorem lvl_consistentWord_pos {P : Nat} {w : Nat → Bool} (h : ConsistentWord P w) :
    0 < P := by
  rcases Nat.eq_zero_or_pos P with rfl | hpos
  · exact absurd rfl h.2.1
  · exact hpos

/-! ## 2. Top level plus a white read forces the heading east -/

/-- At a phase `j > 0` of maximal level, a *white* read forces the heading to be
east.  Case analysis on the heading (white turns right):
`north -> east` raises the level by `p`; `west -> north` raises it by `q`;
`south` would mean the predecessor sits one `q` above the maximum. -/
theorem dir_east_of_top_white {p q : Int} {w : Nat → Bool} {M : Int} {j : Nat}
    (hp : 0 < p) (hq : 0 < q) (hj : 0 < j) (hw : w j = false)
    (hlev : lvl p q (wordPos w j) = M)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M) :
    (wordTrace w j).2 = .east := by
  cases hdir : (wordTrace w j).2 with
  | north =>
      exfalso
      have hstep : wordTrace w (j + 1) =
          (move (wordTrace w j).1 (turn (w j) (wordTrace w j).2),
            turn (w j) (wordTrace w j).2) := rfl
      have ht : turn (w j) (wordTrace w j).2 = Direction.east := by rw [hw, hdir]; rfl
      have hpos : wordPos w (j + 1) = move (wordPos w j) .east := by
        simp only [wordPos, hstep, ht]
      have hlvl : lvl p q (wordPos w (j + 1)) = lvl p q (wordPos w j) + p := by
        rw [hpos, lvl_move_east]
      have := hmax (j + 1)
      omega
  | east => rfl
  | south =>
      exfalso
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hstep : wordTrace w (k + 1) =
          (move (wordTrace w k).1 (turn (w k) (wordTrace w k).2),
            turn (w k) (wordTrace w k).2) := rfl
      have hdirk : turn (w k) (wordTrace w k).2 = Direction.south := by
        rw [← hdir]
        exact (congrArg Prod.snd hstep).symm
      have hpos : wordPos w (k + 1) = move (wordPos w k) .south := by
        simp only [wordPos, hstep, hdirk]
      have hpos' : wordPos w k = move (wordPos w (k + 1)) .north := by
        rw [hpos]
        apply Prod.ext <;> simp only [move] <;> omega
      have hlvl : lvl p q (wordPos w k) = lvl p q (wordPos w (k + 1)) + q := by
        rw [hpos', lvl_move_north]
      have := hmax k
      omega
  | west =>
      exfalso
      have hstep : wordTrace w (j + 1) =
          (move (wordTrace w j).1 (turn (w j) (wordTrace w j).2),
            turn (w j) (wordTrace w j).2) := rfl
      have ht : turn (w j) (wordTrace w j).2 = Direction.north := by rw [hw, hdir]; rfl
      have hpos : wordPos w (j + 1) = move (wordPos w j) .north := by
        simp only [wordPos, hstep, ht]
      have hlvl : lvl p q (wordPos w (j + 1)) = lvl p q (wordPos w j) + q := by
        rw [hpos, lvl_move_north]
      have := hmax (j + 1)
      omega

/-! ## 3. The `P`-free forcing steps and the block-return lemma -/

/-- Round 29 `step1` without the `n + 1 <= P` side condition: the level bounds
are required for *all* indices, which is what periodicity supplies. -/
theorem step1' {p q : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (hdir : (wordTrace w n).2 = .east)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ lvl p q (wordPos w n)) :
    w n = false ∧ wordTrace w (n + 1) = (move (wordTrace w n).1 .south, .south) := by
  have hw : w n = false := by
    cases hw : w n
    · rfl
    · exfalso
      have hstep : wordTrace w (n + 1) =
          (move (wordTrace w n).1 (turn (w n) (wordTrace w n).2),
            turn (w n) (wordTrace w n).2) := rfl
      have ht : turn true (wordTrace w n).2 = Direction.north := by rw [hdir]; rfl
      have hpos : wordPos w (n + 1) = move (wordPos w n) .north := by
        simp only [wordPos, hstep, hw, ht]
      have hlvl : lvl p q (wordPos w (n + 1)) = lvl p q (wordPos w n) + q := by
        rw [hpos, lvl_move_north]
      have := hmax (n + 1)
      omega
  refine ⟨hw, ?_⟩
  have hstep : wordTrace w (n + 1) =
      (move (wordTrace w n).1 (turn (w n) (wordTrace w n).2),
        turn (w n) (wordTrace w n).2) := rfl
  rw [hstep, hw, hdir]
  rfl

theorem step2' {p q : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (hqp : q < p) (hdir : (wordTrace w n).2 = .east)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ lvl p q (wordPos w n)) :
    w (n + 1) = false ∧
      wordTrace w (n + 2) =
        (move (move (wordTrace w n).1 .south) .west, .west) := by
  obtain ⟨hw0, e1⟩ := step1' (p := p) (q := q) hq hdir hmax
  have hdir1 : (wordTrace w (n + 1)).2 = .south := by rw [e1]
  have hpos1 : wordPos w (n + 1) = move (wordPos w n) .south := by
    simp only [wordPos, e1]
  have hL1 : lvl p q (wordPos w (n + 1)) = lvl p q (wordPos w n) - q := by
    rw [hpos1, lvl_move_south]
  have hw : w (n + 1) = false := by
    cases hw : w (n + 1)
    · rfl
    · exfalso
      have hstep : wordTrace w (n + 1 + 1) =
          (move (wordTrace w (n + 1)).1 (turn (w (n + 1)) (wordTrace w (n + 1)).2),
            turn (w (n + 1)) (wordTrace w (n + 1)).2) := rfl
      have ht : turn true (wordTrace w (n + 1)).2 = Direction.east := by
        rw [hdir1]; rfl
      have hpos : wordPos w (n + 1 + 1) = move (wordPos w (n + 1)) .east := by
        simp only [wordPos, hstep, hw, ht]
      have hlvl : lvl p q (wordPos w (n + 1 + 1)) = lvl p q (wordPos w (n + 1)) + p := by
        rw [hpos, lvl_move_east]
      have := hmax (n + 1 + 1)
      omega
  refine ⟨hw, ?_⟩
  have hstep : wordTrace w (n + 1 + 1) =
      (move (wordTrace w (n + 1)).1 (turn (w (n + 1)) (wordTrace w (n + 1)).2),
        turn (w (n + 1)) (wordTrace w (n + 1)).2) := rfl
  rw [hstep, hw, hdir1, e1]
  rfl

theorem step3' {p q H : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (hqp : q < p) (hH2 : H < p + 2 * q)
    (hdir : (wordTrace w n).2 = .east)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ lvl p q (wordPos w n))
    (hmin : ∀ m, lvl p q (wordPos w n) - H ≤ lvl p q (wordPos w m)) :
    w (n + 2) = false ∧
      wordTrace w (n + 3) =
        (move (move (move (wordTrace w n).1 .south) .west) .north, .north) := by
  obtain ⟨hw0, e1⟩ := step1' (p := p) (q := q) hq hdir hmax
  obtain ⟨hw1, e2⟩ := step2' (p := p) (q := q) hq hqp hdir hmax
  have hdir2 : (wordTrace w (n + 1 + 1)).2 = .west := by rw [e2]
  have hpos2 : wordPos w (n + 1 + 1) = move (move (wordPos w n) .south) .west := by
    simp only [wordPos, e2]
  have hL2 : lvl p q (wordPos w (n + 1 + 1)) = lvl p q (wordPos w n) - q - p := by
    rw [hpos2, lvl_move_west, lvl_move_south]
  have hw : w (n + 1 + 1) = false := by
    cases hw : w (n + 1 + 1)
    · rfl
    · exfalso
      have hstep : wordTrace w (n + 1 + 1 + 1) =
          (move (wordTrace w (n + 1 + 1)).1
              (turn (w (n + 1 + 1)) (wordTrace w (n + 1 + 1)).2),
            turn (w (n + 1 + 1)) (wordTrace w (n + 1 + 1)).2) := rfl
      have ht : turn true (wordTrace w (n + 1 + 1)).2 = Direction.south := by
        rw [hdir2]; rfl
      have hpos : wordPos w (n + 1 + 1 + 1) = move (wordPos w (n + 1 + 1)) .south := by
        simp only [wordPos, hstep, hw, ht]
      have hlvl : lvl p q (wordPos w (n + 1 + 1 + 1)) =
          lvl p q (wordPos w (n + 1 + 1)) - q := by
        rw [hpos, lvl_move_south]
      have := hmin (n + 1 + 1 + 1)
      omega
  refine ⟨hw, ?_⟩
  have hstep : wordTrace w (n + 1 + 1 + 1) =
      (move (wordTrace w (n + 1 + 1)).1
          (turn (w (n + 1 + 1)) (wordTrace w (n + 1 + 1)).2),
        turn (w (n + 1 + 1)) (wordTrace w (n + 1 + 1)).2) := rfl
  rw [hstep, hw, hdir2, e2]
  rfl

theorem step4' {p q H : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (hqp : q < p) (hH1 : H < 2 * p) (hH2 : H < p + 2 * q)
    (hdir : (wordTrace w n).2 = .east)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ lvl p q (wordPos w n))
    (hmin : ∀ m, lvl p q (wordPos w n) - H ≤ lvl p q (wordPos w m)) :
    w (n + 3) = false ∧ wordTrace w (n + 4) = wordTrace w n := by
  obtain ⟨hw0, e1⟩ := step1' (p := p) (q := q) hq hdir hmax
  obtain ⟨hw1, e2⟩ := step2' (p := p) (q := q) hq hqp hdir hmax
  obtain ⟨hw2, e3⟩ := step3' (p := p) (q := q) (H := H) hq hqp hH2 hdir hmax hmin
  have hdir3 : (wordTrace w (n + 1 + 1 + 1)).2 = .north := by rw [e3]
  have hcoat3 : (wordTrace w (n + 1 + 1 + 1)).1 =
      move (move (move (wordTrace w n).1 .south) .west) .north := by rw [e3]
  have hpos3 : wordPos w (n + 1 + 1 + 1) =
      move (move (move (wordPos w n) .south) .west) .north := by
    simp only [wordPos, e3]
  have hL3 : lvl p q (wordPos w (n + 1 + 1 + 1)) = lvl p q (wordPos w n) - p := by
    rw [hpos3, lvl_move_north, lvl_move_west, lvl_move_south]
    omega
  have hw : w (n + 1 + 1 + 1) = false := by
    cases hw : w (n + 1 + 1 + 1)
    · rfl
    · exfalso
      have hstep : wordTrace w (n + 1 + 1 + 1 + 1) =
          (move (wordTrace w (n + 1 + 1 + 1)).1
              (turn (w (n + 1 + 1 + 1)) (wordTrace w (n + 1 + 1 + 1)).2),
            turn (w (n + 1 + 1 + 1)) (wordTrace w (n + 1 + 1 + 1)).2) := rfl
      have ht : turn true (wordTrace w (n + 1 + 1 + 1)).2 = Direction.west := by
        rw [hdir3]; rfl
      have hpos : wordPos w (n + 1 + 1 + 1 + 1) =
          move (wordPos w (n + 1 + 1 + 1)) .west := by
        simp only [wordPos, hstep, hw, ht]
      have hlvl : lvl p q (wordPos w (n + 1 + 1 + 1 + 1)) =
          lvl p q (wordPos w (n + 1 + 1 + 1)) - p := by
        rw [hpos, lvl_move_west]
      have := hmin (n + 1 + 1 + 1 + 1)
      omega
  refine ⟨hw, ?_⟩
  have hstep : wordTrace w (n + 1 + 1 + 1 + 1) =
      (move (wordTrace w (n + 1 + 1 + 1)).1
          (turn (w (n + 1 + 1 + 1)) (wordTrace w (n + 1 + 1 + 1)).2),
        turn (w (n + 1 + 1 + 1)) (wordTrace w (n + 1 + 1 + 1)).2) := rfl
  rw [hstep, hw, hdir3, hcoat3]
  apply Prod.ext
  · exact @Structural29.move_square _
  · rw [hdir]
    rfl

/-- A full run of `4`-step blocks returns the pose to the start. -/
theorem trace_block {p q H : Int} {w : Nat → Bool} {n0 : Nat}
    (hq : 0 < q) (hqp : q < p) (hH1 : H < 2 * p) (hH2 : H < p + 2 * q)
    (hdir : (wordTrace w n0).2 = .east)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ lvl p q (wordPos w n0))
    (hmin : ∀ m, lvl p q (wordPos w n0) - H ≤ lvl p q (wordPos w m)) :
    ∀ k, wordTrace w (n0 + 4 * k) = wordTrace w n0 := by
  intro k
  induction k with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
      have hlev : lvl p q (wordPos w (n0 + 4 * k)) = lvl p q (wordPos w n0) := by
        simp only [wordPos, ih]
      obtain ⟨-, he⟩ := step4' (n := n0 + 4 * k) hq hqp hH1 hH2 (by rw [ih]; exact hdir)
        (fun m => by rw [hlev]; exact hmax m) (fun m => by rw [hlev]; exact hmin m)
      rw [show n0 + 4 * (k + 1) = (n0 + 4 * k) + 4 by omega, he, ih]


/-! ## 4. The unit-square conclusion for a trajectory started at any index -/

theorem drift_mem_unit_square_shift {p q H : Int} {P n0 : Nat} {w : Nat → Bool}
    (hq : 0 < q) (hqp : q < p) (hH1 : H < 2 * p) (hH2 : H < p + 2 * q)
    (hdir : (wordTrace w n0).2 = .east)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ lvl p q (wordPos w n0))
    (hmin : ∀ m, lvl p q (wordPos w n0) - H ≤ lvl p q (wordPos w m)) :
    subPoint (wordPos w (n0 + P)) (wordPos w n0) = (0, 0) ∨
      subPoint (wordPos w (n0 + P)) (wordPos w n0) = (0, -1) ∨
      subPoint (wordPos w (n0 + P)) (wordPos w n0) = (-1, -1) ∨
      subPoint (wordPos w (n0 + P)) (wordPos w n0) = (-1, 0) := by
  obtain ⟨K, hPK⟩ : ∃ K, P = 4 * K + P % 4 := ⟨P / 4, by omega⟩
  have hr4 : P % 4 < 4 := Nat.mod_lt _ (by decide)
  have hb := trace_block (n0 := n0) hq hqp hH1 hH2 hdir hmax hmin K
  have hposK : wordPos w (n0 + 4 * K) = wordPos w n0 := congrArg Prod.fst hb
  have hdirK : (wordTrace w (n0 + 4 * K)).2 = .east := by rw [hb]; exact hdir
  have hmaxK : ∀ m, lvl p q (wordPos w m) ≤ lvl p q (wordPos w (n0 + 4 * K)) := by
    intro m; rw [hposK]; exact hmax m
  have hminK : ∀ m, lvl p q (wordPos w (n0 + 4 * K)) - H ≤ lvl p q (wordPos w m) := by
    intro m; rw [hposK]; exact hmin m
  have hcases : P % 4 = 0 ∨ P % 4 = 1 ∨ P % 4 = 2 ∨ P % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · left
    have hPn : n0 + P = n0 + 4 * K := by omega
    rw [hPn, hposK]
    apply Prod.ext <;> simp only [subPoint] <;> omega
  · right; left
    obtain ⟨-, e1⟩ := step1' (p := p) (q := q) hq hdirK hmaxK
    have hPn : n0 + P = n0 + 4 * K + 1 := by omega
    have hpos1 : wordPos w (n0 + 4 * K + 1) = move (wordPos w (n0 + 4 * K)) .south := by
      simp only [wordPos, e1]
    rw [hPn, hpos1, hposK]
    apply Prod.ext <;> simp only [subPoint, move] <;> omega
  · right; right; left
    obtain ⟨-, e2⟩ := step2' (p := p) (q := q) hq hqp hdirK hmaxK
    have hPn : n0 + P = n0 + 4 * K + 2 := by omega
    have hpos2 : wordPos w (n0 + 4 * K + 2) =
        move (move (wordPos w (n0 + 4 * K)) .south) .west := by
      simp only [wordPos, e2]
    rw [hPn, hpos2, hposK]
    apply Prod.ext <;> simp only [subPoint, move] <;> omega
  · right; right; right
    obtain ⟨-, e3⟩ := step3' (p := p) (q := q) (H := H) hq hqp hH2 hdirK hmaxK hminK
    have hPn : n0 + P = n0 + 4 * K + 3 := by omega
    have hpos3 : wordPos w (n0 + 4 * K + 3) =
        move (move (move (wordPos w (n0 + 4 * K)) .south) .west) .north := by
      simp only [wordPos, e3]
    rw [hPn, hpos3, hposK]
    apply Prod.ext <;> simp only [subPoint, move] <;> omega

/-! ## 5. Extreme levels of the period (argmax / argmin by a list fold) -/

theorem list_exists_max (l : List Nat) (f : Nat → Int) (hl : l ≠ []) :
    ∃ i, i ∈ l ∧ ∀ j, j ∈ l → f j ≤ f i := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
      rcases t with _ | ⟨b, t'⟩
      · exact ⟨a, by simp, by
          intro j hj
          rw [List.mem_singleton] at hj
          subst hj
          exact Int.le_refl _⟩
      · obtain ⟨i, hi, himax⟩ := ih (by simp)
        by_cases hle : f a ≤ f i
        · refine ⟨i, by simp [hi], ?_⟩
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact hle
          · exact himax j hj'
        · refine ⟨a, by simp, ?_⟩
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact Int.le_refl _
          · have h1 := himax j hj'
            omega

theorem exists_argmax_range (P : Nat) (hP : 0 < P) (f : Nat → Int) :
    ∃ i, i < P ∧ ∀ j, j < P → f j ≤ f i := by
  have hne : List.range P ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_range, List.length_nil] at hlen
    omega
  obtain ⟨i, hi, himax⟩ := list_exists_max (List.range P) f hne
  exact ⟨i, List.mem_range.mp hi, fun j hj => himax j (List.mem_range.mpr hj)⟩

/-! ## 6. Main Round 30 theorem: the `ConsistentWord` bridge is closed -/

/-- **Main theorem of Round 30.**
Let `0 < b < a`, let `w` be a `ConsistentWord` whose drift is the oblique vector
`v = (b, -a)` (so the level `lvl a b` is invariant along `v`), let `M` be the
maximum level of the period, and let `H` bound the depth below `M` of every
phase of the periodic extension.  Then `H` is at least the Round 29 unit-square
depth `min (2a) (a + 2b)`.

There is no `dir_0` case analysis: the `stableRank = 0` member of the maximum
class reads white, so (Section 2) it is forced to face east, and the
`Structural29` forcing then runs on the periodic extension from the *next*
period, where a predecessor exists. -/
theorem oblique_drift_level_gap {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (hba : b < a) (h : ConsistentWord P w)
    (hdrift : wordDrift P w = (b, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a b (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a b (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a b (wordPos (repeatWord P w) m)) :
    min (2 * a) (a + 2 * b) ≤ H := by
  have hP : 0 < P := lvl_consistentWord_pos h
  have hp : 0 < a := by omega
  have hdP : (wordTrace w P).2 = .north := h.1
  have hlvlv : lvl a b (b, -a) = 0 := by
    simp only [lvl]
    rw [Int.mul_neg, Int.mul_comm b a]
    omega
  have hlvlvw : lvl a b (wordDrift P w) = 0 := by rw [hdrift]; exact hlvlv
  have hv : (b, -a) ≠ (0, 0) := by
    intro hh
    have h1 : b = 0 := by simpa using congrArg Prod.fst hh
    omega
  obtain ⟨imax, himaxP, himaxL⟩ := hMex
  have hmemmax : imax ∈ Drift.classPhases (b, -a) P w (wordPos w imax) :=
    Drift.mem_classPhases.mpr ⟨himaxP, Drift.SameClass.refl _ _⟩
  have hnlen : Drift.classPhases (b, -a) P w (wordPos w imax) ≠ [] := by
    intro hnil
    rw [hnil] at hmemmax
    exact absurd hmemmax (by simp)
  have hlen : 0 < (Drift.classPhases (b, -a) P w (wordPos w imax)).length :=
    List.length_pos_iff.mpr hnlen
  obtain ⟨i0, hi0mem, hi0rank⟩ :=
    Drift.stableRank_surjective_on_class (r := 0) (c := wordPos w imax) hdrift hv hlen
  obtain ⟨hi0P, hi0c⟩ := Drift.mem_classPhases.mp hi0mem
  have hi0lvl : lvl a b (wordPos w i0) = M := by
    rw [lvl_sameClass hlvlv hi0c, himaxL]
  have hi0w : w i0 = false := by
    have hc := Drift.consistentWord_stableRank_color h hi0P
    rw [hi0rank] at hc
    simpa using hc
  have hperu : wordPos (repeatWord P w) (i0 + P) =
      addPoint (wordDrift P w) (wordPos (repeatWord P w) i0) :=
    congrArg Prod.fst (repeatWord_trace_period (P := P) (w := w) hdP i0)
  have hjpos : 0 < i0 + P := by omega
  have huj : repeatWord P w (i0 + P) = false := by
    show w ((i0 + P) % P) = false
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi0P]
    exact hi0w
  have hposu0 : wordPos (repeatWord P w) i0 = wordPos w i0 :=
    congrArg Prod.fst (repeatWord_trace w (by omega))
  have hlvluj : lvl a b (wordPos (repeatWord P w) (i0 + P)) = M := by
    rw [hperu, lvl_addPoint, hdrift, hlvlv, hposu0, hi0lvl]
    simp
  have hmaxu : ∀ m, lvl a b (wordPos (repeatWord P w) m) ≤ M := by
    intro m
    rw [lvl_repeatWord_mod (p := a) (q := b) hdP hlvlvw m]
    have hmP : m % P < P := Nat.mod_lt _ hP
    have hpos : wordPos (repeatWord P w) (m % P) = wordPos w (m % P) :=
      congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hmP))
    rw [hpos]
    exact hmaxP (m % P) hmP
  have hminu : ∀ m, lvl a b (wordPos (repeatWord P w) (i0 + P)) - H ≤
      lvl a b (wordPos (repeatWord P w) m) := by
    intro m
    rw [hlvluj]
    exact hH m
  have hdirus : (wordTrace (repeatWord P w) (i0 + P)).2 = .east :=
    dir_east_of_top_white hp hb hjpos huj hlvluj hmaxu
  have hcontra : ¬ (H < 2 * a ∧ H < a + 2 * b) := by
    rintro ⟨hH1, hH2⟩
    have hmaxu' : ∀ m, lvl a b (wordPos (repeatWord P w) m) ≤
        lvl a b (wordPos (repeatWord P w) (i0 + P)) := by
      intro m; rw [hlvluj]; exact hmaxu m
    have hunit := drift_mem_unit_square_shift (P := P) (n0 := i0 + P)
      (w := repeatWord P w) hb hba hH1 hH2 hdirus hmaxu' hminu
    have hperpos : wordPos (repeatWord P w) (i0 + P + P) =
        addPoint (wordDrift P w) (wordPos (repeatWord P w) (i0 + P)) :=
      congrArg Prod.fst (repeatWord_trace_period (P := P) (w := w) hdP (i0 + P))
    have hsub : subPoint (wordPos (repeatWord P w) (i0 + P + P))
        (wordPos (repeatWord P w) (i0 + P)) = (b, -a) := by
      rw [hperpos, hdrift]
      apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
    rw [hsub] at hunit
    rcases hunit with hh | hh | hh | hh
    · have hfst : b = 0 := by simpa using congrArg Prod.fst hh
      omega
    · have hfst : b = 0 := by simpa using congrArg Prod.fst hh
      omega
    · have hfst : b = -1 := by simpa using congrArg Prod.fst hh
      omega
    · have hfst : b = -1 := by simpa using congrArg Prod.fst hh
      omega
  omega

/-- **Self-contained form**: a `ConsistentWord` with oblique drift `(b, -a)`,
`0 < b < a`, has two phases of one period whose levels differ by at least
`min (2a) (a + 2b)`.  This is `P`-independent and does not mention any depth
parameter. -/
theorem oblique_drift_spread {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (hba : b < a) (h : ConsistentWord P w)
    (hdrift : wordDrift P w = (b, -a)) :
    ∃ i j : Nat, i < P ∧ j < P ∧
      min (2 * a) (a + 2 * b) ≤ lvl a b (wordPos w i) - lvl a b (wordPos w j) := by
  have hP : 0 < P := lvl_consistentWord_pos h
  have hdP : (wordTrace w P).2 = .north := h.1
  have hlvlv : lvl a b (b, -a) = 0 := by
    simp only [lvl]
    rw [Int.mul_neg, Int.mul_comm b a]
    omega
  have hlvlvw : lvl a b (wordDrift P w) = 0 := by rw [hdrift]; exact hlvlv
  obtain ⟨i, hiP, himax⟩ := exists_argmax_range P hP (fun k => lvl a b (wordPos w k))
  obtain ⟨j, hjP, hjmin⟩ := exists_argmax_range P hP (fun k => -lvl a b (wordPos w k))
  have hminP : ∀ k, k < P → lvl a b (wordPos w j) ≤ lvl a b (wordPos w k) := by
    intro k hk
    have h1 := hjmin k hk
    omega
  have hMex : ∃ m, m < P ∧ lvl a b (wordPos w m) = lvl a b (wordPos w i) :=
    ⟨i, hiP, rfl⟩
  have hmaxP : ∀ k, k < P → lvl a b (wordPos w k) ≤ lvl a b (wordPos w i) := himax
  have hH : ∀ m, lvl a b (wordPos w i) -
        (lvl a b (wordPos w i) - lvl a b (wordPos w j)) ≤
      lvl a b (wordPos (repeatWord P w) m) := by
    intro m
    rw [lvl_repeatWord_mod (p := a) (q := b) hdP hlvlvw m]
    have hmP : m % P < P := Nat.mod_lt _ hP
    have hpos : wordPos (repeatWord P w) (m % P) = wordPos w (m % P) :=
      congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hmP))
    rw [hpos]
    have h1 := hminP (m % P) hmP
    omega
  have hgap := oblique_drift_level_gap (a := a) (b := b) (P := P) (w := w)
    hb hba h hdrift hMex hmaxP hH
  exact ⟨i, j, hiP, hjP, hgap⟩

/-! ## 7. Explicit instances -/

/-- Instance `(3, -5)`: `a = 5`, `b = 3`, so `min (2a) (a + 2b) = min 10 11 = 10`. -/
theorem three_five_level_spread {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -5)) :
    ∃ i j : Nat, i < P ∧ j < P ∧
      10 ≤ lvl 5 3 (wordPos w i) - lvl 5 3 (wordPos w j) := by
  obtain ⟨i, j, hi, hj, hgap⟩ :=
    oblique_drift_spread (a := 5) (b := 3) (by decide) (by decide) (P := P) (w := w) h hdrift
  exact ⟨i, j, hi, hj, by omega⟩

/-- Instance `(1, -3)`: `a = 3`, `b = 1`, so `min (2a) (a + 2b) = min 6 5 = 5`. -/
theorem one_three_level_spread {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (1, -3)) :
    ∃ i j : Nat, i < P ∧ j < P ∧
      5 ≤ lvl 3 1 (wordPos w i) - lvl 3 1 (wordPos w j) := by
  obtain ⟨i, j, hi, hj, hgap⟩ :=
    oblique_drift_spread (a := 3) (b := 1) (by decide) (by decide) (P := P) (w := w) h hdrift
  exact ⟨i, j, hi, hj, by omega⟩

/-- Depth form of the `(3, -5)` instance: no `ConsistentWord` of drift `(3, -5)`
stays within level depth `9` of its maximum level.  This is the Round 29
`no_drift_three_five_of_depth_nine` **without** the "phase 0 faces east"
hypothesis. -/
theorem no_consistentWord_three_five_of_depth_nine {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -5))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 5 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 5 3 (wordPos w j) ≤ M)
    (hH : ∀ m, M - 9 ≤ lvl 5 3 (wordPos (repeatWord P w) m)) : False := by
  have hmain := oblique_drift_level_gap (a := 5) (b := 3) (by decide) (by decide)
    (P := P) (w := w) h hdrift hMex hmaxP hH
  omega

/-- Depth form of the `(1, -3)` instance (depth `4`). -/
theorem no_consistentWord_one_three_of_depth_four {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (1, -3))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 3 1 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 3 1 (wordPos w j) ≤ M)
    (hH : ∀ m, M - 4 ≤ lvl 3 1 (wordPos (repeatWord P w) m)) : False := by
  have hmain := oblique_drift_level_gap (a := 3) (b := 1) (by decide) (by decide)
    (P := P) (w := w) h hdrift hMex hmaxP hH
  omega

end Structural30
end LangtonsAnt
