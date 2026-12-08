/-
Structural29.lean -- Round 29 pure-kernel results for research track D.

RECONSTRUCTION NOTE.  At the start of Round 29 the whole working directory
`G:/TEMP/persist-d-20261123/` (and hence `Structural28.lean`, `BandDebt.lean`,
`ClassMaxLift.lean`, `olean22c .. olean28`) was empty.  Everything below is
written against the *repository* modules only (`import DriftRank`, which
re-exports `ConsistentWord`, `Drift.SameClass`, `Drift.lift`, `Drift.stableTime`,
`Drift.stableRank`, `priorPhases`, `mem_priorPhases_iff_stableTime`,
`Drift.stableRank_succ_iff`, ...).  Where a Round 28 theorem is re-proved here,
its docstring says so; nothing is quoted from a lost `.olean`.

Contents
  Section 1  the level function `lvl p q (x,y) = p*x + q*y` and its step
             arithmetic, plus `move_square` (the unit square closes).
  Section 2  the exact lex bridge (Round 28 `stableTime_lt_iff_lift`, re-proved).
  Section 3  NEW: consecutive same-lift members of one class are rank
             successors (`stableRank_succ_of_same_lift`) and therefore have
             opposite colours (`color_ne_of_same_lift`, `same_cell_color_ne`).
  Section 4  NEW, the main Round 29 theorem: the unit-square forcing theorem.
             With `0 < q < p` and level depth `H < min (2p) (p + 2q)`, a
             trajectory whose phase 0 is at the top level and faces east is
             forced through `S, W, N, E` with all reads white, so its drift is
             one of `(0,0), (0,-1), (-1,-1), (-1,0)`.  Corollary: for the drift
             `(3,-5)` (`p = 5`, `q = 3`) no trajectory at all of depth `<= 9`
             has that drift.  This is `P`-independent and purely geometric: no
             colour rule and no `ConsistentWord` hypothesis is used.
-/

import DriftRank

namespace LangtonsAnt
namespace Structural29

/-! ## 1. The level function -/

/-- Level of a point with respect to the weights `p` (east) and `q` (north). -/
def lvl (p q : Int) (x : Point) : Int := p * x.1 + q * x.2

theorem lvl_apply (p q : Int) (x : Point) : lvl p q x = p * x.1 + q * x.2 := rfl

theorem lvl_move_north (p q : Int) (x : Point) : lvl p q (move x .north) = lvl p q x + q := by
  simp only [lvl, move, Int.mul_add, Int.mul_one]
  omega

theorem lvl_move_east (p q : Int) (x : Point) : lvl p q (move x .east) = lvl p q x + p := by
  simp only [lvl, move, Int.mul_add, Int.mul_one]
  omega

theorem lvl_move_south (p q : Int) (x : Point) : lvl p q (move x .south) = lvl p q x - q := by
  simp only [lvl, move, Int.mul_sub, Int.mul_one]
  omega

theorem lvl_move_west (p q : Int) (x : Point) : lvl p q (move x .west) = lvl p q x - p := by
  simp only [lvl, move, Int.mul_sub, Int.mul_one]
  omega

/-- The unit square closes: `S`, `W`, `N`, then `E` returns to `z`.  The last
direction is written as `turn false .north` (which is `E`) because that is the
shape produced by the forcing lemma. -/
theorem move_square (z : Point) :
    move (move (move (move z .south) .west) .north) (turn false .north) = z := by
  have ht : turn false .north = Direction.east := rfl
  rw [ht]
  apply Prod.ext
  · simp only [move]
    omega
  · simp only [move]
    omega

/-! ## 2. The exact lex bridge -/

/-- Pure integer core of the lex bridge. -/
theorem int_lex_core {P : Int} (hP : 0 < P) {i j : Nat} {Li Lj : Int}
    (hiP : (i : Int) < P) (hjP : (j : Int) < P) :
    (i : Int) - P * Li < (j : Int) - P * Lj ↔ Lj < Li ∨ (Li = Lj ∧ i < j) := by
  have hi0 : (0 : Int) ≤ (i : Int) := by omega
  have hj0 : (0 : Int) ≤ (j : Int) := by omega
  have up : Li < Lj → P * Li + P ≤ P * Lj := by
    intro h
    have h1 : Li + 1 ≤ Lj := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ P)
    simp only [Int.mul_add, Int.mul_one] at h2
    omega
  have down : Lj < Li → P * Lj + P ≤ P * Li := by
    intro h
    have h1 : Lj + 1 ≤ Li := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ P)
    simp only [Int.mul_add, Int.mul_one] at h2
    omega
  constructor
  · intro h
    by_cases hlt : Li < Lj
    · have hup : P * Li + P ≤ P * Lj := up hlt
      omega
    · by_cases hgt : Lj < Li
      · exact Or.inl hgt
      · have he : Li = Lj := by omega
        rw [he] at h
        exact Or.inr ⟨he, by omega⟩
  · rintro (h | ⟨he, hij⟩)
    · have hdown : P * Lj + P ≤ P * Li := down h
      omega
    · subst he
      omega

/-- `Drift.stableTime` order is the lexicographic order
`(Drift.lift descending, time ascending)`.  Re-proof of the Round 28 theorem
`stableTime_lt_iff_lift`; both directions are proved and no hypothesis on the
drift or on `w` is used. -/
theorem stableTime_lt_iff_lift {v : Point} {P i j : Nat} {w : Nat → Bool}
    (hP : 0 < P) (hi : i < P) (hj : j < P) :
    Drift.stableTime v P w i < Drift.stableTime v P w j ↔
      Drift.lift v (wordPos w j) < Drift.lift v (wordPos w i) ∨
        (Drift.lift v (wordPos w i) = Drift.lift v (wordPos w j) ∧ i < j) := by
  have hPi : (0 : Int) < (P : Int) := by omega
  have hiP : (i : Int) < (P : Int) := by omega
  have hjP : (j : Int) < (P : Int) := by omega
  show (i : Int) - (P : Int) * Drift.lift v (wordPos w i) <
      (j : Int) - (P : Int) * Drift.lift v (wordPos w j) ↔ _
  exact int_lex_core (P := (P : Int)) hPi hiP hjP

/-! ## 3. Consecutive same-lift visits of one class -/

/-- If `i < j` lie in one class with the same lift and no phase strictly between
them lies in that class at that lift, then `j` is the rank successor of `i`. -/
theorem stableRank_succ_of_same_lift {v : Point} {P i j : Nat} {w : Nat → Bool}
    (hd : wordDrift P w = v) (hv : v ≠ (0, 0)) (hP : 0 < P)
    (hi : i < P) (hj : j < P) (hij : i < j)
    (hc : Drift.SameClass v (wordPos w i) (wordPos w j))
    (hl : Drift.lift v (wordPos w i) = Drift.lift v (wordPos w j))
    (hgap : ∀ k, i < k → k < j →
      ¬ (Drift.SameClass v (wordPos w k) (wordPos w i) ∧
          Drift.lift v (wordPos w k) = Drift.lift v (wordPos w i))) :
    Drift.stableRank P w j = Drift.stableRank P w i + 1 := by
  have hstij : Drift.stableTime v P w i < Drift.stableTime v P w j :=
    (stableTime_lt_iff_lift (v := v) (w := w) hP hi hj).mpr (Or.inr ⟨hl, hij⟩)
  refine (Drift.stableRank_succ_iff hd hv hi hj hc).mpr ⟨hstij, ?_⟩
  rintro ⟨k, hk, hkc, hik, hkj⟩
  have hki := (stableTime_lt_iff_lift (v := v) (w := w) hP hi hk).mp hik
  have hkj' := (stableTime_lt_iff_lift (v := v) (w := w) hP hk hj).mp hkj
  rcases hki with h | ⟨he, hiklt⟩
  · rcases hkj' with h' | ⟨he', _⟩ <;> omega
  · rcases hkj' with h' | ⟨he', hlt⟩
    · omega
    · exact hgap k hiklt hlt ⟨hkc, he.symm⟩

/-- Parity fact used for the colour computation. -/
theorem decide_mod_two_succ_ne (n : Nat) :
    decide (n % 2 = 1) ≠ decide ((n + 1) % 2 = 1) := by
  by_cases h : n % 2 = 1
  · have h2 : (n + 1) % 2 ≠ 1 := by omega
    simp [h, h2]
  · have h2 : (n + 1) % 2 = 1 := by omega
    simp [h, h2]

/-- Two phases of one class at the same lift that are *consecutive* reads have
opposite colours.  This is the correct replacement for the Round 28 conjecture
28.C1 in the regime where a class is revisited (see the Round 29 log, 29.2). -/
theorem color_ne_of_same_lift {v : Point} {P i j : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = v) (hv : v ≠ (0, 0))
    (hi : i < P) (hj : j < P) (hij : i < j)
    (hc : Drift.SameClass v (wordPos w i) (wordPos w j))
    (hl : Drift.lift v (wordPos w i) = Drift.lift v (wordPos w j))
    (hgap : ∀ k, i < k → k < j →
      ¬ (Drift.SameClass v (wordPos w k) (wordPos w i) ∧
          Drift.lift v (wordPos w k) = Drift.lift v (wordPos w i))) :
    w i ≠ w j := by
  have hP : 0 < P := by omega
  have hs : Drift.stableRank P w j = Drift.stableRank P w i + 1 :=
    stableRank_succ_of_same_lift hd hv hP hi hj hij hc hl hgap
  have hs' : (priorPhases P w j).length = (priorPhases P w i).length + 1 := hs
  have hci : w i = decide ((priorPhases P w i).length % 2 = 1) := by
    simpa only [Drift.stableRank] using h.2.2 i hi
  have hcj : w j = decide ((priorPhases P w j).length % 2 = 1) := by
    simpa only [Drift.stableRank] using h.2.2 j hj
  rw [hci, hcj, hs']
  exact decide_mod_two_succ_ne _

/-- Two visits of the *same* cell that are consecutive reads alternate in colour. -/
theorem same_cell_color_ne {v : Point} {P i j : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = v) (hv : v ≠ (0, 0))
    (hi : i < P) (hj : j < P) (hij : i < j)
    (hpos : wordPos w j = wordPos w i)
    (hgap : ∀ k, i < k → k < j →
      ¬ (Drift.SameClass v (wordPos w k) (wordPos w i) ∧
          Drift.lift v (wordPos w k) = Drift.lift v (wordPos w i))) :
    w i ≠ w j := by
  refine color_ne_of_same_lift h hd hv hi hj hij ?_ ?_ hgap
  · refine ⟨0, ?_⟩
    rw [hpos]
    simp [addPoint, scalePoint]
  · rw [hpos]

/-! ## 4. The unit-square forcing theorem -/

/-- First forced step: at the top level, facing east, the read is white and the
ant steps south. -/
theorem step1 {p q : Int} {P n : Nat} {w : Nat → Bool}
    (hq : 0 < q) (hdir : (wordTrace w n).2 = .east)
    (hn : n + 1 ≤ P)
    (hmax : ∀ m, m ≤ P → lvl p q (wordPos w m) ≤ lvl p q (wordPos w n)) :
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
      have := hmax (n + 1) (by omega)
      omega
  refine ⟨hw, ?_⟩
  have hstep : wordTrace w (n + 1) =
      (move (wordTrace w n).1 (turn (w n) (wordTrace w n).2),
        turn (w n) (wordTrace w n).2) := rfl
  rw [hstep, hw, hdir]
  rfl

/-- Second forced step. -/
theorem step2 {p q : Int} {P n : Nat} {w : Nat → Bool}
    (hq : 0 < q) (hqp : q < p) (hdir : (wordTrace w n).2 = .east)
    (hn : n + 2 ≤ P)
    (hmax : ∀ m, m ≤ P → lvl p q (wordPos w m) ≤ lvl p q (wordPos w n)) :
    w (n + 1) = false ∧
      wordTrace w (n + 2) =
        (move (move (wordTrace w n).1 .south) .west, .west) := by
  obtain ⟨hw0, e1⟩ := step1 (p := p) (q := q) hq hdir (by omega) hmax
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
      have := hmax (n + 1 + 1) (by omega)
      omega
  refine ⟨hw, ?_⟩
  have hstep : wordTrace w (n + 1 + 1) =
      (move (wordTrace w (n + 1)).1 (turn (w (n + 1)) (wordTrace w (n + 1)).2),
        turn (w (n + 1)) (wordTrace w (n + 1)).2) := rfl
  rw [hstep, hw, hdir1, e1]
  rfl

/-- Third forced step. -/
theorem step3 {p q H : Int} {P n : Nat} {w : Nat → Bool}
    (hq : 0 < q) (hqp : q < p) (hH2 : H < p + 2 * q)
    (hdir : (wordTrace w n).2 = .east)
    (hn : n + 3 ≤ P)
    (hmax : ∀ m, m ≤ P → lvl p q (wordPos w m) ≤ lvl p q (wordPos w n))
    (hmin : ∀ m, m ≤ P → lvl p q (wordPos w n) - H ≤ lvl p q (wordPos w m)) :
    w (n + 2) = false ∧
      wordTrace w (n + 3) =
        (move (move (move (wordTrace w n).1 .south) .west) .north, .north) := by
  obtain ⟨hw0, e1⟩ := step1 (p := p) (q := q) hq hdir (by omega) hmax
  obtain ⟨hw1, e2⟩ := step2 (p := p) (q := q) hq hqp hdir (by omega) hmax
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
      have := hmin (n + 1 + 1 + 1) (by omega)
      omega
  refine ⟨hw, ?_⟩
  have hstep : wordTrace w (n + 1 + 1 + 1) =
      (move (wordTrace w (n + 1 + 1)).1
          (turn (w (n + 1 + 1)) (wordTrace w (n + 1 + 1)).2),
        turn (w (n + 1 + 1)) (wordTrace w (n + 1 + 1)).2) := rfl
  rw [hstep, hw, hdir2, e2]
  rfl

/-- Fourth forced step: the block closes with the pose it started from. -/
theorem step4 {p q H : Int} {P n : Nat} {w : Nat → Bool}
    (hq : 0 < q) (hqp : q < p) (hH1 : H < 2 * p) (hH2 : H < p + 2 * q)
    (hdir : (wordTrace w n).2 = .east)
    (hn : n + 4 ≤ P)
    (hmax : ∀ m, m ≤ P → lvl p q (wordPos w m) ≤ lvl p q (wordPos w n))
    (hmin : ∀ m, m ≤ P → lvl p q (wordPos w n) - H ≤ lvl p q (wordPos w m)) :
    w (n + 3) = false ∧ wordTrace w (n + 4) = wordTrace w n := by
  obtain ⟨hw0, e1⟩ := step1 (p := p) (q := q) hq hdir (by omega) hmax
  obtain ⟨hw1, e2⟩ := step2 (p := p) (q := q) hq hqp hdir (by omega) hmax
  obtain ⟨hw2, e3⟩ := step3 (p := p) (q := q) (H := H) hq hqp hH2 hdir (by omega) hmax hmin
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
      have := hmin (n + 1 + 1 + 1 + 1) (by omega)
      omega
  refine ⟨hw, ?_⟩
  have hstep : wordTrace w (n + 1 + 1 + 1 + 1) =
      (move (wordTrace w (n + 1 + 1 + 1)).1
          (turn (w (n + 1 + 1 + 1)) (wordTrace w (n + 1 + 1 + 1)).2),
        turn (w (n + 1 + 1 + 1)) (wordTrace w (n + 1 + 1 + 1)).2) := rfl
  rw [hstep, hw, hdir3, hcoat3]
  apply Prod.ext
  · exact move_square _
  · rw [hdir]
    rfl

/-- **Main theorem of Round 29 (unit-square forcing).**
Let `0 < q < p`, let the level window have depth `H < min (2p) (p + 2q)`, and let
phase 0 of a trajectory sit at the top level (all levels `<= lvl (pos 0)`) and
face east.  Then the trajectory is the unit square traversed `S, W, N, E` with
every read white, every phase `4k <= P` has the pose of phase 0, and the drift is
one of the four unit-square vertices. -/
theorem drift_mem_unit_square {p q H : Int} {P : Nat} {w : Nat → Bool}
    (hq : 0 < q) (hqp : q < p) (hH1 : H < 2 * p) (hH2 : H < p + 2 * q)
    (hdir : (wordTrace w 0).2 = .east)
    (hmax : ∀ m, m ≤ P → lvl p q (wordPos w m) ≤ lvl p q (wordPos w 0))
    (hmin : ∀ m, m ≤ P → lvl p q (wordPos w 0) - H ≤ lvl p q (wordPos w m)) :
    wordDrift P w = (0, 0) ∨ wordDrift P w = (0, -1) ∨
      wordDrift P w = (-1, -1) ∨ wordDrift P w = (-1, 0) := by
  have hblocks : ∀ k, 4 * k ≤ P → wordTrace w (4 * k) = wordTrace w 0 := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.mul_zero]
    | succ k ih =>
      intro hk
      have hprev : wordTrace w (4 * k) = wordTrace w 0 := ih (by omega)
      have hlev : lvl p q (wordPos w (4 * k)) = lvl p q (wordPos w 0) := by
        simp only [wordPos, hprev]
      have hdir' : (wordTrace w (4 * k)).2 = .east := by rw [hprev]; exact hdir
      have hmax' : ∀ m, m ≤ P → lvl p q (wordPos w m) ≤ lvl p q (wordPos w (4 * k)) := by
        intro m hm
        rw [hlev]
        exact hmax m hm
      have hmin' : ∀ m, m ≤ P → lvl p q (wordPos w (4 * k)) - H ≤ lvl p q (wordPos w m) := by
        intro m hm
        rw [hlev]
        exact hmin m hm
      have h4 := step4 (n := 4 * k) hq hqp hH1 hH2 hdir' (by omega) hmax' hmin'
      have heq : 4 * (k + 1) = 4 * k + 4 := by omega
      rw [heq, h4.2, hprev]
  have hk : ∃ k, P = 4 * k + P % 4 := ⟨P / 4, by omega⟩
  obtain ⟨k, hPk⟩ := hk
  have hr4 : P % 4 < 4 := Nat.mod_lt _ (by decide)
  have hb := hblocks k (by omega)
  have hlev4 : lvl p q (wordPos w (4 * k)) = lvl p q (wordPos w 0) := by
    simp only [wordPos, hb]
  have hdir4 : (wordTrace w (4 * k)).2 = .east := by rw [hb]; exact hdir
  have hmax4 : ∀ m, m ≤ P → lvl p q (wordPos w m) ≤ lvl p q (wordPos w (4 * k)) := by
    intro m hm; rw [hlev4]; exact hmax m hm
  have hmin4 : ∀ m, m ≤ P → lvl p q (wordPos w (4 * k)) - H ≤ lvl p q (wordPos w m) := by
    intro m hm; rw [hlev4]; exact hmin m hm
  have hpos0 : wordPos w (4 * k) = (0, 0) := by
    simp only [wordPos, hb, wordPos]
    rfl
  have hcases : P % 4 = 0 ∨ P % 4 = 1 ∨ P % 4 = 2 ∨ P % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · left
    unfold wordDrift
    rw [hPk, h0, Nat.add_zero, hpos0]
  · right; left
    obtain ⟨-, e1⟩ := step1 (p := p) (q := q) hq hdir4 (by omega) hmax4
    unfold wordDrift
    rw [hPk, h1]
    have hpos1 : wordPos w (4 * k + 1) = move (wordPos w (4 * k)) .south := by
      simp only [wordPos, e1]
    rw [hpos1, hpos0]
    rfl
  · right; right; left
    obtain ⟨-, e2⟩ := step2 (p := p) (q := q) hq hqp hdir4 (by omega) hmax4
    unfold wordDrift
    rw [hPk, h2]
    have hpos2 : wordPos w (4 * k + 1 + 1) =
        move (move (wordPos w (4 * k)) .south) .west := by
      simp only [wordPos, e2]
    have harith : 4 * k + 2 = 4 * k + 1 + 1 := by omega
    rw [harith, hpos2, hpos0]
    rfl
  · right; right; right
    obtain ⟨-, e3⟩ := step3 (p := p) (q := q) (H := H) hq hqp hH2 hdir4 (by omega) hmax4 hmin4
    unfold wordDrift
    rw [hPk, h3]
    have hpos3 : wordPos w (4 * k + 1 + 1 + 1) =
        move (move (move (wordPos w (4 * k)) .south) .west) .north := by
      simp only [wordPos, e3]
    have harith : 4 * k + 3 = 4 * k + 1 + 1 + 1 := by omega
    rw [harith, hpos3, hpos0]
    rfl

/-- **Corollary (instance `(3,-5)`).**  With weights `p = 5`, `q = 3` (drift
`(3,-5)`: east `+5`, north `+3`) no trajectory whatsoever whose phase 0 is at
the top level, faces east, and whose levels stay within depth 9 below it can have
drift `(3,-5)`.  Note `9 = 2 * 5 - 1 = min (2p) (p + 2q) - 1`; the statement is
`P`-independent. -/
theorem no_drift_three_five_of_depth_nine {P : Nat} {w : Nat → Bool}
    (hdir : (wordTrace w 0).2 = .east)
    (hmax : ∀ m, m ≤ P → lvl 5 3 (wordPos w m) ≤ lvl 5 3 (wordPos w 0))
    (hmin : ∀ m, m ≤ P → lvl 5 3 (wordPos w 0) - 9 ≤ lvl 5 3 (wordPos w m)) :
    wordDrift P w ≠ (3, -5) := by
  have h := drift_mem_unit_square (p := 5) (q := 3) (H := 9) (P := P) (w := w)
    (by decide) (by decide) (by decide) (by decide) hdir hmax hmin
  rintro heq
  rcases h with h | h | h | h <;> rw [heq] at h <;> exact absurd h (by decide)

end Structural29
end LangtonsAnt
