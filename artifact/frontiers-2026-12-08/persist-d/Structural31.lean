/-
Structural31.lean -- Round 31 pure-kernel results for research track D.

Mission (Round 30 handoff, action 1): formalise the `step3b` / `step4b` floor-corridor
escape exclusion, i.e. exclude the *boundary* depth `H = min (2a) (a + 2b)` itself.

For the oblique drift family `v = (b, -a)` with `0 < b < a` (family `(i_3)`), the
Round 30 theorem gives `H >= min (2a) (a + 2b)`.  This file proves that the *equality*
case is impossible for `a < 2b`, hence `H >= 2a + 1`, purely inside the Lean kernel.

The mechanism.  Put `p = a`, `q = b`, `M` = top level, window `[M - H, M]`.

* `step1'`, `step2'` (Round 30) are always forced (`H < 2p` is not used).
* `step3'` needs `H < p + 2q`.  At `H = 2p` with `p < 2q` this still holds, so the
  third read is forced white.
* `step4'` needs `H < 2p`; at `H = 2p` it fails.  The fourth read is therefore *free*:
  white closes the unit square (displacement `0`), black steps west onto the exact
  window floor `M - 2p` (displacement `(-2,0)`).
* On the floor `M - 2p` facing west, every "downward" move is killed by `hmin`, so
  the next three reads are forced white (`N, E, S`) and the fourth is free again:
  white stays on the floor (displacement `0`), black climbs back to the top facing
  east (displacement `(2,0)`).

Hence the reachable `(level, direction)` state graph is the union of two unit squares
glued by two cross edges, every closed walk in it has point displacement `0`, and the
period's drift `(b,-a)` (a closed walk!) would have to vanish -- contradiction.

Contents
  Section 1  generic forced-read helpers.
  Section 2  the two Case I corridors and the chain lemma.
  Section 3  the Case I depth bound `2a + 1 <= H`.
  Section 4  the Round 30 top-phase construction, factored out for reuse.
  Section 5  instances.
-/

import Structural30

set_option linter.unusedVariables false

namespace LangtonsAnt
namespace Structural31

open Structural29 Structural30

/-! ## 1. Generic forced-read helpers -/

/-- Reading *black* turns left.  If that move would leave the level window, the read
must be white. -/
theorem white_of_black_out {p q M H : Int} {w : Nat → Bool} {n : Nat} {d' : Direction}
    (hdir : turn true (wordTrace w n).2 = d')
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - H ≤ lvl p q (wordPos w m))
    (hbad : lvl p q (move (wordPos w n) d') > M ∨
      lvl p q (move (wordPos w n) d') < M - H) :
    w n = false := by
  cases hw : w n
  · rfl
  · exfalso
    have hstep : wordTrace w (n + 1) =
        (move (wordTrace w n).1 (turn (w n) (wordTrace w n).2),
          turn (w n) (wordTrace w n).2) := rfl
    have hpos : wordPos w (n + 1) = move (wordPos w n) d' := by
      simp only [wordPos, hstep, hw, hdir]
    have h1 := hmax (n + 1)
    have h2 := hmin (n + 1)
    rw [hpos] at h1 h2
    omega

/-- Reading *white* turns right.  If that move would leave the level window, the read
must be black. -/
theorem black_of_white_out {p q M H : Int} {w : Nat → Bool} {n : Nat} {d' : Direction}
    (hdir : turn false (wordTrace w n).2 = d')
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - H ≤ lvl p q (wordPos w m))
    (hbad : lvl p q (move (wordPos w n) d') > M ∨
      lvl p q (move (wordPos w n) d') < M - H) :
    w n = true := by
  cases hw : w n
  · exfalso
    have hstep : wordTrace w (n + 1) =
        (move (wordTrace w n).1 (turn (w n) (wordTrace w n).2),
          turn (w n) (wordTrace w n).2) := rfl
    have hpos : wordPos w (n + 1) = move (wordPos w n) d' := by
      simp only [wordPos, hstep, hw, hdir]
    have h1 := hmax (n + 1)
    have h2 := hmin (n + 1)
    rw [hpos] at h1 h2
    omega
  · rfl

/-- One step with a known read and a known resulting heading. -/
theorem step_pose {w : Nat → Bool} {n : Nat} {c : Bool} {d' : Direction}
    (hw : w n = c) (ht : turn c (wordTrace w n).2 = d') :
    wordPos w (n + 1) = move (wordPos w n) d' ∧ (wordTrace w (n + 1)).2 = d' := by
  constructor
  · simp only [wordPos, wordTrace, hw, ht]
  · simp only [wordTrace, hw, ht]

/-- `addPoint` bookkeeping for the corridor displacements. -/
theorem addPoint_neg2_pos2 (z : Point) :
    addPoint (addPoint z (-2, 0)) (2, 0) = z := by
  apply Prod.ext <;> simp only [addPoint] <;> omega

/-! ## 2. Case I (`a < 2b`): the two corridors at depth `2p` -/

/-- **Top corridor, Case I.**  At the top level `M`, heading east, window depth `2p`,
`p < 2q`: the first three reads are forced white (`S, W, N`); the fourth is free.
White closes the unit square (pose restored); black steps onto the exact window floor
`M - 2p` facing west, two cells to the west. -/
theorem case1_top_block {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (hqp : q < p) (hp2q : p < 2 * q)
    (hdir : (wordTrace w n).2 = .east)
    (hlev : lvl p q (wordPos w n) = M)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - 2 * p ≤ lvl p q (wordPos w m)) :
    (lvl p q (wordPos w (n + 1)) = M - q ∧ (wordTrace w (n + 1)).2 = .south) ∧
    (lvl p q (wordPos w (n + 2)) = M - p - q ∧ (wordTrace w (n + 2)).2 = .west) ∧
    (lvl p q (wordPos w (n + 3)) = M - p ∧ (wordTrace w (n + 3)).2 = .north) ∧
    ((lvl p q (wordPos w (n + 4)) = M ∧ (wordTrace w (n + 4)).2 = .east ∧
        wordPos w (n + 4) = wordPos w n) ∨
      (lvl p q (wordPos w (n + 4)) = M - 2 * p ∧ (wordTrace w (n + 4)).2 = .west ∧
        wordPos w (n + 4) = addPoint (wordPos w n) (-2, 0))) := by
  -- step 1: black would go north, level M + q
  have hw0 : w n = false :=
    white_of_black_out (p := p) (q := q) (d' := .north) (by rw [hdir]; rfl) hmax hmin
      (by rw [lvl_move_north, hlev]; left; omega)
  obtain ⟨hp1, hd1⟩ := step_pose (d' := .south) hw0 (by rw [hdir]; rfl)
  have hl1 : lvl p q (wordPos w (n + 1)) = M - q := by
    rw [hp1, lvl_move_south, hlev]
  -- step 2: black would go east, level M - q + p > M
  have hw1 : w (n + 1) = false :=
    white_of_black_out (p := p) (q := q) (d' := .east) (by rw [hd1]; rfl) hmax hmin
      (by rw [lvl_move_east, hl1]; left; omega)
  obtain ⟨hp2, hd2⟩ := step_pose (d' := .west) hw1 (by rw [hd1]; rfl)
  have hl2 : lvl p q (wordPos w (n + 2)) = M - p - q := by
    rw [hp2, lvl_move_west, hl1]; omega
  -- step 3: black would go south, level M - p - 2q < M - 2p
  have hw2 : w (n + 2) = false :=
    white_of_black_out (p := p) (q := q) (d' := .south) (by rw [hd2]; rfl) hmax hmin
      (by rw [lvl_move_south, hl2]; right; omega)
  obtain ⟨hp3, hd3⟩ := step_pose (d' := .north) hw2 (by rw [hd2]; rfl)
  have hl3 : lvl p q (wordPos w (n + 3)) = M - p := by
    rw [hp3, lvl_move_north, hl2]; omega
  have hpos3 : wordPos w (n + 3) = addPoint (wordPos w n) (-1, 0) := by
    rw [hp3, hp2, hp1]
    apply Prod.ext <;> simp only [move, addPoint] <;> omega
  refine ⟨⟨hl1, hd1⟩, ⟨hl2, hd2⟩, ⟨hl3, hd3⟩, ?_⟩
  by_cases hc : w (n + 3) = true
  · -- black: north -> west, level M - 2p (the exact window floor)
    have hw3 : w (n + 3) = true := hc
    obtain ⟨hp4, hd4⟩ := step_pose (d' := .west) hw3 (by rw [hd3]; rfl)
    have hl4 : lvl p q (wordPos w (n + 4)) = M - 2 * p := by
      rw [hp4, lvl_move_west, hl3]; omega
    have hpos4 : wordPos w (n + 4) = addPoint (wordPos w n) (-2, 0) := by
      rw [hp4, hpos3]
      apply Prod.ext <;> simp only [move, addPoint] <;> omega
    exact Or.inr ⟨hl4, hd4, hpos4⟩
  · -- white: north -> east, level back to M, pose restored
    have hw3 : w (n + 3) = false := by
      cases h : w (n + 3)
      · rfl
      · exact absurd h hc
    obtain ⟨hp4, hd4⟩ := step_pose (d' := .east) hw3 (by rw [hd3]; rfl)
    have hl4 : lvl p q (wordPos w (n + 4)) = M := by
      rw [hp4, lvl_move_east, hl3]; omega
    have hpos4 : wordPos w (n + 4) = wordPos w n := by
      rw [hp4, hpos3]
      apply Prod.ext <;> simp only [move, addPoint] <;> omega
    exact Or.inl ⟨hl4, hd4, hpos4⟩

/-- **Floor corridor, Case I.**  On the window floor `M - 2p`, heading west, with
`p < 2q`: the next three reads are forced white (`N, E, S`) and the fourth is free.
White keeps the ant on the floor (pose restored); black climbs back to the top level
`M` facing east, two cells to the east. -/
theorem case1_floor_block {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (hqp : q < p) (hp2q : p < 2 * q)
    (hdir : (wordTrace w n).2 = .west)
    (hlev : lvl p q (wordPos w n) = M - 2 * p)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - 2 * p ≤ lvl p q (wordPos w m)) :
    (lvl p q (wordPos w (n + 1)) = M - 2 * p + q ∧ (wordTrace w (n + 1)).2 = .north) ∧
    (lvl p q (wordPos w (n + 2)) = M - p + q ∧ (wordTrace w (n + 2)).2 = .east) ∧
    (lvl p q (wordPos w (n + 3)) = M - p ∧ (wordTrace w (n + 3)).2 = .south) ∧
    ((lvl p q (wordPos w (n + 4)) = M - 2 * p ∧ (wordTrace w (n + 4)).2 = .west ∧
        wordPos w (n + 4) = wordPos w n) ∨
      (lvl p q (wordPos w (n + 4)) = M ∧ (wordTrace w (n + 4)).2 = .east ∧
        wordPos w (n + 4) = addPoint (wordPos w n) (2, 0))) := by
  -- step 1: black would go south, below the floor
  have hw0 : w n = false :=
    white_of_black_out (p := p) (q := q) (d' := .south) (by rw [hdir]; rfl) hmax hmin
      (by rw [lvl_move_south, hlev]; right; omega)
  obtain ⟨hp1, hd1⟩ := step_pose (d' := .north) hw0 (by rw [hdir]; rfl)
  have hl1 : lvl p q (wordPos w (n + 1)) = M - 2 * p + q := by
    rw [hp1, lvl_move_north, hlev]
  -- step 2: black would go west, below the floor (q < p)
  have hw1 : w (n + 1) = false :=
    white_of_black_out (p := p) (q := q) (d' := .west) (by rw [hd1]; rfl) hmax hmin
      (by rw [lvl_move_west, hl1]; right; omega)
  obtain ⟨hp2, hd2⟩ := step_pose (d' := .east) hw1 (by rw [hd1]; rfl)
  have hl2 : lvl p q (wordPos w (n + 2)) = M - p + q := by
    rw [hp2, lvl_move_east, hl1]; omega
  -- step 3: black would go north, above the top level (p < 2q)
  have hw2 : w (n + 2) = false :=
    white_of_black_out (p := p) (q := q) (d' := .north) (by rw [hd2]; rfl) hmax hmin
      (by rw [lvl_move_north, hl2]; left; omega)
  obtain ⟨hp3, hd3⟩ := step_pose (d' := .south) hw2 (by rw [hd2]; rfl)
  have hl3 : lvl p q (wordPos w (n + 3)) = M - p := by
    rw [hp3, lvl_move_south, hl2]; omega
  have hpos3 : wordPos w (n + 3) = addPoint (wordPos w n) (1, 0) := by
    rw [hp3, hp2, hp1]
    apply Prod.ext <;> simp only [move, addPoint] <;> omega
  refine ⟨⟨hl1, hd1⟩, ⟨hl2, hd2⟩, ⟨hl3, hd3⟩, ?_⟩
  by_cases hc : w (n + 3) = true
  · -- black: south -> east, back at the top level
    have hw3 : w (n + 3) = true := hc
    obtain ⟨hp4, hd4⟩ := step_pose (d' := .east) hw3 (by rw [hd3]; rfl)
    have hl4 : lvl p q (wordPos w (n + 4)) = M := by
      rw [hp4, lvl_move_east, hl3]; omega
    have hpos4 : wordPos w (n + 4) = addPoint (wordPos w n) (2, 0) := by
      rw [hp4, hpos3]
      apply Prod.ext <;> simp only [move, addPoint] <;> omega
    exact Or.inr ⟨hl4, hd4, hpos4⟩
  · -- white: south -> west, back on the floor
    have hw3 : w (n + 3) = false := by
      cases h : w (n + 3)
      · rfl
      · exact absurd h hc
    obtain ⟨hp4, hd4⟩ := step_pose (d' := .west) hw3 (by rw [hd3]; rfl)
    have hl4 : lvl p q (wordPos w (n + 4)) = M - 2 * p := by
      rw [hp4, lvl_move_west, hl3]; omega
    have hpos4 : wordPos w (n + 4) = wordPos w n := by
      rw [hp4, hpos3]
      apply Prod.ext <;> simp only [move, addPoint] <;> omega
    exact Or.inl ⟨hl4, hd4, hpos4⟩

/-- **Case I state chain.**  Starting from a top-level eastward pose, at every phase
`n0 + 4k` the ant is either at the top (level `M`, east, same cell) or on the exact
window floor (level `M - 2p`, west, two cells west); and the three intermediate
phases of each block never sit at level `M`. -/
theorem case1_chain {p q M : Int} {w : Nat → Bool} {n0 : Nat}
    (hq : 0 < q) (hqp : q < p) (hp2q : p < 2 * q)
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl p q (wordPos w n0) = M)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - 2 * p ≤ lvl p q (wordPos w m)) :
    (∀ k : Nat,
      (lvl p q (wordPos w (n0 + 4 * k)) = M ∧
          (wordTrace w (n0 + 4 * k)).2 = .east ∧
          wordPos w (n0 + 4 * k) = wordPos w n0) ∨
        (lvl p q (wordPos w (n0 + 4 * k)) = M - 2 * p ∧
          (wordTrace w (n0 + 4 * k)).2 = .west ∧
          wordPos w (n0 + 4 * k) = addPoint (wordPos w n0) (-2, 0))) ∧
    (∀ k : Nat,
      lvl p q (wordPos w (n0 + 4 * k + 1)) ≠ M ∧
      lvl p q (wordPos w (n0 + 4 * k + 2)) ≠ M ∧
      lvl p q (wordPos w (n0 + 4 * k + 3)) ≠ M) := by
  have main : ∀ k : Nat,
      (lvl p q (wordPos w (n0 + 4 * k)) = M ∧
          (wordTrace w (n0 + 4 * k)).2 = .east ∧
          wordPos w (n0 + 4 * k) = wordPos w n0) ∨
        (lvl p q (wordPos w (n0 + 4 * k)) = M - 2 * p ∧
          (wordTrace w (n0 + 4 * k)).2 = .west ∧
          wordPos w (n0 + 4 * k) = addPoint (wordPos w n0) (-2, 0)) := by
    intro k
    induction k with
    | zero =>
        have e : n0 + 4 * 0 = n0 := by omega
        rw [e]
        exact Or.inl ⟨hlev0, hdir0, rfl⟩
    | succ k ih =>
        have e : n0 + 4 * (k + 1) = (n0 + 4 * k) + 4 := by omega
        rw [e]
        rcases ih with ⟨hl, hd, hp⟩ | ⟨hl, hd, hp⟩
        · obtain ⟨-, -, -, hfin⟩ :=
            case1_top_block (p := p) (q := q) (M := M) (w := w) (n := n0 + 4 * k)
              hq hqp hp2q hd hl hmax hmin
          rcases hfin with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
          · exact Or.inl ⟨a1, a2, by rw [a3]; exact hp⟩
          · refine Or.inr ⟨a1, a2, ?_⟩
            rw [a3, hp]
        · obtain ⟨-, -, -, hfin⟩ :=
            case1_floor_block (p := p) (q := q) (M := M) (w := w) (n := n0 + 4 * k)
              hq hqp hp2q hd hl hmax hmin
          rcases hfin with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
          · refine Or.inr ⟨a1, a2, ?_⟩
            rw [a3]; exact hp
          · refine Or.inl ⟨a1, a2, ?_⟩
            rw [a3, hp]
            exact addPoint_neg2_pos2 _
  refine ⟨main, ?_⟩
  intro k
  rcases main k with ⟨hl, hd, -⟩ | ⟨hl, hd, -⟩
  · obtain ⟨⟨hl1, -⟩, ⟨hl2, -⟩, ⟨hl3, -⟩, -⟩ :=
      case1_top_block (p := p) (q := q) (M := M) (w := w) (n := n0 + 4 * k)
        hq hqp hp2q hd hl hmax hmin
    exact ⟨by rw [hl1]; omega, by rw [hl2]; omega, by rw [hl3]; omega⟩
  · obtain ⟨⟨hl1, -⟩, ⟨hl2, -⟩, ⟨hl3, -⟩, -⟩ :=
      case1_floor_block (p := p) (q := q) (M := M) (w := w) (n := n0 + 4 * k)
        hq hqp hp2q hd hl hmax hmin
    exact ⟨by rw [hl1]; omega, by rw [hl2]; omega, by rw [hl3]; omega⟩

/-- **Case I: depth `2a` is impossible.**  A trajectory whose level stays in
`[M - 2a, M]`, whose phase `n0` is at the top level facing east, and whose drift over
one period is `(b, -a)` cannot exist when `a < 2b`.  The period is a closed walk of the
two-corridor state graph, hence has zero point displacement. -/
theorem case1_no_depth_two_a {a b : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (hb : 0 < b) (hba : b < a) (ha2b : a < 2 * b)
    (hdP : (wordTrace w P).2 = .north)
    (hdrift : wordDrift P w = (b, -a))
    (hdir0 : (wordTrace (repeatWord P w) n0).2 = .east)
    (hlev0 : lvl a b (wordPos (repeatWord P w) n0) = M)
    (hmax : ∀ m, lvl a b (wordPos (repeatWord P w) m) ≤ M)
    (hmin : ∀ m, M - 2 * a ≤ lvl a b (wordPos (repeatWord P w) m)) :
    False := by
  obtain ⟨hmain, hmid⟩ :=
    case1_chain (p := a) (q := b) (M := M) (w := repeatWord P w) (n0 := n0)
      hb hba ha2b hdir0 hlev0 hmax hmin
  have hlvlv : lvl a b (b, -a) = 0 := by
    simp only [lvl]
    rw [Int.mul_neg, Int.mul_comm b a]
    omega
  -- the period is level-neutral, so the final level is again `M`
  have hper := congrArg Prod.fst (repeatWord_trace_period (P := P) (w := w) hdP n0)
  rw [hdrift] at hper
  have hper' : wordPos (repeatWord P w) (n0 + P) =
      addPoint (b, -a) (wordPos (repeatWord P w) n0) := hper
  have hlvlper : lvl a b (wordPos (repeatWord P w) (n0 + P)) = M := by
    rw [hper', lvl_addPoint, hlvlv, hlev0]
    simp
  obtain ⟨K, hPK⟩ : ∃ K, P = 4 * K + P % 4 := ⟨P / 4, by omega⟩
  have hr4 : P % 4 < 4 := Nat.mod_lt _ (by decide)
  have hcases : P % 4 = 0 ∨ P % 4 = 1 ∨ P % 4 = 2 ∨ P % 4 = 3 := by omega
  have hpoz : wordPos (repeatWord P w) (n0 + P) =
      addPoint (b, -a) (wordPos (repeatWord P w) n0) := hper'
  rcases hcases with h0 | h1 | h2 | h3
  · -- P = 4K : the period ends at the top, hence with zero displacement
    have hPn : n0 + P = n0 + 4 * K := by omega
    rw [hPn] at hlvlper hpoz
    rcases hmain K with ⟨-, -, hpos⟩ | ⟨hfloor, -, -⟩
    · rw [hpos] at hpoz
      have hzero : b = 0 := by
        have := congrArg Prod.fst hpoz
        simp only [addPoint] at this
        omega
      omega
    · omega
  · have hPn : n0 + P = n0 + 4 * K + 1 := by omega
    rw [hPn] at hlvlper
    exact absurd hlvlper (hmid K).1
  · have hPn : n0 + P = n0 + 4 * K + 2 := by omega
    rw [hPn] at hlvlper
    exact absurd hlvlper (hmid K).2.1
  · have hPn : n0 + P = n0 + 4 * K + 3 := by omega
    rw [hPn] at hlvlper
    exact absurd hlvlper (hmid K).2.2

/-! ## 4. The Round 30 top-phase construction, factored out -/

/-- **Top phase facing east.**  From a `ConsistentWord` of oblique drift `(b,-a)` whose
period attains its maximum level `M`, there is a phase `n0 > 0` of the periodic
extension with level `M` and heading east, and the whole extension is bounded by `M`
above.  (This is the Round 30 construction: the `stableRank = 0` member of the top
translation class reads white, hence faces east.) -/
theorem top_phase_east_exists {a b : Int} {P : Nat} {w : Nat → Bool} {M : Int}
    (hb : 0 < b) (hba : b < a) (h : ConsistentWord P w)
    (hdrift : wordDrift P w = (b, -a))
    (hMex : ∃ i, i < P ∧ lvl a b (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a b (wordPos w j) ≤ M) :
    ∃ n0 : Nat, 0 < n0 ∧ lvl a b (wordPos (repeatWord P w) n0) = M ∧
      (wordTrace (repeatWord P w) n0).2 = .east ∧
      (∀ m, lvl a b (wordPos (repeatWord P w) m) ≤ M) := by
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
  have hdirus : (wordTrace (repeatWord P w) (i0 + P)).2 = .east :=
    dir_east_of_top_white hp hb hjpos huj hlvluj hmaxu
  exact ⟨i0 + P, hjpos, hlvluj, hdirus, hmaxu⟩

/-- **Case I depth bound.**  For `0 < b < a < 2b`, every `ConsistentWord` of drift
`(b,-a)` whose level window has top `M` and depth `H` satisfies `2a + 1 <= H`.
(The Round 30 lower bound gives `2a <= H`; this file excludes `H = 2a`.) -/
theorem oblique_drift_level_gap_caseI {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (hba : b < a) (ha2b : a < 2 * b) (h : ConsistentWord P w)
    (hdrift : wordDrift P w = (b, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a b (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a b (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a b (wordPos (repeatWord P w) m)) :
    2 * a + 1 ≤ H := by
  have hbase := oblique_drift_level_gap (a := a) (b := b) (P := P) (w := w)
    hb hba h hdrift hMex hmaxP hH
  have hminval : min (2 * a) (a + 2 * b) = 2 * a := by
    rw [Int.min_def]
    split <;> omega
  rw [hminval] at hbase
  by_cases hlt : H < 2 * a + 1
  · exfalso
    -- then `H = 2a`, which is impossible
    have hEq : H = 2 * a := by omega
    obtain ⟨n0, hn0pos, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := b) (P := P) (w := w) (M := M)
        hb hba h hdrift hMex hmaxP
    have hmin2 : ∀ m, M - 2 * a ≤ lvl a b (wordPos (repeatWord P w) m) := by
      intro m
      have := hH m
      omega
    exact case1_no_depth_two_a (a := a) (b := b) (P := P) (w := w) (M := M) (n0 := n0)
      hb hba ha2b h.1 hdrift hdir0 hlev0 hmax hmin2
  · omega

/-! ## 5. Bridge to the Colour clause (used in `r31_r0_gap.py`) -/

/-- **Rank-0 phases read white.**  In a `ConsistentWord`, a phase whose translation
class has no *earlier* member (in the `(lift descending, index ascending)` order) has
`priorPhases = []`, hence rank `0`, hence reads white.  In particular every class with
a single in-period visit reads white.

Equivalently: `#black = sum over classes of floor(classSize / 2)`, so a `relaxed`
pseudo-witness that puts a black read on a singleton class cannot be a `ConsistentWord`.
-/
theorem consistentWord_white_of_priorPhases_nil {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) {i : Nat} (hi : i < P)
    (h0 : priorPhases P w i = []) : w i = false := by
  have hc := h.2.2 i hi
  rw [h0] at hc
  simpa using hc

/-! ## 6. Explicit instances -/

/-- Instance `(3,-5)` (`a = 5`, `b = 3`, `a < 2b`): the level depth is at least
`2a + 1 = 11`.  This closes the Round 30 gap `H = 10` for `(3,-5)`. -/
theorem three_five_depth_eleven {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -5))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 5 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 5 3 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 5 3 (wordPos (repeatWord P w) m)) :
    11 ≤ H := by
  have hmain := oblique_drift_level_gap_caseI (a := 5) (b := 3) (P := P) (w := w)
    (by decide) (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- Depth form for `(3,-5)`: no `ConsistentWord` of drift `(3,-5)` stays within
level depth `10` of its maximum level. -/
theorem no_consistentWord_three_five_of_depth_ten {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -5))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 5 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 5 3 (wordPos w j) ≤ M)
    (hH : ∀ m, M - 10 ≤ lvl 5 3 (wordPos (repeatWord P w) m)) :
    False := by
  have h11 := three_five_depth_eleven (P := P) (w := w) h hdrift hMex hmaxP hH
  omega

/-- Instance `(2,-3)` (`a = 3`, `b = 2`, `a < 2b`): depth at least `2a + 1 = 7`. -/
theorem two_three_depth_seven {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (2, -3))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 3 2 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 3 2 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 3 2 (wordPos (repeatWord P w) m)) :
    7 ≤ H := by
  have hmain := oblique_drift_level_gap_caseI (a := 3) (b := 2) (P := P) (w := w)
    (by decide) (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- Depth form for `(2,-3)`: depth `6` is impossible. -/
theorem no_consistentWord_two_three_of_depth_six {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (2, -3))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 3 2 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 3 2 (wordPos w j) ≤ M)
    (hH : ∀ m, M - 6 ≤ lvl 3 2 (wordPos (repeatWord P w) m)) :
    False := by
  have h7 := two_three_depth_seven (P := P) (w := w) h hdrift hMex hmaxP hH
  omega

/-- Instance `(3,-4)` (`a = 4`, `b = 3`, `a < 2b`): depth at least `2a + 1 = 9`. -/
theorem three_four_depth_nine {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -4))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 4 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 4 3 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 4 3 (wordPos (repeatWord P w) m)) :
    9 ≤ H := by
  have hmain := oblique_drift_level_gap_caseI (a := 4) (b := 3) (P := P) (w := w)
    (by decide) (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- Instance `(4,-5)` (`a = 5`, `b = 4`, `a < 2b`): depth at least `2a + 1 = 11`. -/
theorem four_five_depth_eleven {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (4, -5))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 5 4 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 5 4 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 5 4 (wordPos (repeatWord P w) m)) :
    11 ≤ H := by
  have hmain := oblique_drift_level_gap_caseI (a := 5) (b := 4) (P := P) (w := w)
    (by decide) (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

end Structural31
end LangtonsAnt
