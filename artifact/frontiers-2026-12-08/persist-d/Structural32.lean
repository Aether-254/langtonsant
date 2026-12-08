/-
Structural32.lean -- Round 32 pure-kernel results for research track D.

Mission (Round 31 handoff, action 1): the **Case II** boundary depth
`H = a + 2b` (`2b < a`) for the oblique family `(i_3)` (`drift = (b, -a)`,
`0 < b < a`).  Round 30 gives `H >= min (2a) (a + 2b)`; in Case II this is
`H >= a + 2b`.  This file excludes the equality case `H = a + 2b` for the
sub-family `3b < a`, hence `H >= a + 2b + 1` there.

The mechanism.  Put `p = a`, `q = b`, `M` = top level, window `[M - p - 2q, M]`.

* `step1'`, `step2'` (Round 30) are always forced, so the top-east phase is
  followed by the **anchor** `(level M - p - q, heading west)` two steps later.
* From the anchor the *first* read is free.  Both branches are 4-cycles:
  * white: `W -> N -> E -> S -> W` at levels `M-p-q, M-p, M, M-q, M-p-q`;
  * black: `W -> S -> E -> N -> W` at levels `M-p-q, M-p-2q, M-2q, M-q, M-p-q`,
    where the second step is forced black (white at the floor would leave the
    window) and the third step is black because the alternative, white at level
    `M - 2q` heading east, lands at level `M - 3q` heading south where **both**
    reads leave the window when `3q < p` (white: `-p`, black: `+p > 3q`).
* Every closed walk through the anchor therefore has point displacement `0`,
  and the period's drift `(b, -a)` (a closed walk!) would have to vanish.

This is the exact analogue of Structural31's `case1_*` chain, on the other
corridor pair.  At `3q = p` the third step is *not* forced (level `M` is
reachable), the state graph gains a third 4-cycle, and the argument genuinely
fails -- matching the `r32_probe.py` graph dump.

Contents
  Section 1  the two anchor blocks (white read / black read).
  Section 2  the anchor return `case2_anchor_block` and the chain lemma.
  Section 3  the Case II depth bound `a + 2b + 1 <= H`.
  Section 4  instances and the depth-free (spread) form.
-/

import Structural31

set_option linter.unusedVariables false

namespace LangtonsAnt
namespace Structural32

open Structural29
open Structural30
open Structural31

/-! ## 1. The two anchor blocks (`3q < p`, depth `p + 2q`) -/

/-- **White read at the anchor, Case II.**  At level `M - p - q` heading west,
window depth `p + 2q`, `3q < p`: if the read is white, the next three reads are
forced white (`N, E, S`) and the fourth returns to the anchor with zero
displacement.  Levels: `M-p, M, M-q`. -/
theorem case2_white_block {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (hqp : q < p) (h3 : 3 * q < p)
    (hw : w n = false)
    (hdir : (wordTrace w n).2 = .west)
    (hlev : lvl p q (wordPos w n) = M - p - q)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m)) :
    (lvl p q (wordPos w (n + 1)) = M - p ∧ (wordTrace w (n + 1)).2 = .north) ∧
    (lvl p q (wordPos w (n + 2)) = M ∧ (wordTrace w (n + 2)).2 = .east) ∧
    (lvl p q (wordPos w (n + 3)) = M - q ∧ (wordTrace w (n + 3)).2 = .south) ∧
    (lvl p q (wordPos w (n + 4)) = M - p - q ∧ (wordTrace w (n + 4)).2 = .west ∧
      wordPos w (n + 4) = wordPos w n) := by
  have h2q : 2 * q < p := by omega
  -- step 1: white, west -> north, level `M - p`
  obtain ⟨hp1, hd1⟩ := step_pose (d' := .north) hw (by rw [hdir]; rfl)
  have hl1 : lvl p q (wordPos w (n + 1)) = M - p := by
    rw [hp1, lvl_move_north, hlev]; omega
  -- step 2: black would go west, level `M - 2p < M - p - 2q`
  have hw1 : w (n + 1) = false :=
    white_of_black_out (p := p) (q := q) (H := p + 2 * q) (d' := .west)
      (by rw [hd1]; rfl) hmax hmin
      (by rw [lvl_move_west, hl1]; right; omega)
  obtain ⟨hp2, hd2⟩ := step_pose (d' := .east) hw1 (by rw [hd1]; rfl)
  have hl2 : lvl p q (wordPos w (n + 2)) = M := by
    rw [hp2, lvl_move_east, hl1]; omega
  -- step 3: black would go north, level `M + q > M`
  have hw2 : w (n + 2) = false :=
    white_of_black_out (p := p) (q := q) (H := p + 2 * q) (d' := .north)
      (by rw [hd2]; rfl) hmax hmin
      (by rw [lvl_move_north, hl2]; left; omega)
  obtain ⟨hp3, hd3⟩ := step_pose (d' := .south) hw2 (by rw [hd2]; rfl)
  have hl3 : lvl p q (wordPos w (n + 3)) = M - q := by
    rw [hp3, lvl_move_south, hl2] <;> omega
  -- step 4: black would go east, level `M - q + p > M`
  have hw3 : w (n + 3) = false :=
    white_of_black_out (p := p) (q := q) (H := p + 2 * q) (d' := .east)
      (by rw [hd3]; rfl) hmax hmin
      (by rw [lvl_move_east, hl3]; left; omega)
  obtain ⟨hp4, hd4⟩ := step_pose (d' := .west) hw3 (by rw [hd3]; rfl)
  have hl4 : lvl p q (wordPos w (n + 4)) = M - p - q := by
    rw [hp4, lvl_move_west, hl3]; omega
  have hpos4 : wordPos w (n + 4) = wordPos w n := by
    rw [hp4, hp3, hp2, hp1]
    apply Prod.ext <;> simp only [move] <;> omega
  exact ⟨⟨hl1, hd1⟩, ⟨hl2, hd2⟩, ⟨hl3, hd3⟩, ⟨hl4, hd4, hpos4⟩⟩

/-- **Black read at the anchor, Case II.**  At level `M - p - q` heading west,
window depth `p + 2q`, `3q < p`: if the read is black the next three reads are
*forced* black (`S`, `E`, `N`) and the fourth returns to the anchor with zero
displacement.  Levels: `M-p-2q, M-2q, M-q`.

The third read is the interesting one: white at level `M - 2q` heading east
would reach level `M - 3q` heading south, where white (`-p`) leaves the window
below and black (`+p`) leaves it above because `3q < p`.  That is the
"two-step lookahead" of the Round 31 handoff. -/
theorem case2_black_block {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (hqp : q < p) (h3 : 3 * q < p)
    (hw : w n = true)
    (hdir : (wordTrace w n).2 = .west)
    (hlev : lvl p q (wordPos w n) = M - p - q)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m)) :
    (lvl p q (wordPos w (n + 1)) = M - p - 2 * q ∧
        (wordTrace w (n + 1)).2 = .south) ∧
    (lvl p q (wordPos w (n + 2)) = M - 2 * q ∧ (wordTrace w (n + 2)).2 = .east) ∧
    (lvl p q (wordPos w (n + 3)) = M - q ∧ (wordTrace w (n + 3)).2 = .north) ∧
    (lvl p q (wordPos w (n + 4)) = M - p - q ∧ (wordTrace w (n + 4)).2 = .west ∧
      wordPos w (n + 4) = wordPos w n) := by
  -- step 1: black, west -> south, level `M - p - 2q` (the window floor)
  obtain ⟨hp1, hd1⟩ := step_pose (d' := .south) hw (by rw [hdir]; rfl)
  have hl1 : lvl p q (wordPos w (n + 1)) = M - p - 2 * q := by
    rw [hp1, lvl_move_south, hlev]; omega
  -- step 2: white would go west, below the floor
  have hw1 : w (n + 1) = true :=
    black_of_white_out (p := p) (q := q) (H := p + 2 * q) (d' := .west)
      (by rw [hd1]; rfl) hmax hmin
      (by rw [lvl_move_west, hl1]; right; omega)
  obtain ⟨hp2, hd2⟩ := step_pose (d' := .east) hw1 (by rw [hd1]; rfl)
  have hl2 : lvl p q (wordPos w (n + 2)) = M - 2 * q := by
    rw [hp2, lvl_move_east, hl1]; omega
  -- step 3: white would go south to level `M - 3q` heading `.south`, where
  -- *both* reads leave the window; hence the read must be black.
  have hw2 : w (n + 2) = true := by
    by_cases hc : w (n + 2) = true
    · exact hc
    · exfalso
      have hc' : w (n + 2) = false := by
        cases h : w (n + 2)
        · rfl
        · exact absurd h hc
      obtain ⟨hp3, hd3⟩ := step_pose (d' := .south) hc' (by rw [hd2]; rfl)
      have hl3 : lvl p q (wordPos w (n + 3)) = M - 3 * q := by
        rw [hp3, lvl_move_south, hl2]; omega
      by_cases hd : w (n + 3) = true
      · -- black: east, level `M - 3q + p > M` since `3q < p`
        obtain ⟨hp4, hd4⟩ := step_pose (d' := .east) hd (by rw [hd3]; rfl)
        have hl4 : lvl p q (wordPos w (n + 4)) = M - 3 * q + p := by
          rw [hp4, lvl_move_east, hl3]
        have := hmax (n + 4)
        omega
      · -- white: west, level `M - 3q - p < M - p - 2q` (the floor)
        have hd' : w (n + 3) = false := by
          cases h : w (n + 3)
          · rfl
          · exact absurd h hd
        obtain ⟨hp4, hd4⟩ := step_pose (d' := .west) hd' (by rw [hd3]; rfl)
        have hl4 : lvl p q (wordPos w (n + 4)) = M - 3 * q - p := by
          rw [hp4, lvl_move_west, hl3]
        have := hmin (n + 4)
        omega
  obtain ⟨hp3, hd3⟩ := step_pose (d' := .north) hw2 (by rw [hd2]; rfl)
  have hl3 : lvl p q (wordPos w (n + 3)) = M - q := by
    rw [hp3, lvl_move_north, hl2]; omega
  -- step 4: white would go east, level `M - q + p > M`
  have hw3 : w (n + 3) = true :=
    black_of_white_out (p := p) (q := q) (H := p + 2 * q) (d' := .east)
      (by rw [hd3]; rfl) hmax hmin
      (by rw [lvl_move_east, hl3]; left; omega)
  obtain ⟨hp4, hd4⟩ := step_pose (d' := .west) hw3 (by rw [hd3]; rfl)
  have hl4 : lvl p q (wordPos w (n + 4)) = M - p - q := by
    rw [hp4, lvl_move_west, hl3]; omega
  have hpos4 : wordPos w (n + 4) = wordPos w n := by
    rw [hp4, hp3, hp2, hp1]
    apply Prod.ext <;> simp only [move] <;> omega
  exact ⟨⟨hl1, hd1⟩, ⟨hl2, hd2⟩, ⟨hl3, hd3⟩, ⟨hl4, hd4, hpos4⟩⟩

/-! ## 2. The anchor return and the chain lemma -/

/-- **`case2_anchor_block`** (the Round 31 handoff target).  At the anchor
`(level M - p - q, heading west)` with `3q < p` and window depth `p + 2q`, four
steps return to the anchor exactly: same level, same heading, same cell.

Both colour branches are closed walks with point displacement `0`, so this is
unconditional in the read at the anchor. -/
theorem case2_anchor_block {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (hqp : q < p) (h3 : 3 * q < p)
    (hdir : (wordTrace w n).2 = .west)
    (hlev : lvl p q (wordPos w n) = M - p - q)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - p - 2 * q ≤ lvl p q (wordPos w m)) :
    lvl p q (wordPos w (n + 4)) = M - p - q ∧
      (wordTrace w (n + 4)).2 = .west ∧
      wordPos w (n + 4) = wordPos w n := by
  have hmin' : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m) := by
    intro m
    have := hmin m
    omega
  by_cases hc : w n = true
  · obtain ⟨-, -, -, hf⟩ :=
      case2_black_block (p := p) (q := q) (M := M) (w := w) (n := n)
        hq hqp h3 hc hdir hlev hmax hmin'
    exact ⟨hf.1, hf.2.1, hf.2.2⟩
  · have hc' : w n = false := by
      cases h : w n
      · rfl
      · exact absurd h hc
    obtain ⟨-, -, -, hf⟩ :=
      case2_white_block (p := p) (q := q) (M := M) (w := w) (n := n)
        hq hqp h3 hc' hdir hlev hmax hmin'
    exact ⟨hf.1, hf.2.1, hf.2.2⟩

/-- **Case II state chain.**  Starting at the anchor, at every phase `n0 + 4k`
the ant is back at the anchor (same cell, heading west, level `M - p - q`); and
the three intermediate phases of each block never sit at the anchor level
(they are one of `M-p, M, M-q` in the white branch and `M-p-2q, M-2q, M-q` in
the black branch). -/
theorem case2_chain {p q M : Int} {w : Nat → Bool} {n0 : Nat}
    (hq : 0 < q) (hqp : q < p) (h3 : 3 * q < p)
    (hdir0 : (wordTrace w n0).2 = .west)
    (hlev0 : lvl p q (wordPos w n0) = M - p - q)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m)) :
    (∀ k : Nat,
        lvl p q (wordPos w (n0 + 4 * k)) = M - p - q ∧
          (wordTrace w (n0 + 4 * k)).2 = .west ∧
          wordPos w (n0 + 4 * k) = wordPos w n0) ∧
      (∀ k : Nat,
        lvl p q (wordPos w (n0 + 4 * k + 1)) ≠ M - p - q ∧
        lvl p q (wordPos w (n0 + 4 * k + 2)) ≠ M - p - q ∧
        lvl p q (wordPos w (n0 + 4 * k + 3)) ≠ M - p - q) := by
  have main : ∀ k : Nat,
      lvl p q (wordPos w (n0 + 4 * k)) = M - p - q ∧
        (wordTrace w (n0 + 4 * k)).2 = .west ∧
        wordPos w (n0 + 4 * k) = wordPos w n0 := by
    intro k
    induction k with
    | zero =>
        have e : n0 + 4 * 0 = n0 := by omega
        rw [e]
        exact ⟨hlev0, hdir0, rfl⟩
    | succ k ih =>
        have e : n0 + 4 * (k + 1) = (n0 + 4 * k) + 4 := by omega
        rw [e]
        obtain ⟨hl, hd, hp⟩ := ih
        by_cases hc : w (n0 + 4 * k) = true
        · obtain ⟨-, -, -, hfin⟩ :=
            case2_black_block (p := p) (q := q) (M := M) (w := w) (n := n0 + 4 * k)
              hq hqp h3 hc hd hl hmax hmin
          exact ⟨hfin.1, hfin.2.1, by rw [hfin.2.2]; exact hp⟩
        · have hc' : w (n0 + 4 * k) = false := by
            cases h : w (n0 + 4 * k)
            · rfl
            · exact absurd h hc
          obtain ⟨-, -, -, hfin⟩ :=
            case2_white_block (p := p) (q := q) (M := M) (w := w) (n := n0 + 4 * k)
              hq hqp h3 hc' hd hl hmax hmin
          exact ⟨hfin.1, hfin.2.1, by rw [hfin.2.2]; exact hp⟩
  refine ⟨main, ?_⟩
  intro k
  obtain ⟨hl, hd, -⟩ := main k
  by_cases hc : w (n0 + 4 * k) = true
  · obtain ⟨⟨hl1, -⟩, ⟨hl2, -⟩, ⟨hl3, -⟩, -⟩ :=
      case2_black_block (p := p) (q := q) (M := M) (w := w) (n := n0 + 4 * k)
        hq hqp h3 hc hd hl hmax hmin
    refine ⟨?_, ?_, ?_⟩
    · rw [hl1]; intro hh; omega
    · rw [hl2]; intro hh; omega
    · rw [hl3]; intro hh; omega
  · have hc' : w (n0 + 4 * k) = false := by
      cases h : w (n0 + 4 * k)
      · rfl
      · exact absurd h hc
    obtain ⟨⟨hl1, -⟩, ⟨hl2, -⟩, ⟨hl3, -⟩, -⟩ :=
      case2_white_block (p := p) (q := q) (M := M) (w := w) (n := n0 + 4 * k)
        hq hqp h3 hc' hd hl hmax hmin
    refine ⟨?_, ?_, ?_⟩
    · rw [hl1]; intro hh; omega
    · rw [hl2]; intro hh; omega
    · rw [hl3]; intro hh; omega

/-! ## 3. The Case II depth bound: depth `a + 2b` is impossible when `3b < a` -/

/-- **Case II: depth `a + 2b` is impossible for `3b < a`.**  A trajectory whose
level stays in `[M - a - 2b, M]`, whose phase `n0` is at the top level facing
east, and whose drift over one period is `(b, -a)`, cannot exist.

The top-east phase is followed in two forced white steps by the anchor, and the
anchor chain forces the period (a closed walk) to have zero displacement. -/
theorem case2_no_depth_two_b_plus_a {a b : Int} {P : Nat} {w : Nat → Bool}
    {M : Int} {n0 : Nat}
    (hb : 0 < b) (hba : b < a) (h3 : 3 * b < a)
    (hdP : (wordTrace w P).2 = .north)
    (hdrift : wordDrift P w = (b, -a))
    (hdir0 : (wordTrace (repeatWord P w) n0).2 = .east)
    (hlev0 : lvl a b (wordPos (repeatWord P w) n0) = M)
    (hmax : ∀ m, lvl a b (wordPos (repeatWord P w) m) ≤ M)
    (hmin : ∀ m, M - a - 2 * b ≤ lvl a b (wordPos (repeatWord P w) m)) :
    False := by
  -- the two forced white steps from the top-east phase reach the anchor
  have hmax0 : ∀ m, lvl a b (wordPos (repeatWord P w) m) ≤
      lvl a b (wordPos (repeatWord P w) n0) := by
    intro m
    rw [hlev0]
    exact hmax m
  obtain ⟨-, e1⟩ :=
    step1' (p := a) (q := b) (w := repeatWord P w) (n := n0) hb hdir0 hmax0
  obtain ⟨-, e2⟩ :=
    step2' (p := a) (q := b) (w := repeatWord P w) (n := n0) hb hba hdir0 hmax0
  have hdir2 : (wordTrace (repeatWord P w) (n0 + 2)).2 = .west :=
    congrArg Prod.snd e2
  have hpos2 : wordPos (repeatWord P w) (n0 + 2) =
      move (move (wordPos (repeatWord P w) n0) .south) .west :=
    congrArg Prod.fst e2
  have hlvl2 : lvl a b (wordPos (repeatWord P w) (n0 + 2)) = M - a - b := by
    rw [hpos2, lvl_move_west, lvl_move_south, hlev0]
    omega
  have hmin2 : ∀ m, M - (a + 2 * b) ≤ lvl a b (wordPos (repeatWord P w) m) := by
    intro m
    have := hmin m
    omega
  obtain ⟨hmain, hmid⟩ :=
    case2_chain (p := a) (q := b) (M := M) (w := repeatWord P w) (n0 := n0 + 2)
      hb hba h3 hdir2 hlvl2 hmax hmin2
  -- the drift is level-neutral, so the period end is again at anchor level
  have hlvlv : lvl a b (b, -a) = 0 := by
    simp only [lvl]
    rw [Int.mul_neg, Int.mul_comm b a]
    omega
  have hper : wordPos (repeatWord P w) ((n0 + 2) + P) =
      addPoint (b, -a) (wordPos (repeatWord P w) (n0 + 2)) := by
    have := congrArg Prod.fst (repeatWord_trace_period (P := P) (w := w) hdP (n0 + 2))
    rw [hdrift] at this
    exact this
  have hlvlper : lvl a b (wordPos (repeatWord P w) ((n0 + 2) + P)) = M - a - b := by
    rw [hper, lvl_addPoint, hlvlv, hlvl2]
    simp
  obtain ⟨K, hPK⟩ : ∃ K, P = 4 * K + P % 4 := ⟨P / 4, by omega⟩
  have hr4 : P % 4 < 4 := Nat.mod_lt _ (by decide)
  have hcases : P % 4 = 0 ∨ P % 4 = 1 ∨ P % 4 = 2 ∨ P % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · -- `P = 4K`: the period ends back at the anchor cell, so the drift vanishes
    have hPn : (n0 + 2) + P = (n0 + 2) + 4 * K := by omega
    rw [hPn] at hper
    obtain ⟨-, -, hposK⟩ := hmain K
    rw [hposK] at hper
    have hz : b = 0 := by
      have := congrArg Prod.fst hper
      simp only [addPoint] at this
      omega
    omega
  · have hPn : (n0 + 2) + P = (n0 + 2) + 4 * K + 1 := by omega
    rw [hPn] at hlvlper
    exact absurd hlvlper (hmid K).1
  · have hPn : (n0 + 2) + P = (n0 + 2) + 4 * K + 2 := by omega
    rw [hPn] at hlvlper
    exact absurd hlvlper (hmid K).2.1
  · have hPn : (n0 + 2) + P = (n0 + 2) + 4 * K + 3 := by omega
    rw [hPn] at hlvlper
    exact absurd hlvlper (hmid K).2.2

/-- **Case II depth bound.**  For `0 < b < a` with `3b < a`, every
`ConsistentWord` of drift `(b,-a)` whose level window has top `M` and depth `H`
satisfies `a + 2b + 1 <= H`.  (Round 30 gives `a + 2b <= H` in Case II; this
file excludes `H = a + 2b`.) -/
theorem oblique_drift_level_gap_caseII {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (hba : b < a) (h3 : 3 * b < a) (h : ConsistentWord P w)
    (hdrift : wordDrift P w = (b, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a b (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a b (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a b (wordPos (repeatWord P w) m)) :
    a + 2 * b + 1 ≤ H := by
  have hbase := oblique_drift_level_gap (a := a) (b := b) (P := P) (w := w)
    hb hba h hdrift hMex hmaxP hH
  have hminval : min (2 * a) (a + 2 * b) = a + 2 * b := by
    rw [Int.min_def]
    split <;> omega
  rw [hminval] at hbase
  by_cases hlt : H < a + 2 * b + 1
  · exfalso
    have hEq : H = a + 2 * b := by omega
    obtain ⟨n0, -, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := b) (P := P) (w := w) (M := M)
        hb hba h hdrift hMex hmaxP
    have hmin2 : ∀ m, M - a - 2 * b ≤ lvl a b (wordPos (repeatWord P w) m) := by
      intro m
      have := hH m
      rw [hEq] at this
      omega
    exact case2_no_depth_two_b_plus_a (a := a) (b := b) (P := P) (w := w) (M := M)
      (n0 := n0) hb hba h3 h.1 hdrift hdir0 hlev0 hmax hmin2
  · omega

/-! ## 4. Instances and the depth-free (spread) form -/

/-- Instance `(1,-4)` (`a = 4`, `b = 1`, `3b < a`): depth at least
`a + 2b + 1 = 7`.  Round 30 gave `6`. -/
theorem one_four_depth_seven {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (1, -4))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 4 1 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 4 1 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 4 1 (wordPos (repeatWord P w) m)) :
    7 ≤ H := by
  have hmain := oblique_drift_level_gap_caseII (a := 4) (b := 1) (P := P) (w := w)
    (by decide) (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- Instance `(1,-5)` (`a = 5`, `b = 1`): depth at least `8`. -/
theorem one_five_depth_eight {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (1, -5))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 5 1 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 5 1 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 5 1 (wordPos (repeatWord P w) m)) :
    8 ≤ H := by
  have hmain := oblique_drift_level_gap_caseII (a := 5) (b := 1) (P := P) (w := w)
    (by decide) (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- Instance `(2,-7)` (`a = 7`, `b = 2`, `3b = 6 < 7`): depth at least
`a + 2b + 1 = 12`.  Round 30 gave `11`. -/
theorem two_seven_depth_twelve {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (2, -7))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 7 2 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 7 2 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 7 2 (wordPos (repeatWord P w) m)) :
    12 ≤ H := by
  have hmain := oblique_drift_level_gap_caseII (a := 7) (b := 2) (P := P) (w := w)
    (by decide) (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- Instance `(3,-10)` (`a = 10`, `b = 3`, `3b = 9 < 10`): depth at least
`a + 2b + 1 = 17`.  Round 30 gave `16`. -/
theorem three_ten_depth_seventeen {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -10))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 10 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 10 3 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 10 3 (wordPos (repeatWord P w) m)) :
    17 ≤ H := by
  have hmain := oblique_drift_level_gap_caseII (a := 10) (b := 3) (P := P) (w := w)
    (by decide) (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- **Depth-free (spread) form of the Case II bound.**  A `ConsistentWord` with
oblique drift `(b, -a)` and `3b < a` has two phases of one period whose levels
differ by at least `a + 2b + 1`.  No depth parameter appears. -/
theorem oblique_drift_spread_caseII {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (hba : b < a) (h3 : 3 * b < a) (h : ConsistentWord P w)
    (hdrift : wordDrift P w = (b, -a)) :
    ∃ i j : Nat, i < P ∧ j < P ∧
      a + 2 * b + 1 ≤ lvl a b (wordPos w i) - lvl a b (wordPos w j) := by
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
  have hgap := oblique_drift_level_gap_caseII (a := a) (b := b) (P := P) (w := w)
    hb hba h3 h hdrift hMex hmaxP hH
  exact ⟨i, j, hiP, hjP, hgap⟩

/-- Spread instance `(1,-4)`: level spread at least `7` inside one period. -/
theorem one_four_level_spread {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (1, -4)) :
    ∃ i j : Nat, i < P ∧ j < P ∧
      7 ≤ lvl 4 1 (wordPos w i) - lvl 4 1 (wordPos w j) := by
  obtain ⟨i, j, hi, hj, hgap⟩ :=
    oblique_drift_spread_caseII (a := 4) (b := 1) (by decide) (by decide) (by decide)
      (P := P) (w := w) h hdrift
  exact ⟨i, j, hi, hj, by omega⟩

end Structural32
end LangtonsAnt
