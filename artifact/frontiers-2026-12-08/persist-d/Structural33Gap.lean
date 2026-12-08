/-
Structural33Gap.lean -- Round 33 pure-kernel results for research track D.

Mission (Round 32 handoff, action 2): the **Case II middle band** `2b < a < 3b`
of the oblique drift family `(i_3)` (`drift = (b, -a)`, `0 < b < a`).

Round 32 proved `H >= a + 2b + 1` for `3b < a` with the *anchor block*: at depth
`p + 2q` (`p = a`, `q = b`) the top-east phase reaches the anchor
`A = (level M-p-q, heading W)` in two forced steps, and when `3q < p` every
colour-free 4-step walk from `A` returns to `A` with zero displacement.  That
argument provably fails for `3q >= p` (`r32_probe.py`), which left
`2b < a <= 3b` uncovered.  This file closes `2b < a < 3b`.

The mechanism (found by `r33_gap_probe.py`).  Put `r = 3q - p`; the band
`2q < p < 3q` is exactly `0 < r < q`.  At `H = p + 2q` the reachable
`(level, direction)` component has **12** states and the anchor has exactly
**three** legal 4-step walks:

* `wwww` : `A -> (M-p,N) -> (M,E) -> (M-q,S) -> A`, displacement `0`;
* `BBBB` : `A -> (F,S) -> (M-2q,E) -> (M-q,N) -> A`, displacement `0`
  (`F = M-p-2q` is the window floor);
* `BBwB` : `A -> (F,S) -> (M-2q,E) -> (M-3q,S) -> (M-r,E)`, which **does not**
  return to the anchor.

So a bare "return to the anchor" induction is impossible (`r33_out_scan.txt`:
`min_L_plain = none` for all 154 tested pairs).  The fix is to *refine the
anchor*: the third walk lands in the **trap**

  `T = {(M-3q,S)} u {(M-r,E), (M-r-q,S), (M-4q,W), (M-3q,N)}`

and `T` is closed under legal successors: each of its five states has exactly
one legal successor, inside `T` (four forced white steps, one forced black
step).  The four non-tail states form a closed 4-cycle with zero total
displacement.  Hence:

* either the anchor chain runs forever, and every 4-step block returns to the
  anchor with zero displacement;
* or the trajectory enters `T`, and then never leaves it, so it can never be at
  the anchor (or any phase of the anchor chain) again.

Both are incompatible with a drift `(b,-a) != 0`, because the `(level, dir)`
sequence is `P`-periodic while the position is not.  Concretely: in the first
case the `P mod 4` argument of Rounds 31/32 applies verbatim; in the second the
trajectory is trapped at levels `< M` at a phase congruent to `n0 (mod P)`,
whose level is `M`.

The boundary `a = 3b` (`r = 0`) is genuinely different and is **not** claimed
here: then `(M-r,E) = (M,E)` *is* the top-east phase, `T` is not level-disjoint
from the top, and the six-step closed walk
`(M,E) -> (M-q,S) -> A -> (F,S) -> (M-2q,E) -> (M-3q,S) -> (M,E)` has
displacement `(1,-3)`, i.e. the drift direction (`r33_out_boundary.txt`).  So
`H = a + 2b` is attainable at `a = 3b` and no bound `a+2b+1` can hold.

Contents
  Section 1  the trap, its level bound, and three `move` identities.
  Section 2  the white anchor block (`2q < p`, no upper bound on `p`).
  Section 3  the black anchor block: head, return branch, `BBwB` escape.
  Section 4  the trap: entry step, closed zero-displacement 4-cycle, closure.
  Section 5  the anchor chain and its non-anchor intermediate levels.
  Section 6  the Case II middle-band depth bound `a + 2b + 1 <= H`.
  Section 7  the unified statement for all `2b < a` with `a != 3b`.
  Section 8  instances and the spread (depth-free) form.
-/

import Structural32

set_option linter.unusedVariables false

namespace LangtonsAnt
namespace Structural33Gap

open Structural29
open Structural30
open Structural31

/-! ## 1. The trap of the middle band -/

/-- The **trap** of the middle band `2q < p < 3q` at depth `p + 2q`, as a set of
`(level, direction)` states.  The first disjunct is the state the `BBwB` walk
visits one step before entering the closed 4-cycle formed by the other four. -/
def gapTrap (p q M : Int) (L : Int) (d : Direction) : Prop :=
  (L = M - 3 * q ∧ d = .south) ∨
    (L = M - 3 * q + p ∧ d = .east) ∨
      (L = M - 3 * q + p - q ∧ d = .south) ∨
        (L = M - 4 * q ∧ d = .west) ∨
          (L = M - 3 * q ∧ d = .north)

/-- Every trap level is strictly below the top level `M`.  This is exactly where
`p < 3q` is used: it makes `M - 3q + p < M`. -/
theorem gapTrap_level_lt {p q M L : Int} {d : Direction}
    (hq : 0 < q) (h3q : p < 3 * q) (h : gapTrap p q M L d) : L < M := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega

/-- `N, E, S, W` closes (white anchor block). -/
theorem move_NESW (z : Point) :
    move (move (move (move z .north) .east) .south) .west = z := by
  apply Prod.ext <;> simp only [move] <;> omega

/-- `S, E, N, W` closes (black anchor block, `BBBB` return). -/
theorem move_SENW (z : Point) :
    move (move (move (move z .south) .east) .north) .west = z := by
  apply Prod.ext <;> simp only [move] <;> omega

/-- `S, W, N, E` closes (the trap cycle). -/
theorem move_SWNE (z : Point) :
    move (move (move (move z .south) .west) .north) .east = z := by
  apply Prod.ext <;> simp only [move] <;> omega

/-! ## 2. The white anchor block at depth `p + 2q` (only `2q < p` is needed) -/

/-- **White read at the anchor, middle band.**  At level `M - p - q` heading west
with `2q < p` and window depth `p + 2q`: a white read is followed by three forced
white steps (`N, E, S`) through levels `M-p, M, M-q`, and the fourth step returns
to the anchor with the pose restored.

This is Round 32's `case2_white_block` with the hypothesis `3q < p` weakened to
`2q < p` (the only inequality its proof uses). -/
theorem gap_white_block {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (h2q : 2 * q < p)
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
  -- step 1: white, west -> north, level `M - p`
  obtain ⟨hp1, hd1⟩ := step_pose (d' := .north) hw (by rw [hdir]; rfl)
  have hl1 : lvl p q (wordPos w (n + 1)) = M - p := by
    rw [hp1, lvl_move_north, hlev]; omega
  -- step 2: black would go west, level `M - 2p < M - (p + 2q)`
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
    exact move_NESW _
  exact ⟨⟨hl1, hd1⟩, ⟨hl2, hd2⟩, ⟨hl3, hd3⟩, ⟨hl4, hd4, hpos4⟩⟩

/-! ## 3. The black anchor block: head, the `BBBB` return, the `BBwB` escape -/

/-- **Black read at the anchor: the first two steps.**  At the anchor with
`2q < p`, a black read is followed by a forced black step (`S` onto the floor
`M-p-2q`) and then a forced black step (`E` to level `M-2q`), because white on
the floor would leave the window below. -/
theorem gap_black_head {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (h2q : 2 * q < p)
    (hw : w n = true)
    (hdir : (wordTrace w n).2 = .west)
    (hlev : lvl p q (wordPos w n) = M - p - q)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m)) :
    (lvl p q (wordPos w (n + 1)) = M - p - 2 * q ∧
        (wordTrace w (n + 1)).2 = .south ∧
        wordPos w (n + 1) = move (wordPos w n) .south) ∧
      (lvl p q (wordPos w (n + 2)) = M - 2 * q ∧
        (wordTrace w (n + 2)).2 = .east ∧
        wordPos w (n + 2) = move (move (wordPos w n) .south) .east) := by
  -- step 1: black, west -> south, onto the floor `M - p - 2q`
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
  refine ⟨⟨hl1, hd1, hp1⟩, ⟨hl2, hd2, ?_⟩⟩
  rw [hp2, hp1]

/-- **Black read at the anchor: the 4-step block.**  At the anchor with
`2q < p < 3q` the first two black steps reach `(M-2q, E)`, and then the read
there is free:

* black gives the `BBBB` closed walk back to the anchor with the pose restored
  (levels `M-q`, `M-p-q`);
* white gives the `BBwB` escape to `(M-3q, S)` — the entry state of the trap.

This disjunction is the "anchor-refined" block: the obstruction at `H = a+2b` in
the middle band is 4 steps long, but only after admitting the escape as a
second, non-returning outcome. -/
theorem gap_black_block {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (hqp : q < p) (h2q : 2 * q < p) (h3q : p < 3 * q)
    (hw : w n = true)
    (hdir : (wordTrace w n).2 = .west)
    (hlev : lvl p q (wordPos w n) = M - p - q)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m)) :
    (lvl p q (wordPos w (n + 1)) = M - p - 2 * q ∧
        (wordTrace w (n + 1)).2 = .south) ∧
      (lvl p q (wordPos w (n + 2)) = M - 2 * q ∧
        (wordTrace w (n + 2)).2 = .east) ∧
      ((lvl p q (wordPos w (n + 3)) = M - q ∧
          lvl p q (wordPos w (n + 4)) = M - p - q ∧
          (wordTrace w (n + 4)).2 = .west ∧
          wordPos w (n + 4) = wordPos w n) ∨
        (lvl p q (wordPos w (n + 3)) = M - 3 * q ∧
          (wordTrace w (n + 3)).2 = .south)) := by
  obtain ⟨⟨hl1, hd1, hp1⟩, ⟨hl2, hd2, hp2⟩⟩ :=
    gap_black_head (p := p) (q := q) (M := M) (w := w) (n := n)
      hq h2q hw hdir hlev hmax hmin
  refine ⟨⟨hl1, hd1⟩, ⟨hl2, hd2⟩, ?_⟩
  by_cases hc : w (n + 2) = true
  · -- the `BBBB` return: black at `(M-2q, E)` goes north, then forced black west
    obtain ⟨hp3, hd3⟩ := step_pose (d' := .north) hc (by rw [hd2]; rfl)
    have hl3 : lvl p q (wordPos w (n + 3)) = M - q := by
      rw [hp3, lvl_move_north, hl2]; omega
    have hw3 : w (n + 3) = true :=
      black_of_white_out (p := p) (q := q) (H := p + 2 * q) (d' := .east)
        (by rw [hd3]; rfl) hmax hmin
        (by rw [lvl_move_east, hl3]; left; omega)
    obtain ⟨hp4, hd4⟩ := step_pose (d' := .west) hw3 (by rw [hd3]; rfl)
    have hl4 : lvl p q (wordPos w (n + 4)) = M - p - q := by
      rw [hp4, lvl_move_west, hl3]; omega
    have hpos4 : wordPos w (n + 4) = wordPos w n := by
      rw [hp4, hp3, hp2]
      exact move_SENW _
    exact Or.inl ⟨hl3, hl4, hd4, hpos4⟩
  · -- the `BBwB` escape: white at `(M-2q, E)` goes south to level `M-3q`
    have hc' : w (n + 2) = false := by
      cases h : w (n + 2)
      · rfl
      · exact absurd h hc
    obtain ⟨hp3, hd3⟩ := step_pose (d' := .south) hc' (by rw [hd2]; rfl)
    have hl3 : lvl p q (wordPos w (n + 3)) = M - 3 * q := by
      rw [hp3, lvl_move_south, hl2]; omega
    exact Or.inr ⟨hl3, hd3⟩

/-! ## 4. The trap: entry, the closed 4-cycle, closure -/

/-- **Entry into the trap.**  At level `M - 3q` heading south the white move would
leave the window below (`M - 3q - p < M - (p + 2q)`), so the read is forced black
and the next state is `(M - 3q + p, E)`. -/
theorem gap_tail_step {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (h3q : p < 3 * q)
    (hdir : (wordTrace w n).2 = .south)
    (hlev : lvl p q (wordPos w n) = M - 3 * q)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m)) :
    lvl p q (wordPos w (n + 1)) = M - 3 * q + p ∧
      (wordTrace w (n + 1)).2 = .east := by
  have hw : w n = true :=
    black_of_white_out (p := p) (q := q) (H := p + 2 * q) (d' := .west)
      (by rw [hdir]; rfl) hmax hmin
      (by rw [lvl_move_west, hlev]; right; omega)
  obtain ⟨hp1, hd1⟩ := step_pose (d' := .east) hw (by rw [hdir]; rfl)
  have hl1 : lvl p q (wordPos w (n + 1)) = M - 3 * q + p := by
    rw [hp1, lvl_move_east, hlev]
  exact ⟨hl1, hd1⟩

/-- **`C1 -> C2`.**  At level `M - 3q + p` heading east the black move (north,
level `M - 3q + p + q`) would exceed the top because `2q < p`, so the read is
forced white and the next state is `(M - 3q + p - q, S)`. -/
theorem gap_C1_step {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (h2q : 2 * q < p)
    (hdir : (wordTrace w n).2 = .east)
    (hlev : lvl p q (wordPos w n) = M - 3 * q + p)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m)) :
    lvl p q (wordPos w (n + 1)) = M - 3 * q + p - q ∧
      (wordTrace w (n + 1)).2 = .south ∧
      wordPos w (n + 1) = move (wordPos w n) .south := by
  have hw : w n = false :=
    white_of_black_out (p := p) (q := q) (H := p + 2 * q) (d' := .north)
      (by rw [hdir]; rfl) hmax hmin
      (by rw [lvl_move_north, hlev]; left; omega)
  obtain ⟨hp, hd⟩ := step_pose (d' := .south) hw (by rw [hdir]; rfl)
  have hl : lvl p q (wordPos w (n + 1)) = M - 3 * q + p - q := by
    rw [hp, lvl_move_south, hlev] <;> omega
  exact ⟨hl, hd, hp⟩

/-- **`C2 -> C3`.**  At level `M - 3q + p - q` heading south the black move (east,
level `M + 2p - 4q`) exceeds the top because `2q < p`, so the read is forced white
and the next state is `(M - 4q, W)`. -/
theorem gap_C2_step {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (h2q : 2 * q < p)
    (hdir : (wordTrace w n).2 = .south)
    (hlev : lvl p q (wordPos w n) = M - 3 * q + p - q)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m)) :
    lvl p q (wordPos w (n + 1)) = M - 4 * q ∧
      (wordTrace w (n + 1)).2 = .west ∧
      wordPos w (n + 1) = move (wordPos w n) .west := by
  have hw : w n = false :=
    white_of_black_out (p := p) (q := q) (H := p + 2 * q) (d' := .east)
      (by rw [hdir]; rfl) hmax hmin
      (by rw [lvl_move_east, hlev]; left; omega)
  obtain ⟨hp, hd⟩ := step_pose (d' := .west) hw (by rw [hdir]; rfl)
  have hl : lvl p q (wordPos w (n + 1)) = M - 4 * q := by
    rw [hp, lvl_move_west, hlev] <;> omega
  exact ⟨hl, hd, hp⟩

/-- **`C3 -> C4`.**  At level `M - 4q` heading west the black move (south, level
`M - 5q`) leaves the window below because `p < 3q`, so the read is forced white
and the next state is `(M - 3q, N)`.  This is the only step that uses `p < 3q`. -/
theorem gap_C3_step {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (h3q : p < 3 * q)
    (hdir : (wordTrace w n).2 = .west)
    (hlev : lvl p q (wordPos w n) = M - 4 * q)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m)) :
    lvl p q (wordPos w (n + 1)) = M - 3 * q ∧
      (wordTrace w (n + 1)).2 = .north ∧
      wordPos w (n + 1) = move (wordPos w n) .north := by
  have hw : w n = false :=
    white_of_black_out (p := p) (q := q) (H := p + 2 * q) (d' := .south)
      (by rw [hdir]; rfl) hmax hmin
      (by rw [lvl_move_south, hlev]; right; omega)
  obtain ⟨hp, hd⟩ := step_pose (d' := .north) hw (by rw [hdir]; rfl)
  have hl : lvl p q (wordPos w (n + 1)) = M - 3 * q := by
    rw [hp, lvl_move_north, hlev] <;> omega
  exact ⟨hl, hd, hp⟩

/-- **`C4 -> C1`.**  At level `M - 3q` heading north the black move (west, level
`M - 3q - p`) leaves the window below because `q > 0`, so the read is forced
white and the cycle closes at `(M - 3q + p, E)`. -/
theorem gap_C4_step {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q)
    (hdir : (wordTrace w n).2 = .north)
    (hlev : lvl p q (wordPos w n) = M - 3 * q)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m)) :
    lvl p q (wordPos w (n + 1)) = M - 3 * q + p ∧
      (wordTrace w (n + 1)).2 = .east ∧
      wordPos w (n + 1) = move (wordPos w n) .east := by
  have hw : w n = false :=
    white_of_black_out (p := p) (q := q) (H := p + 2 * q) (d' := .west)
      (by rw [hdir]; rfl) hmax hmin
      (by rw [lvl_move_west, hlev]; right; omega)
  obtain ⟨hp, hd⟩ := step_pose (d' := .east) hw (by rw [hdir]; rfl)
  have hl : lvl p q (wordPos w (n + 1)) = M - 3 * q + p := by
    rw [hp, lvl_move_east, hlev]
  exact ⟨hl, hd, hp⟩

/-- **The trap cycle.**  At level `M - 3q + p` heading east all four reads are
forced white (`S, W, N, E`) and the fourth step returns to the same state with
the pose restored.  Levels: `M - 3q`, `M - 4q`, `M - 3q + p`. -/
theorem gap_cycle {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (h2q : 2 * q < p) (h3q : p < 3 * q)
    (hdir : (wordTrace w n).2 = .east)
    (hlev : lvl p q (wordPos w n) = M - 3 * q + p)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m)) :
    (lvl p q (wordPos w (n + 1)) = M - 3 * q + p - q ∧
        (wordTrace w (n + 1)).2 = .south) ∧
      (lvl p q (wordPos w (n + 2)) = M - 4 * q ∧
        (wordTrace w (n + 2)).2 = .west) ∧
      (lvl p q (wordPos w (n + 3)) = M - 3 * q ∧
        (wordTrace w (n + 3)).2 = .north) ∧
      (lvl p q (wordPos w (n + 4)) = M - 3 * q + p ∧
        (wordTrace w (n + 4)).2 = .east ∧ wordPos w (n + 4) = wordPos w n) := by
  obtain ⟨hl1, hd1, hp1⟩ :=
    gap_C1_step (p := p) (q := q) (M := M) (w := w) (n := n) hq h2q hdir hlev hmax hmin
  obtain ⟨hl2, hd2, hp2⟩ :=
    gap_C2_step (p := p) (q := q) (M := M) (w := w) (n := n + 1) hq h2q hd1 hl1 hmax hmin
  obtain ⟨hl3, hd3, hp3⟩ :=
    gap_C3_step (p := p) (q := q) (M := M) (w := w) (n := n + 1 + 1) hq h3q hd2 hl2 hmax hmin
  obtain ⟨hl4, hd4, hp4⟩ :=
    gap_C4_step (p := p) (q := q) (M := M) (w := w) (n := n + 1 + 1 + 1) hq hd3 hl3 hmax hmin
  refine ⟨⟨hl1, hd1⟩, ⟨hl2, hd2⟩, ⟨hl3, hd3⟩, ⟨hl4, hd4, ?_⟩⟩
  rw [hp4, hp3, hp2, hp1]
  exact move_SWNE _

/-- **The trap is closed** under transitions of the trajectory.  This is the
formal content of "once the ant enters the trap it never leaves": each of the
five states has exactly one legal successor, and it lies again in the trap. -/
theorem gap_trap_succ {p q M : Int} {w : Nat → Bool} {n : Nat}
    (hq : 0 < q) (h2q : 2 * q < p) (h3q : p < 3 * q)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m))
    (h : gapTrap p q M (lvl p q (wordPos w n)) (wordTrace w n).2) :
    gapTrap p q M (lvl p q (wordPos w (n + 1))) (wordTrace w (n + 1)).2 := by
  rcases h with ⟨hl, hd⟩ | ⟨hl, hd⟩ | ⟨hl, hd⟩ | ⟨hl, hd⟩ | ⟨hl, hd⟩
  · -- `(M-3q, S)` -> `(M-3q+p, E)`
    obtain ⟨hl1, hd1⟩ := gap_tail_step (p := p) (q := q) (M := M) (w := w)
      (n := n) hq h3q hd hl hmax hmin
    exact Or.inr (Or.inl ⟨hl1, hd1⟩)
  · -- `(M-3q+p, E)` -> `(M-3q+p-q, S)`
    obtain ⟨hl1, hd1, -⟩ := gap_C1_step (p := p) (q := q) (M := M) (w := w)
      (n := n) hq h2q hd hl hmax hmin
    exact Or.inr (Or.inr (Or.inl ⟨hl1, hd1⟩))
  · -- `(M-3q+p-q, S)` -> `(M-4q, W)`
    obtain ⟨hl1, hd1, -⟩ := gap_C2_step (p := p) (q := q) (M := M) (w := w)
      (n := n) hq h2q hd hl hmax hmin
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl1, hd1⟩)))
  · -- `(M-4q, W)` -> `(M-3q, N)`
    obtain ⟨hl1, hd1, -⟩ := gap_C3_step (p := p) (q := q) (M := M) (w := w)
      (n := n) hq h3q hd hl hmax hmin
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hl1, hd1⟩)))
  · -- `(M-3q, N)` -> `(M-3q+p, E)`
    obtain ⟨hl1, hd1, -⟩ := gap_C4_step (p := p) (q := q) (M := M) (w := w)
      (n := n) hq hd hl hmax hmin
    exact Or.inr (Or.inl ⟨hl1, hd1⟩)

/-! ## 5. The anchor chain in the trap-free case -/

/-- **Anchor chain (trap-free case).**  Assume no phase `n0 + m` lies in the trap.
Then every 4-step block from `A = (M-p-q, W)` returns to `A` with the pose
restored (the `BBwB` escape is excluded by the trap hypothesis), and the three
intermediate phases of every block avoid the anchor level `M - p - q`. -/
theorem gap_chain {p q M : Int} {w : Nat → Bool} {n0 : Nat}
    (hq : 0 < q) (hqp : q < p) (h2q : 2 * q < p) (h3q : p < 3 * q)
    (hdir0 : (wordTrace w n0).2 = .west)
    (hlev0 : lvl p q (wordPos w n0) = M - p - q)
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (p + 2 * q) ≤ lvl p q (wordPos w m))
    (hnoT : ∀ m, ¬ gapTrap p q M (lvl p q (wordPos w (n0 + m)))
      (wordTrace w (n0 + m)).2) :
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
        · obtain ⟨-, -, hfin⟩ :=
            gap_black_block (p := p) (q := q) (M := M) (w := w) (n := n0 + 4 * k)
              hq hqp h2q h3q hc hd hl hmax hmin
          rcases hfin with ⟨-, hl4, hd4, hpos4⟩ | ⟨hl3, hd3⟩
          · exact ⟨hl4, hd4, by rw [hpos4]; exact hp⟩
          · exfalso
            have hesc : gapTrap p q M
                (lvl p q (wordPos w (n0 + (4 * k + 3))))
                (wordTrace w (n0 + (4 * k + 3))).2 := by
              rw [show n0 + (4 * k + 3) = (n0 + 4 * k) + 3 by omega]
              exact Or.inl ⟨hl3, hd3⟩
            exact hnoT (4 * k + 3) hesc
        · have hc' : w (n0 + 4 * k) = false := by
            cases h : w (n0 + 4 * k)
            · rfl
            · exact absurd h hc
          obtain ⟨-, -, -, hfin⟩ :=
            gap_white_block (p := p) (q := q) (M := M) (w := w) (n := n0 + 4 * k)
              hq h2q hc' hd hl hmax hmin
          exact ⟨hfin.1, hfin.2.1, by rw [hfin.2.2]; exact hp⟩
  refine ⟨main, ?_⟩
  intro k
  obtain ⟨hl, hd, -⟩ := main k
  by_cases hc : w (n0 + 4 * k) = true
  · obtain ⟨⟨hl1, -⟩, ⟨hl2, -⟩, hfin⟩ :=
      gap_black_block (p := p) (q := q) (M := M) (w := w) (n := n0 + 4 * k)
        hq hqp h2q h3q hc hd hl hmax hmin
    have hl3 : lvl p q (wordPos w ((n0 + 4 * k) + 3)) = M - q := by
      rcases hfin with ⟨hl3, -⟩ | ⟨hl3, hd3⟩
      · exact hl3
      · exfalso
        have hesc : gapTrap p q M
            (lvl p q (wordPos w (n0 + (4 * k + 3))))
            (wordTrace w (n0 + (4 * k + 3))).2 := by
          rw [show n0 + (4 * k + 3) = (n0 + 4 * k) + 3 by omega]
          exact Or.inl ⟨hl3, hd3⟩
        exact hnoT (4 * k + 3) hesc
    refine ⟨?_, ?_, ?_⟩
    · rw [show n0 + 4 * k + 1 = (n0 + 4 * k) + 1 by omega, hl1]; omega
    · rw [show n0 + 4 * k + 2 = (n0 + 4 * k) + 2 by omega, hl2]; omega
    · rw [show n0 + 4 * k + 3 = (n0 + 4 * k) + 3 by omega, hl3]; omega
  · have hc' : w (n0 + 4 * k) = false := by
      cases h : w (n0 + 4 * k)
      · rfl
      · exact absurd h hc
    obtain ⟨⟨hl1, -⟩, ⟨hl2, -⟩, ⟨hl3, -⟩, -⟩ :=
      gap_white_block (p := p) (q := q) (M := M) (w := w) (n := n0 + 4 * k)
        hq h2q hc' hd hl hmax hmin
    refine ⟨?_, ?_, ?_⟩
    · rw [show n0 + 4 * k + 1 = (n0 + 4 * k) + 1 by omega, hl1]; omega
    · rw [show n0 + 4 * k + 2 = (n0 + 4 * k) + 2 by omega, hl2]; omega
    · rw [show n0 + 4 * k + 3 = (n0 + 4 * k) + 3 by omega, hl3]; omega

/-! ## 6. The Case II middle-band depth bound -/

/-- **Middle band: depth `a + 2b` is impossible for `2b < a < 3b`.**  A trajectory
whose level stays in `[M - a - 2b, M]`, whose phase `n0` is at the top level
facing east, and whose drift over one period is `(b, -a)`, cannot exist.

The top-east phase reaches the anchor in two forced steps.  Then either the
anchor chain runs forever (all blocks return with zero displacement) or the
trajectory is swallowed by the trap, whose levels are all `< M`; the second
option is excluded by `P`-periodicity of the phase sequence, the first by the
`P mod 4` argument of Rounds 31/32. -/
theorem gap_no_depth_two_b_plus_a {a b : Int} {P : Nat} {w : Nat → Bool}
    {M : Int} {n0 : Nat}
    (hb : 0 < b) (hba : b < a) (h2 : 2 * b < a) (h3 : a < 3 * b)
    (hdP : (wordTrace w P).2 = .north)
    (hdrift : wordDrift P w = (b, -a))
    (hdir0 : (wordTrace (repeatWord P w) n0).2 = .east)
    (hlev0 : lvl a b (wordPos (repeatWord P w) n0) = M)
    (hmax : ∀ m, lvl a b (wordPos (repeatWord P w) m) ≤ M)
    (hmin : ∀ m, M - a - 2 * b ≤ lvl a b (wordPos (repeatWord P w) m)) :
    False := by
  -- `P > 0`: otherwise the drift would be the origin
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h0 | hpos
    · exfalso
      have hz : wordDrift P w = (0, 0) := by rw [h0]; rfl
      rw [hdrift] at hz
      have : b = 0 := by simpa using congrArg Prod.fst hz
      omega
    · exact hpos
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
  have hdirA : (wordTrace (repeatWord P w) (n0 + 2)).2 = .west :=
    congrArg Prod.snd e2
  have hposA : wordPos (repeatWord P w) (n0 + 2) =
      move (move (wordPos (repeatWord P w) n0) .south) .west :=
    congrArg Prod.fst e2
  have hlevA : lvl a b (wordPos (repeatWord P w) (n0 + 2)) = M - a - b := by
    rw [hposA, lvl_move_west, lvl_move_south, hlev0]
    omega
  have hminA : ∀ m, M - (a + 2 * b) ≤ lvl a b (wordPos (repeatWord P w) m) := by
    intro m
    have := hmin m
    omega
  by_cases hex : ∃ m : Nat,
      gapTrap a b M (lvl a b (wordPos (repeatWord P w) ((n0 + 2) + m)))
        (wordTrace (repeatWord P w) ((n0 + 2) + m)).2
  · -- the trajectory enters the trap and never leaves; periodicity then forces
    -- a trapped phase to sit at the top level `M`, which is impossible
    obtain ⟨m0, hm0⟩ := hex
    have hstay : ∀ j : Nat,
        gapTrap a b M (lvl a b (wordPos (repeatWord P w) ((n0 + 2) + m0 + j)))
          (wordTrace (repeatWord P w) ((n0 + 2) + m0 + j)).2 := by
      intro j
      induction j with
      | zero => simpa using hm0
      | succ j ih =>
        have e : (n0 + 2) + m0 + (j + 1) = ((n0 + 2) + m0 + j) + 1 := by omega
        rw [e]
        exact gap_trap_succ (p := a) (q := b) (M := M) (w := repeatWord P w)
          hb h2 h3 hmax hminA ih
    -- a trapped phase congruent to `n0` mod `P`
    have hbig : (n0 + 2) + m0 ≤ n0 + ((n0 + 2) + m0) * P := by
      have h1 : ((n0 + 2) + m0) * 1 ≤ ((n0 + 2) + m0) * P :=
        Nat.mul_le_mul_left _ hP
      omega
    have hstep : (n0 + 2) + m0 + (n0 + ((n0 + 2) + m0) * P - ((n0 + 2) + m0)) =
        n0 + ((n0 + 2) + m0) * P := by omega
    have hT := hstay (n0 + ((n0 + 2) + m0) * P - ((n0 + 2) + m0))
    rw [hstep] at hT
    have hlvlv : lvl a b (b, -a) = 0 := by
      simp only [lvl]
      rw [Int.mul_neg, Int.mul_comm b a]
      omega
    have hlvlvw : lvl a b (wordDrift P w) = 0 := by rw [hdrift]; exact hlvlv
    have hmod : (n0 + ((n0 + 2) + m0) * P) % P = n0 % P := by
      rw [Nat.mul_comm ((n0 + 2) + m0) P]
      exact Nat.add_mul_mod_self_left n0 P ((n0 + 2) + m0)
    have hlvlbig : lvl a b (wordPos (repeatWord P w) (n0 + ((n0 + 2) + m0) * P)) =
        M := by
      rw [lvl_repeatWord_mod (p := a) (q := b) hdP hlvlvw, hmod,
        ← lvl_repeatWord_mod (p := a) (q := b) hdP hlvlvw n0, hlev0]
    have hlt := gapTrap_level_lt (p := a) (q := b) (M := M) hb h3 hT
    omega
  · -- trap-free: the anchor chain plus the `P mod 4` argument
    have hnoT : ∀ m, ¬ gapTrap a b M
        (lvl a b (wordPos (repeatWord P w) ((n0 + 2) + m)))
        (wordTrace (repeatWord P w) ((n0 + 2) + m)).2 := by
      intro m hh
      exact hex ⟨m, hh⟩
    obtain ⟨hmain, hmid⟩ :=
      gap_chain (p := a) (q := b) (M := M) (w := repeatWord P w) (n0 := n0 + 2)
        hb hba h2 h3 hdirA hlevA hmax hminA hnoT
    have hlvlv : lvl a b (b, -a) = 0 := by
      simp only [lvl]
      rw [Int.mul_neg, Int.mul_comm b a]
      omega
    have hper : wordPos (repeatWord P w) ((n0 + 2) + P) =
        addPoint (b, -a) (wordPos (repeatWord P w) (n0 + 2)) := by
      have := congrArg Prod.fst
        (repeatWord_trace_period (P := P) (w := w) hdP (n0 + 2))
      rw [hdrift] at this
      exact this
    have hlvlper : lvl a b (wordPos (repeatWord P w) ((n0 + 2) + P)) = M - a - b := by
      rw [hper, lvl_addPoint, hlvlv, hlevA]
      simp
    obtain ⟨K, hPK⟩ : ∃ K, P = 4 * K + P % 4 := ⟨P / 4, by omega⟩
    have hr4 : P % 4 < 4 := Nat.mod_lt _ (by decide)
    have hcases : P % 4 = 0 ∨ P % 4 = 1 ∨ P % 4 = 2 ∨ P % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2c | h3c
    · -- `P = 4K`: the period ends back at the anchor, so the drift vanishes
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

/-- **Middle-band depth bound.**  For `0 < b < a` with `2b < a < 3b`, every
`ConsistentWord` of drift `(b,-a)` whose level window has top `M` and depth `H`
satisfies `a + 2b + 1 <= H`.  (Round 30 gives `a + 2b <= H` in Case II; this
file excludes `H = a + 2b` for the middle band, Round 32 does the same for
`3b < a`.) -/
theorem oblique_drift_level_gap_caseIImid {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (hba : b < a) (h2 : 2 * b < a) (h3 : a < 3 * b)
    (h : ConsistentWord P w)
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
    exact gap_no_depth_two_b_plus_a (a := a) (b := b) (P := P) (w := w) (M := M)
      (n0 := n0) hb hba h2 h3 h.1 hdrift hdir0 hlev0 hmax hmin2
  · omega

/-! ## 7. The unified statement: `2b < a` except the boundary `a = 3b` -/

/-- **Case II depth bound for the whole range `2b < a`, except `a = 3b`.**
`3b < a` is Round 32's `oblique_drift_level_gap_caseII`, `2b < a < 3b` is this
file.  The excluded boundary `a = 3b` is not a gap in the proof but a genuine
exception: there `H = a + 2b` is attainable (`r33_out_boundary.txt`: the closed
walk `wwBBwB` has displacement `(1,-3)`, i.e. the drift direction). -/
theorem oblique_drift_level_gap_caseII_all {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (hba : b < a) (h2 : 2 * b < a) (hne : a ≠ 3 * b)
    (h : ConsistentWord P w)
    (hdrift : wordDrift P w = (b, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a b (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a b (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a b (wordPos (repeatWord P w) m)) :
    a + 2 * b + 1 ≤ H := by
  by_cases h3 : 3 * b < a
  · exact Structural32.oblique_drift_level_gap_caseII (a := a) (b := b) (P := P)
      (w := w) hb hba h3 h hdrift hMex hmaxP hH
  · exact oblique_drift_level_gap_caseIImid (a := a) (b := b) (P := P) (w := w)
      hb hba h2 (by omega) h hdrift hMex hmaxP hH

/-! ## 8. Instances and the depth-free (spread) form -/

/-- Instance `(2,-5)` (`a = 5`, `b = 2`, `2b = 4 < 5 < 6 = 3b`): depth at least
`a + 2b + 1 = 10`.  Round 30 gave `9`. -/
theorem two_five_depth_ten {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (2, -5))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 5 2 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 5 2 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 5 2 (wordPos (repeatWord P w) m)) :
    10 ≤ H := by
  have hmain := oblique_drift_level_gap_caseIImid (a := 5) (b := 2) (P := P) (w := w)
    (by decide) (by decide) (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- Instance `(3,-7)` (`a = 7`, `b = 3`, `2b = 6 < 7 < 9 = 3b`): depth at least
`a + 2b + 1 = 14`. -/
theorem three_seven_depth_fourteen {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -7))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 7 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 7 3 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 7 3 (wordPos (repeatWord P w) m)) :
    14 ≤ H := by
  have hmain := oblique_drift_level_gap_caseIImid (a := 7) (b := 3) (P := P) (w := w)
    (by decide) (by decide) (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- Instance `(3,-8)` (`a = 8`, `b = 3`, `2b = 6 < 8 < 9 = 3b`): depth at least
`a + 2b + 1 = 15`.  Round 30 gave `14`. -/
theorem three_eight_depth_fifteen {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -8))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 8 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 8 3 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 8 3 (wordPos (repeatWord P w) m)) :
    15 ≤ H := by
  have hmain := oblique_drift_level_gap_caseIImid (a := 8) (b := 3) (P := P) (w := w)
    (by decide) (by decide) (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- Instance `(4,-9)` (`a = 9`, `b = 4`, `2b = 8 < 9 < 12 = 3b`): depth at least
`a + 2b + 1 = 18`. -/
theorem four_nine_depth_eighteen {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (4, -9))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 9 4 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 9 4 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 9 4 (wordPos (repeatWord P w) m)) :
    18 ≤ H := by
  have hmain := oblique_drift_level_gap_caseIImid (a := 9) (b := 4) (P := P) (w := w)
    (by decide) (by decide) (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- Instance `(4,-11)` (`a = 11`, `b = 4`, `2b = 8 < 11 < 12 = 3b`): depth at
least `a + 2b + 1 = 20`. -/
theorem four_eleven_depth_twenty {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (4, -11))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 11 4 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 11 4 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 11 4 (wordPos (repeatWord P w) m)) :
    20 ≤ H := by
  have hmain := oblique_drift_level_gap_caseIImid (a := 11) (b := 4) (P := P) (w := w)
    (by decide) (by decide) (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- **Depth-free (spread) form of the middle-band bound.**  A `ConsistentWord`
with oblique drift `(b, -a)` and `2b < a < 3b` has two phases of one period whose
levels differ by at least `a + 2b + 1`.  No depth parameter appears. -/
theorem oblique_drift_spread_caseIImid {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (hba : b < a) (h2 : 2 * b < a) (h3 : a < 3 * b)
    (h : ConsistentWord P w)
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
  have hgap := oblique_drift_level_gap_caseIImid (a := a) (b := b) (P := P) (w := w)
    hb hba h2 h3 h hdrift hMex hmaxP hH
  exact ⟨i, j, hiP, hjP, hgap⟩

/-- Spread instance `(2,-5)`: level spread at least `10` inside one period. -/
theorem two_five_level_spread {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (2, -5)) :
    ∃ i j : Nat, i < P ∧ j < P ∧
      10 ≤ lvl 5 2 (wordPos w i) - lvl 5 2 (wordPos w j) := by
  obtain ⟨i, j, hi, hj, hgap⟩ :=
    oblique_drift_spread_caseIImid (a := 5) (b := 2) (by decide) (by decide)
      (by decide) (by decide) (P := P) (w := w) h hdrift
  exact ⟨i, j, hi, hj, by omega⟩

/-- Spread instance `(3,-8)`: level spread at least `15` inside one period. -/
theorem three_eight_level_spread {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -8)) :
    ∃ i j : Nat, i < P ∧ j < P ∧
      15 ≤ lvl 8 3 (wordPos w i) - lvl 8 3 (wordPos w j) := by
  obtain ⟨i, j, hi, hj, hgap⟩ :=
    oblique_drift_spread_caseIImid (a := 8) (b := 3) (by decide) (by decide)
      (by decide) (by decide) (P := P) (w := w) h hdrift
  exact ⟨i, j, hi, hj, by omega⟩

end Structural33Gap
end LangtonsAnt
