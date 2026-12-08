/-
  Round70Escape.lean -- Front C, Round 70 (track C kernel contribution).

  Two obligations from Round 69's handoff are closed here.

  ## (1) The forever-confined theta corollary

  `Round69Confined.mult_le_two_of_theta_confined` needs the confinement horizon
  `N + 2`, because the escape forced by a third chord traversal lands two steps
  past the window that `mult s N` counts.  Round 69's header claims that the
  *forever* form `∀ t, Theta … (run s t).pos` is stronger still and forces
  `mult = 0`, "recorded at the end of the file" -- but that theorem was never
  written.  It is proved here.

  The mechanism is exactly the one Round 69 names: under forever confinement the
  **escape disjunct** `¬ Theta … q` of every degree/chain hypothesis of the
  Round-67 frame is unreachable, because every used edge has both of its
  endpoints on the trajectory (`usedEdge_mem_frame`), hence inside `Theta`.
  Stripping the disjuncts turns the Round-67 escape frame into the *pure* theta
  frame of `Round66.theta_frame_no_alpha`, which already proves that the chord
  arc is never traversed.  Composing with `mult_zero_of_no_occ` gives
  `mult s N (u,v) = 0`.

  Consequence, recorded honestly: on a forever-confined theta the bound is not
  `2` but `0`; the genuinely new content of Round 69 is the *bounded* horizon
  `N + 2`, and Round 70's theorem here is the reason that horizon cannot be
  lowered to `N` by an appeal to confinement alone.

  ## (2) Straight cells eject the ant

  `Round69NonTheta.no_straight_passage` says a confined run cannot cross a
  *straight* degree-two frame cell: the ant always turns, so its exit axis is
  perpendicular to its heading, while "straight on" lies on the heading's axis.
  Round 69 left this as the *explanation* of its numerics (frames with straight
  cells eject the ant within two steps) but proved only the local `¬ T` form,
  guarded by an (unused) forever-confinement hypothesis, and never composed it
  with the frame predicates.

  Round 70 composes it:

  * `straight_passage_leaves` : the `Round69` statement with the unused
    confinement hypothesis dropped, so it can be iterated;
  * `straight_passage_leaves_rev` : the mirror direction (entering the middle
    cell from `w (k+2)`), which `no_straight_passage` does not state;
  * `straight_cell_visit_leaves` : **every** visit of a straight degree-two
    cell at a time `t ≥ 1` ejects the ant one step later -- because the two
    frame neighbours of the middle cell are the two ends of the straight triple,
    the ant arrived from one of them, and the exit towards the other is a
    straight passage;
  * `no_confined_straight_crossing`, `no_confined_straight_visit` : hence a
    `ChainFrame` containing a straight degree-two cell admits **no**
    forever-confined run that traverses into that cell (in either direction),
    and in fact a forever-confined run is never on the straight cell after
    time `0`;
  * `straight_crossing_escapes_forever`, `straight_visit_escapes_forever` :
    the multi-step escape ladder -- under Round 67's one-way door the ant is
    outside the frame at **every** later time, not merely once;
  * `fig8_*` / `dumbbell_*` : the statement for the two non-theta rank-2
    2-cores of `Round69NonTheta` (the figure-8 cycles, and the dumbbell bridge
    and cycles -- the generic theorem covers every arm, the instances record
    the intended frames).

  The honest limitation (also stated at the end): these theorems are
  **conditional on the run actually traversing into the straight cell**.  A
  confined run may simply avoid a straight arm of a figure-8 forever (it can
  live on the other cycle), so "a straight cell kills every confined run on the
  frame" is *not* a consequence of the local geometry -- closing that needs the
  global "the run cannot stay on the straight-free part forever" argument
  (`R2'` of Round 69).

  Numeric validation (`r70_escape_probe.py`, log `r70_escape_probe.log`):
  658 168 runs (exhaustive over colourings on the 11- and 12-cell frames,
  sampled on the 14- and 15-cell ones) on pure rings (4x4, 3x5, 4x5), a
  dumbbell and a figure-8: 5 544 721 straight-cell visits and 3 099 798 straight
  crossings inside confined prefixes, with **0** violations of the two local
  predictions.  The same probe counts the `t = 0` exceptions (16 384 per ring
  frame), which is why `no_confined_straight_visit` is indexed by `1 ≤ t`: at
  `t = 0` the ant may stand on the straight cell and walk away from it without
  crossing, so no escape is forced.

  ## Trust base

  Imports `Round69Confined` (which imports `Round67`, `Round68Chord`) and
  `Round69NonTheta`.  Pure kernel: no `sorry`, no `axiom`, no `native_decide`,
  no Mathlib.  Axiom audit: `r70_escape_axioms.lean`, log
  `r70_escape_axioms.log`.
-/
import Round69Confined
import Round69NonTheta

namespace LangtonsAnt.Round70

open LangtonsAnt
open LangtonsAnt.Round67
open LangtonsAnt.Round69
open LangtonsAnt.Round68 (no_reverse move_inj turn_horizontal_ne moveDir pos_succ_moveDir
  dir_succ_moveDir)

/-! ## 0. Vocabulary

`Round63.usedEdge` (the relation occurring in the Round-66/67/69 theta frame) is
taken as canonical.  `Round68.usedEdge` is the same definition
(`Round69.usedEdge_r68_r63` is `Iff.rfl`); the two local lemmas below are proved
for the canonical one so that the later statements do not have to cross the
bridge. -/

/-- The undirected edge set of the trajectory (the Round-63 declaration, i.e. the
one used by the Round-66/67/69 theta frame). -/
abbrev usedEdge (s : State) (x y : Point) : Prop := LangtonsAnt.Round63.usedEdge s x y

/-- Every step of the trajectory is a used edge. -/
theorem usedEdge_step (s : State) (n : Nat) :
    usedEdge s ((run s n).pos) ((run s (n + 1)).pos) :=
  LangtonsAnt.Round63.trajectory_usedEdge s n

/-- `usedEdge` is symmetric. -/
theorem usedEdge_symm {s : State} {x y : Point} (h : usedEdge s x y) :
    usedEdge s y x :=
  LangtonsAnt.Round63.usedEdge_symm s x y h

/-- A used edge joins two adjacent grid cells. -/
theorem usedEdge_adjacent {s : State} {x y : Point} (h : usedEdge s x y) : Adj x y := by
  rcases h with ⟨n, hx, hy⟩ | ⟨n, hy, hx⟩
  · rw [hx, hy]
    exact adj_step s n
  · rw [hx, hy]
    exact adj_symm (adj_step s n)

/-- **Both endpoints of a used edge lie in any forever-confined frame.**  This is
the step that kills the escape disjuncts: `usedEdge` only relates cells at which
the ant actually stands, and `hT` puts every such cell in `T`. -/
theorem usedEdge_mem_frame {s : State} {T : Point → Prop}
    (hT : ∀ t, T (run s t).pos) {x y : Point} (h : usedEdge s x y) : T x ∧ T y := by
  rcases h with ⟨n, hx, hy⟩ | ⟨n, hy, hx⟩
  · subst hx; subst hy
    exact ⟨hT n, hT (n + 1)⟩
  · subst hx; subst hy
    exact ⟨hT (n + 1), hT n⟩

/-! ## 1. The forever-confined theta corollary

The Round-67 escape frame (`hdeg_*`, `hchain_*` each ending in `¬ Theta … q`) is
reduced to the pure Round-66 frame by the two stripping lemmas below.  Nothing
else changes, so `Round66.theta_frame_no_alpha` applies verbatim. -/

/-- Strip the escape disjunct from a three-way degree hypothesis
(`q = a ∨ q = b ∨ q = c ∨ ¬ T q`). -/
theorem strip_escape3 {s : State} {T : Point → Prop} (hT : ∀ t, T (run s t).pos)
    {p : Point} {A B C : Point → Prop}
    (h : ∀ q, usedEdge s p q → A q ∨ B q ∨ C q ∨ ¬ T q) :
    ∀ q, usedEdge s p q → A q ∨ B q ∨ C q := by
  intro q hq
  rcases h q hq with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd (usedEdge_mem_frame hT hq).2 h

/-- Strip the escape disjunct from a two-way chain hypothesis
(`q = w (j-1) ∨ q = w (j+1) ∨ ¬ T q`). -/
theorem strip_escape2 {s : State} {T : Point → Prop} (hT : ∀ t, T (run s t).pos)
    {p : Point} {A B : Point → Prop}
    (h : ∀ q, usedEdge s p q → A q ∨ B q ∨ ¬ T q) :
    ∀ q, usedEdge s p q → A q ∨ B q := by
  intro q hq
  rcases h q hq with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (usedEdge_mem_frame hT hq).2 h

/-- **Forever confinement kills the chord arc.**  Under the *full* Round-67
escape frame but with `Theta`-confinement at every time, the chord `(u,v)` is
never traversed -- the escape disjunct of every degree hypothesis is
unreachable, so the frame collapses to the pure theta frame of
`Round66.theta_frame_no_alpha`. -/
theorem theta_arc_never_of_theta_forever_confined (s : State) {u v : Point}
    {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = v) (h1u : w1 (L1 + 1) = u)
    (h20 : w2 0 = v) (h2u : w2 (L2 + 1) = u)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hdisj1 : ∀ j, j ≤ L1 + 1 → w1 j ≠ w2 1)
    (hdeg_u : ∀ q, usedEdge s u q →
      q = v ∨ q = w1 L1 ∨ q = w2 L2 ∨ ¬ Theta w1 w2 L1 L2 q)
    (hdeg_v : ∀ q, usedEdge s v q →
      q = u ∨ q = w1 1 ∨ q = w2 1 ∨ ¬ Theta w1 w2 L1 L2 q)
    (hchain1 : ∀ j, 1 ≤ j → j ≤ L1 → ∀ q, usedEdge s (w1 j) q →
      q = w1 (j - 1) ∨ q = w1 (j + 1) ∨ ¬ Theta w1 w2 L1 L2 q)
    (hchain2 : ∀ j, 1 ≤ j → j ≤ L2 → ∀ q, usedEdge s (w2 j) q →
      q = w2 (j - 1) ∨ q = w2 (j + 1) ∨ ¬ Theta w1 w2 L1 L2 q)
    (hconf : ∀ t, Theta w1 w2 L1 L2 (run s t).pos) :
    ∀ n, arcAt s n ≠ (u, v) :=
  fun n => LangtonsAnt.Round66.theta_frame_no_alpha s h10 h1u h20 h2u hL1 hL2
    (strip_escape3 hconf (A := fun q => q = v) (B := fun q => q = w1 L1)
      (C := fun q => q = w2 L2) hdeg_u)
    (strip_escape3 hconf (A := fun q => q = u) (B := fun q => q = w1 1)
      (C := fun q => q = w2 1) hdeg_v)
    (fun j hj hjL => strip_escape2 hconf (A := fun q => q = w1 (j - 1))
      (B := fun q => q = w1 (j + 1)) (hchain1 j hj hjL))
    (fun j hj hjL => strip_escape2 hconf (A := fun q => q = w2 (j - 1))
      (B := fun q => q = w2 (j + 1)) (hchain2 j hj hjL))
    hinj1 hinj2 hdisj2 hdisj1 n

/-- **The forever-confined theta pays `mult = 0`.**

Same frame as `Round69Confined.mult_le_two_of_theta_confined`, but the
confinement is unconditional in time instead of bounded by `N + 2`.  The
conclusion is therefore not `mult ≤ 2` but `mult = 0`: Round 69's own bound is
attained only at the *bounded* horizon, where the forced escape step is allowed
to lie outside the window `[0, N)`. -/
theorem mult_eq_zero_of_theta_forever_confined (s : State) (N : Nat) {u v : Point}
    {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = v) (h1u : w1 (L1 + 1) = u)
    (h20 : w2 0 = v) (h2u : w2 (L2 + 1) = u)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hdisj1 : ∀ j, j ≤ L1 + 1 → w1 j ≠ w2 1)
    (hdeg_u : ∀ q, usedEdge s u q →
      q = v ∨ q = w1 L1 ∨ q = w2 L2 ∨ ¬ Theta w1 w2 L1 L2 q)
    (hdeg_v : ∀ q, usedEdge s v q →
      q = u ∨ q = w1 1 ∨ q = w2 1 ∨ ¬ Theta w1 w2 L1 L2 q)
    (hchain1 : ∀ j, 1 ≤ j → j ≤ L1 → ∀ q, usedEdge s (w1 j) q →
      q = w1 (j - 1) ∨ q = w1 (j + 1) ∨ ¬ Theta w1 w2 L1 L2 q)
    (hchain2 : ∀ j, 1 ≤ j → j ≤ L2 → ∀ q, usedEdge s (w2 j) q →
      q = w2 (j - 1) ∨ q = w2 (j + 1) ∨ ¬ Theta w1 w2 L1 L2 q)
    (hconf : ∀ t, Theta w1 w2 L1 L2 (run s t).pos) :
    LangtonsAnt.Round62.mult s N (u, v) = 0 :=
  mult_zero_of_no_occ (s := s) (N := N) (α := (u, v))
    (fun n _ => theta_arc_never_of_theta_forever_confined s h10 h1u h20 h2u hL1 hL2
      hinj1 hinj2 hdisj2 hdisj1 hdeg_u hdeg_v hchain1 hchain2 hconf n)

/-- Render of the same fact in the bound form used by Rounds 67/69 (so that the
forever-confined case can be cited without unfolding `mult = 0`). -/
theorem mult_le_two_of_theta_forever_confined (s : State) (N : Nat) {u v : Point}
    {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = v) (h1u : w1 (L1 + 1) = u)
    (h20 : w2 0 = v) (h2u : w2 (L2 + 1) = u)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hdisj1 : ∀ j, j ≤ L1 + 1 → w1 j ≠ w2 1)
    (hdeg_u : ∀ q, usedEdge s u q →
      q = v ∨ q = w1 L1 ∨ q = w2 L2 ∨ ¬ Theta w1 w2 L1 L2 q)
    (hdeg_v : ∀ q, usedEdge s v q →
      q = u ∨ q = w1 1 ∨ q = w2 1 ∨ ¬ Theta w1 w2 L1 L2 q)
    (hchain1 : ∀ j, 1 ≤ j → j ≤ L1 → ∀ q, usedEdge s (w1 j) q →
      q = w1 (j - 1) ∨ q = w1 (j + 1) ∨ ¬ Theta w1 w2 L1 L2 q)
    (hchain2 : ∀ j, 1 ≤ j → j ≤ L2 → ∀ q, usedEdge s (w2 j) q →
      q = w2 (j - 1) ∨ q = w2 (j + 1) ∨ ¬ Theta w1 w2 L1 L2 q)
    (hconf : ∀ t, Theta w1 w2 L1 L2 (run s t).pos) :
    LangtonsAnt.Round62.mult s N (u, v) ≤ 2 := by
  have h0 := mult_eq_zero_of_theta_forever_confined s N h10 h1u h20 h2u hL1 hL2
    hinj1 hinj2 hdisj2 hdisj1 hdeg_u hdeg_v hchain1 hchain2 hconf
  omega

/-! ## 2. The opposite direction and straight triples -/

/-- The opposite compass direction. -/
def rev : Direction → Direction
  | .north => .south
  | .south => .north
  | .east => .west
  | .west => .east

theorem rev_rev (d : Direction) : rev (rev d) = d := by
  cases d <;> rfl

/-- Reversing the direction does not change the axis. -/
theorem rev_horizontal (d : Direction) : (rev d).horizontal = d.horizontal := by
  cases d <;> rfl

/-- Two steps in opposite compass directions cancel. -/
theorem move_rev (p : Point) (d : Direction) : move (move p d) (rev d) = p := by
  obtain ⟨x, y⟩ := p
  cases d <;> simp [move, rev] <;> omega

/-- **A straight triple.**  Three consecutive chain cells `w k`, `w (k+1)`,
`w (k+2)` are straight when the two steps into them are taken in the *same*
compass direction, i.e. the two frame neighbours of the middle cell are
collinear.  This is the geometric hypothesis `Round69NonTheta.no_straight_passage`
consumes as its two `move` equations. -/
def Straight (w : Nat → Point) (k : Nat) : Prop :=
  ∃ d : Direction, move (w k) d = w (k + 1) ∧ move (w (k + 1)) d = w (k + 2)

/-- The same triple read in the opposite compass direction (from `w (k+2)`
towards `w k`). -/
theorem straight_rev {w : Nat → Point} {k : Nat} (h : Straight w k) :
    ∃ e : Direction, move (w (k + 2)) e = w (k + 1) ∧ move (w (k + 1)) e = w k := by
  obtain ⟨d, h1, h2⟩ := h
  refine ⟨rev d, ?_, ?_⟩
  · have hh := move_rev (w (k + 1)) d
    rwa [h2] at hh
  · have hh := move_rev (w k) d
    rwa [h1] at hh

/-! ## 3. Crossing a straight degree-two cell leaves the frame -/

/-- **Round-69 form, recovered verbatim.**  `LangtonsAnt.Round69.no_straight_passage`
is the forever-confined special case of `straight_passage_leaves` below; this
declaration records that Round 70 only *drops* the unused confinement hypothesis
and does not weaken the Round-69 statement. -/
theorem straight_passage_leaves_of_round69 (s : State) {T : Point → Prop}
    {w : Nat → Point} {L k t : Nat} (hfr : ChainFrame T w L) (hk : 1 ≤ k)
    (hkL : k + 1 < L) (hT : ∀ u, T (run s u).pos) {d : Direction}
    (hd₁ : move (w k) d = w (k + 1)) (hd₂ : move (w (k + 1)) d = w (k + 2))
    (hpos : (run s t).pos = w k) (hpos1 : (run s (t + 1)).pos = w (k + 1)) :
    ¬ T ((run s (t + 2)).pos) :=
  no_straight_passage hfr hk hkL hT hd₁ hd₂ hpos hpos1

/-- **Forward passage through a straight degree-two cell leaves the frame.**

The ant enters the middle cell `w (k+1)` from `w k`; `ChainFrame` leaves only
`w k` and `w (k+2)` as frame exits, the first is a reversal (`no_reverse`), and
the second is straight on, which the rule forbids because the exit axis must be
perpendicular to the heading (`turn_horizontal_ne`).  Same proof as
`LangtonsAnt.Round69.no_straight_passage`, with the unused confinement
hypothesis removed so that the statement can be iterated under a one-way door. -/
theorem straight_passage_leaves (s : State) {T : Point → Prop} {w : Nat → Point}
    {L k t : Nat} (hfr : ChainFrame T w L) (hk : 1 ≤ k) (hkL : k + 1 < L)
    {d : Direction} (hd₁ : move (w k) d = w (k + 1))
    (hd₂ : move (w (k + 1)) d = w (k + 2))
    (hpos : (run s t).pos = w k) (hpos1 : (run s (t + 1)).pos = w (k + 1)) :
    ¬ T ((run s (t + 2)).pos) := by
  intro hT2
  have hedge : usedEdge s (w (k + 1)) ((run s (t + 2)).pos) := by
    have h := usedEdge_step s (t + 1)
    rw [hpos1] at h
    exact h
  rcases hfr (k + 1) (by omega) hkL _ hT2 (usedEdge_adjacent hedge) with h | h
  · refine no_reverse s t ?_
    rw [h, show k + 1 - 1 = k by omega, hpos]
  · have hmv : move (w (k + 1)) (moveDir s (t + 1)) = w (k + 2) := by
      have h1 : move (w (k + 1)) (moveDir s (t + 1)) = (run s (t + 2)).pos :=
        (congrArg (fun z => move z (moveDir s (t + 1))) hpos1.symm).trans
          (pos_succ_moveDir s (t + 1)).symm
      rw [h1, h, show k + 1 + 1 = k + 2 by omega]
    have hexit : moveDir s (t + 1) = d := move_inj _ (hmv.trans hd₂.symm)
    have hdir : moveDir s t = d := by
      have hstep : move ((run s t).pos) (moveDir s t) = move (w k) d :=
        (pos_succ_moveDir s t).symm.trans (hpos1.trans hd₁.symm)
      rw [← hpos] at hstep
      exact move_inj _ hstep
    have hhead : (run s (t + 1)).dir = d := (dir_succ_moveDir s t).trans hdir
    have hperp : (moveDir s (t + 1)).horizontal ≠ d.horizontal := by
      have h2 := turn_horizontal_ne ((run s (t + 1)).board ((run s (t + 1)).pos))
        ((run s (t + 1)).dir)
      rw [hhead] at h2
      unfold moveDir
      rw [hhead]
      exact h2
    rw [hexit] at hperp
    exact hperp rfl

/-- **Reverse passage through a straight degree-two cell leaves the frame.**

The mirror image: the ant enters the middle cell `w (k+1)` from `w (k+2)`.  The
exit towards `w (k+2)` is a reversal, and the exit towards `w k` is straight on.
`Round69NonTheta.no_straight_passage` does not cover this orientation (its
`w k -> w (k+1) -> w (k+2)` pattern is one-way), so it is proved here. -/
theorem straight_passage_leaves_rev (s : State) {T : Point → Prop} {w : Nat → Point}
    {L k t : Nat} (hfr : ChainFrame T w L) (hk : 1 ≤ k) (hkL : k + 1 < L)
    {e : Direction} (he₁ : move (w (k + 2)) e = w (k + 1))
    (he₂ : move (w (k + 1)) e = w k)
    (hpos : (run s t).pos = w (k + 2)) (hpos1 : (run s (t + 1)).pos = w (k + 1)) :
    ¬ T ((run s (t + 2)).pos) := by
  intro hT2
  have hedge : usedEdge s (w (k + 1)) ((run s (t + 2)).pos) := by
    have h := usedEdge_step s (t + 1)
    rw [hpos1] at h
    exact h
  rcases hfr (k + 1) (by omega) hkL _ hT2 (usedEdge_adjacent hedge) with h | h
  · have hmv : move (w (k + 1)) (moveDir s (t + 1)) = w k := by
      have h1 : move (w (k + 1)) (moveDir s (t + 1)) = (run s (t + 2)).pos :=
        (congrArg (fun z => move z (moveDir s (t + 1))) hpos1.symm).trans
          (pos_succ_moveDir s (t + 1)).symm
      rw [h1, h, show k + 1 - 1 = k by omega]
    have hexit : moveDir s (t + 1) = e := move_inj _ (hmv.trans he₂.symm)
    have hdir : moveDir s t = e := by
      have hstep : move ((run s t).pos) (moveDir s t) = move (w (k + 2)) e :=
        (pos_succ_moveDir s t).symm.trans (hpos1.trans he₁.symm)
      rw [← hpos] at hstep
      exact move_inj _ hstep
    have hhead : (run s (t + 1)).dir = e := (dir_succ_moveDir s t).trans hdir
    have hperp : (moveDir s (t + 1)).horizontal ≠ e.horizontal := by
      have h2 := turn_horizontal_ne ((run s (t + 1)).board ((run s (t + 1)).pos))
        ((run s (t + 1)).dir)
      rw [hhead] at h2
      unfold moveDir
      rw [hhead]
      exact h2
    rw [hexit] at hperp
    exact hperp rfl
  · refine no_reverse s t ?_
    rw [h, show k + 1 + 1 = k + 2 by omega, hpos]

/-! ## 4. A confined run cannot cross a straight cell -/

/-- **Forward version, in the Round-69 shape.**  A forever-confined run cannot
step `w k -> w (k+1)` inside a straight triple.  (This is
`no_straight_passage` composed with confinement at the escaping time.) -/
theorem no_confined_straight_passage (s : State) {T : Point → Prop} {w : Nat → Point}
    {L k t : Nat} (hfr : ChainFrame T w L) (hk : 1 ≤ k) (hkL : k + 1 < L)
    {d : Direction} (hd₁ : move (w k) d = w (k + 1))
    (hd₂ : move (w (k + 1)) d = w (k + 2))
    (hT : ∀ u, T (run s u).pos)
    (hpos : (run s t).pos = w k) (hpos1 : (run s (t + 1)).pos = w (k + 1)) :
    False :=
  no_straight_passage hfr hk hkL hT hd₁ hd₂ hpos hpos1 (hT (t + 2))

/-- **A `ChainFrame` with a straight degree-two cell admits no forever-confined
run that traverses into that cell** -- in either direction.

This is the honest form of "a straight cell kills the frame": the hypothesis is
that the run actually crosses the cell.  See the closing note for why the
unconditional version is *not* a local consequence. -/
theorem no_confined_straight_crossing (s : State) {T : Point → Prop} {w : Nat → Point}
    {L k t : Nat} (hfr : ChainFrame T w L) (hk : 1 ≤ k) (hkL : k + 1 < L)
    (hst : Straight w k) (hT : ∀ u, T (run s u).pos)
    (hcross : ((run s t).pos = w k ∧ (run s (t + 1)).pos = w (k + 1)) ∨
      ((run s t).pos = w (k + 2) ∧ (run s (t + 1)).pos = w (k + 1))) :
    False := by
  obtain ⟨d, hd₁, hd₂⟩ := hst
  rcases hcross with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact no_confined_straight_passage s hfr hk hkL hd₁ hd₂ hT h0 h1
  · obtain ⟨e, he₁, he₂⟩ := straight_rev ⟨d, hd₁, hd₂⟩
    exact absurd (hT (t + 2))
      (straight_passage_leaves_rev s hfr hk hkL he₁ he₂ h0 h1)

/-! ## 5. Every visit of a straight cell forces the escape

`ChainFrame` gives the middle cell exactly the two ends of the straight triple as
frame neighbours, and `no_reverse` forbids going back where the ant came from.
So whatever the ant's heading, standing on a straight degree-two cell means the
next step is a straight passage -- one step earlier than
`no_straight_passage` records it. -/

/-- **A visit of a straight degree-two cell ejects the ant one step later.** -/
theorem straight_cell_visit_leaves (s : State) {T : Point → Prop} {w : Nat → Point}
    {L k t : Nat} (hfr : ChainFrame T w L) (hk : 1 ≤ k) (hkL : k + 1 < L)
    {d : Direction} (hd₁ : move (w k) d = w (k + 1))
    (hd₂ : move (w (k + 1)) d = w (k + 2))
    (hT : ∀ u, T (run s u).pos) (ht : 1 ≤ t)
    (hpos : (run s t).pos = w (k + 1)) :
    ¬ T ((run s (t + 1)).pos) := by
  have hedge : usedEdge s (w (k + 1)) ((run s (t - 1)).pos) := by
    have h := usedEdge_step s (t - 1)
    rw [show t - 1 + 1 = t by omega, hpos] at h
    exact usedEdge_symm h
  have hnext : (run s ((t - 1) + 1)).pos = w (k + 1) := by
    rw [show t - 1 + 1 = t by omega]
    exact hpos
  rcases hfr (k + 1) (by omega) hkL _ (hT _) (usedEdge_adjacent hedge) with h | h
  · have hprev : (run s (t - 1)).pos = w k := by
      rwa [show k + 1 - 1 = k by omega] at h
    have hle := straight_passage_leaves s hfr hk hkL hd₁ hd₂ hprev hnext
    rwa [show t - 1 + 2 = t + 1 by omega] at hle
  · have hprev : (run s (t - 1)).pos = w (k + 2) := by
      rwa [show k + 1 + 1 = k + 2 by omega] at h
    have he₁ : move (w (k + 2)) (rev d) = w (k + 1) := by
      have hh := move_rev (w (k + 1)) d
      rwa [hd₂] at hh
    have he₂ : move (w (k + 1)) (rev d) = w k := by
      have hh := move_rev (w k) d
      rwa [hd₁] at hh
    have hle := straight_passage_leaves_rev s hfr hk hkL he₁ he₂ hprev hnext
    rwa [show t - 1 + 2 = t + 1 by omega] at hle

/-- **A forever-confined run is never on a straight degree-two cell after time
`0`.**  (At time `0` the ant may stand there and walk away along the chain
without crossing, which is why the statement is indexed by `1 ≤ t`.) -/
theorem no_confined_straight_visit (s : State) {T : Point → Prop} {w : Nat → Point}
    {L k : Nat} (hfr : ChainFrame T w L) (hk : 1 ≤ k) (hkL : k + 1 < L)
    {d : Direction} (hd₁ : move (w k) d = w (k + 1))
    (hd₂ : move (w (k + 1)) d = w (k + 2))
    (hT : ∀ u, T (run s u).pos) : ∀ t, 1 ≤ t → (run s t).pos ≠ w (k + 1) := by
  intro t ht hpos
  exact absurd (hT (t + 1)) (straight_cell_visit_leaves s hfr hk hkL hd₁ hd₂ hT ht hpos)

/-! ## 6. The multi-step escape ladder

Once outside, the Round-67 one-way door keeps the ant outside, so a straight
crossing is not merely a single `¬ T` step but a permanent departure. -/

/-- **Permanent escape after a straight crossing.**  Under the one-way door of
Round 67, a straight passage at time `t` puts the ant outside `T` at *every*
time `≥ t + 2`. -/
theorem straight_crossing_escapes_forever (s : State) {T : Point → Prop}
    {w : Nat → Point} {L k t : Nat} (hfr : ChainFrame T w L) (hk : 1 ≤ k)
    (hkL : k + 1 < L) {d : Direction} (hd₁ : move (w k) d = w (k + 1))
    (hd₂ : move (w (k + 1)) d = w (k + 2))
    (honeway : ∀ t, ¬ T (run s t).pos → T (run s (t + 1)).pos → False)
    (hpos : (run s t).pos = w k) (hpos1 : (run s (t + 1)).pos = w (k + 1)) :
    ∀ m, t + 2 ≤ m → ¬ T (run s m).pos :=
  fun m hm => outside_forever s honeway (t + 2) m hm
    (straight_passage_leaves s hfr hk hkL hd₁ hd₂ hpos hpos1)

/-- **Permanent escape after a visit of a straight cell.**  Same, one step
earlier: the ant is outside `T` at every time `≥ t + 1`. -/
theorem straight_visit_escapes_forever (s : State) {T : Point → Prop}
    {w : Nat → Point} {L k t : Nat} (hfr : ChainFrame T w L) (hk : 1 ≤ k)
    (hkL : k + 1 < L) {d : Direction} (hd₁ : move (w k) d = w (k + 1))
    (hd₂ : move (w (k + 1)) d = w (k + 2))
    (honeway : ∀ t, ¬ T (run s t).pos → T (run s (t + 1)).pos → False)
    (hT : ∀ u, T (run s u).pos) (ht : 1 ≤ t) (hpos : (run s t).pos = w (k + 1)) :
    ∀ m, t + 1 ≤ m → ¬ T (run s m).pos :=
  fun m hm => outside_forever s honeway (t + 1) m hm
    (straight_cell_visit_leaves s hfr hk hkL hd₁ hd₂ hT ht hpos)

/-! ## 7. Instances: figure-8 and dumbbell frames

`Round69NonTheta` exposes two non-theta rank-2 2-cores.  A `ChainFrame` arm is
either one of the two cycles (cut open at the junction / hub) or the bridge; the
generic theorems above apply to *every* arm, so the instances below record the
intended frames (one figure-8 cycle, the dumbbell bridge) without duplicating
proofs. -/

/-- **Figure-8, cycle `w1`.**  A run confined to the figure-8 frame cannot cross
a straight cell of `w1`. -/
theorem fig8_no_confined_straight_crossing (s : State) {w1 : Nat → Point} {L1 : Nat}
    {w2 : Nat → Point} {L2 : Nat} {k t : Nat}
    (hfr : ChainFrame (Fig8 w1 L1 w2 L2) w1 L1) (hk : 1 ≤ k) (hkL : k + 1 < L1)
    (hst : Straight w1 k) (hT : ∀ u, Fig8 w1 L1 w2 L2 (run s u).pos)
    (hcross : ((run s t).pos = w1 k ∧ (run s (t + 1)).pos = w1 (k + 1)) ∨
      ((run s t).pos = w1 (k + 2) ∧ (run s (t + 1)).pos = w1 (k + 1))) :
    False :=
  no_confined_straight_crossing s hfr hk hkL hst hT hcross

/-- **Figure-8, cycle `w1`.**  A run confined to the figure-8 frame is never on a
straight cell of `w1` after time `0`. -/
theorem fig8_no_confined_straight_visit (s : State) {w1 : Nat → Point} {L1 : Nat}
    {w2 : Nat → Point} {L2 : Nat} {k : Nat}
    (hfr : ChainFrame (Fig8 w1 L1 w2 L2) w1 L1) (hk : 1 ≤ k) (hkL : k + 1 < L1)
    {d : Direction} (hd₁ : move (w1 k) d = w1 (k + 1))
    (hd₂ : move (w1 (k + 1)) d = w1 (k + 2))
    (hT : ∀ u, Fig8 w1 L1 w2 L2 (run s u).pos) :
    ∀ t, 1 ≤ t → (run s t).pos ≠ w1 (k + 1) :=
  no_confined_straight_visit s hfr hk hkL hd₁ hd₂ hT

/-- **Dumbbell, bridge `p`.**  A run confined to the dumbbell frame cannot cross
a straight cell of the bridge. -/
theorem dumbbell_no_confined_straight_crossing (s : State) {wa : Nat → Point}
    {La : Nat} {wb : Nat → Point} {Lb : Nat} {p : Nat → Point} {Lp : Nat} {k t : Nat}
    (hfr : ChainFrame (Dumbbell wa La wb Lb p Lp) p Lp) (hk : 1 ≤ k)
    (hkL : k + 1 < Lp) (hst : Straight p k)
    (hT : ∀ u, Dumbbell wa La wb Lb p Lp (run s u).pos)
    (hcross : ((run s t).pos = p k ∧ (run s (t + 1)).pos = p (k + 1)) ∨
      ((run s t).pos = p (k + 2) ∧ (run s (t + 1)).pos = p (k + 1))) :
    False :=
  no_confined_straight_crossing s hfr hk hkL hst hT hcross

/-- **Dumbbell, bridge `p`.**  A run confined to the dumbbell frame is never on a
straight cell of the bridge after time `0`. -/
theorem dumbbell_no_confined_straight_visit (s : State) {wa : Nat → Point}
    {La : Nat} {wb : Nat → Point} {Lb : Nat} {p : Nat → Point} {Lp : Nat} {k : Nat}
    (hfr : ChainFrame (Dumbbell wa La wb Lb p Lp) p Lp) (hk : 1 ≤ k)
    (hkL : k + 1 < Lp) {d : Direction} (hd₁ : move (p k) d = p (k + 1))
    (hd₂ : move (p (k + 1)) d = p (k + 2))
    (hT : ∀ u, Dumbbell wa La wb Lb p Lp (run s u).pos) :
    ∀ t, 1 ≤ t → (run s t).pos ≠ p (k + 1) :=
  no_confined_straight_visit s hfr hk hkL hd₁ hd₂ hT

/-! ## 8. Honest stratification

Proved above, purely in the kernel (imports `Round69Confined`, `Round69NonTheta`;
no `sorry`, no `axiom`, no `native_decide`, no Mathlib):

* **(1)** `mult = 0` on a forever-confined theta -- the corollary Round 69's
  header announced but did not prove.  Together with
  `Round69Confined.mult_le_two_of_theta_confined` this pins the sharp horizon:
  `N + 2` confinement gives `mult ≤ 2` and there are witnesses with `mult = 3`;
  *unbounded* confinement gives `mult = 0`.  The two facts together show that
  Round 69's `N + 2` is not an artefact of the proof but the exact index at
  which the third chord traversal is still possible.

* **(2)** the straight-cell escape, composed end to end:
  `straight_passage_leaves` / `_rev` (frame exit, both orientations),
  `straight_cell_visit_leaves` (any visit at `t ≥ 1` exits one step later),
  `no_confined_straight_crossing` / `no_confined_straight_visit` (so a
  `ChainFrame` with a straight cell supports no forever-confined run that uses
  that cell), `straight_crossing_escapes_forever` /
  `straight_visit_escapes_forever` (permanent departure under a one-way door),
  and the figure-8 / dumbbell instances.

Numeric check (no violations, and the `t = 0` caveat visible) is in
`r70_escape_probe.py` / `r70_escape_probe.log` / `r70_escape_probe.json`.

**What is deliberately not claimed.**  "A frame containing a straight cell
admits no forever-confined run at all" does **not** follow from this geometry,
and is false as stated: a confined run may stay on the straight-free part of the
frame (e.g. entirely inside the other cycle of a figure-8) and never cross the
straight cell.  The extra ingredient needed is purely combinatorial: on a
*closed* chain cycle, a non-reversing walk cannot stay in the interior of the
arc obtained by deleting the straight cell, so it must eventually cross it.
That is obligation `R2'` of Round 69 and is not proved here; the theorems above
are exactly the local half, in the form the global argument consumes.
-/

end LangtonsAnt.Round70
