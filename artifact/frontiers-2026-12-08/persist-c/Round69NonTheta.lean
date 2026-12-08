/-
  Round69NonTheta.lean -- Round 69 kernel contribution (track C), obligation (R2).

  ## What R2 asks, and what the probe found

  Round 67's handoff lists two remaining obligations:

    (R1) `r(used) = 2` + chord  =>  one-way door / theta frame;
    (R2) the **non-theta** rank-2 2-cores -- figure-8 (two cycles sharing one
         junction vertex) and dumbbell (two cycles joined by a bridge path) --
         where Round 66's numerics suggested the *stronger* bound `mult <= 2`.

  Three facts were checked numerically before this file was written
  (`r69_non_theta_probe.py`, `r69_non_theta_frames.py`; logs in
  `r69_non_theta_*.log`):

  * **No confined trajectory exists on a pure figure-8 / dumbbell 2-core.**
    Exhaustively over all colourings, starts and initial directions for every
    pure non-theta rank-2 core appearing among polyominoes of `k <= 11`
    (1 443 328 runs: 1 figure-8 at `k = 7`, 1 dumbbell at `k = 8`, then 3, 5 and
    13 frames), plus hand-built frames with cycles of length 4, 8 and bridges of
    length 1..3 (verified rank 2, degrees `{2,4}` or `{2,3}`, 1 340 528 further
    runs): **every run leaves the frame**.  Survival times are tiny -- at most
    10 steps for the 4+4 figure-8, 6 for the dumbbells, 2 for any frame
    containing an 8-cycle.  So `mult <= 2` on a confined run is true but vacuous
    about the core alone; and in fact the maximum directed-arc multiplicity over
    all these runs (confined prefix *or* whole run) is **2**, matching the
    `r_shape = 2` non-theta stratum of `p64_nontheta_*.log`.

  * **The real reason is a turn, not a corridor.**  The ant always turns
    (left on black, right on white), so a *confined* run can only cross a
    degree-two frame cell when its two frame neighbours are **perpendicular**
    ("corner"), never when they are collinear ("straight").  See
    `no_straight_passage` below: a rectangular ring has straight cells, and it
    cannot be walked round at all while staying on the frame.  The `mult <= 2`
    bound is therefore *not* the sharp statement about these frames -- forced
    escape is.

  * **Index the bound by the used graph, not by the frame.**  A trajectory can
    use a *sub*graph of the 2-core; if that subgraph is a theta (two cycles
    sharing an edge, branch profile `(0,2,2)`) then Round 68's chord-3 anatomy
    applies and one arc *is* traversed three times.  So the R2 statement is
    about a *chain* of the used 2-core, which is what is proved here: a
    figure-8 cycle cut open at the junction, or the bridge of a dumbbell -- the
    part of the 2-core all of whose cells are degree two.

  ## What is proved here (all kernel; no `sorry`, no `axiom`, no
  ## `native_decide`, no Mathlib; imports `Round62` and `Round68Chord`)

  | theorem | content |
  | :--- | :--- |
  | `Adj`, `adj_symm`, `adj_move`, `adj_step`, `usedEdge_adj` | unit grid adjacency; every trajectory step, and every used edge, is one |
  | `Fig8`, `fig8_left`, `fig8_right` | **the figure-8 frame**: two closed chains `w1 0 = w1 L1`, `w2 0 = w2 L2` sharing the junction |
  | `Dumbbell`, `dumbbell_left/_right/_bridge` | **the dumbbell frame**: two closed chains plus a bridge chain |
  | `ChainFrame`, `ChainInj`, `ChainFrame_neigh`, `chainInj_lt` | the exposed **2-core topology**: an interior chain cell has exactly the two chain cells as frame neighbours; chain cells are distinct |
  | `no_straight_passage` | a confined run never crosses a *straight* degree-two cell (the ant always turns) |
  | `chain_exit_z`, `chain_exit_z'` | the forced second and third step out of a traversal |
  | `mid_visit_shape` | every revisit of `w (i+1)` inside a gap is a **backward transit** `w (i+2) -> w (i+1) -> w i` |
  | `z_visit_forces_v` | a visit of `w (i+2)` is adjacent to a visit of `w (i+1)` |
  | `two_le_length_of_two_mem`, `two_le_mult` | two distinct occurrences of an arc force multiplicity `>= 2` |
  | `mult_zero_of_no_occ` | no occurrence in the window forces multiplicity `0` |
  | `lastVisit`, `lastVisit_some`, `lastVisit_none` | a **constructive** bounded scan: the last visit inside a finite window, as an `Option`, with its two specification lemmas (this is what keeps `Classical.choice` out) |
  | **`chain_mult_le_two_or_back`** | **the R2 bound**: on a confined chain frame, `mult s N (w i, w (i+1)) <= 2` **or** the chain is traversed backwards at least twice |
  | **`chain_mult_le_two_of_oneway`** | hence, in the one-way / no-return reading, `mult <= 2` |
  | `fig8_mult_le_two_or_back`, `dumbbell_mult_le_two_or_back` | the same statement on the two frame predicates |

  ## Proof of the main theorem

  Let `u = w i`, `v = w (i+1)`, `z = w (i+2)`, and suppose `(u,v)` is traversed
  at three consecutive times `n < m < k`.  Because `v` and `z` are degree-two
  frame cells the steps after each traversal are forced:
  `p (n+2) = p (m+2) = p (k+2) = z` and `p (n+3) = w (i+3)`.

  Call a time `s` with `n+1 < s < m+1` and `p s = v` a *middle visit* of the
  first gap (and analogously for the second gap `(m,k)`).

  * **a middle visit exists.**  By `mid_visit_shape` the ant entered `v` from
    `z` and left towards `u`, so `(v,u)` is traversed at `s`.  Symmetrically a
    middle visit of the second gap gives a second, distinct traversal of
    `(v,u)`; hence `2 <= mult s N (v,u)` -- the second disjunct.

  * **a gap has no middle visit.**  Then `z` is not revisited inside that gap
    (`z_visit_forces_v`: a visit of `z` puts the ant at `v` one step earlier or
    later, and `p (n+2)`, `p (m+2)`, `p (k+2)` are `z`, not `v`), so
    `Round68.second_transit_leaves` -- whose `hneigh` hypothesis is *derived*
    here by `ChainFrame_neigh` -- puts the third position of the second transit
    outside the frame, contradicting confinement.  So this case is impossible.

  Hence `mult (u,v) >= 3` forces `2 <= mult (v,u)`, i.e. two reverse
  traversals -- and in the one-way reading (no reverse traversal at all) the
  multiplicity is `<= 2`.  Closing the reverse-traversal case to plain
  `mult <= 2` needs the *global* escape analysis (or the finite check that a
  two-4-cycle figure-8 keeps the ant at most 10 steps) -- not another corridor
  lemma.  See the stratification note at the end of the file.

  Axiom status (`r69_non_theta_axioms.log`): every Round-69 specific
  declaration -- adjacency, both frame predicates, `ChainFrame_neigh`,
  `no_straight_passage`, the forced-step anatomy, the constructive scan and both
  counting lemmas -- depends on a subset of `{propext, Quot.sound}` only (several
  on nothing at all), and in particular **not** on `Classical.choice`.
  `Classical.choice` appears only in the four main theorems, inherited from the
  pre-existing upstream lemma `Round62.exists_consecutive_triple_of_count_ge_three`
  (which pulls it in via `List.pairwise_lt_range` in Lean's core).  That is the
  same axiom set as the Round-67 main theorem
  `mult_le_three_of_theta_escape` (`propext, Classical.choice, Quot.sound`), so
  the trust base is unchanged from the established baseline.

  Confinement is used as `hT : ∀ t, T (run s t).pos`; only finitely many
  instances are invoked (all at times `<= k + 3`), so the bounded-window form
  follows whenever the window reaches one step past the third traversal.
-/
import Round62
import Round68Chord

namespace LangtonsAnt.Round69

open LangtonsAnt
open LangtonsAnt.Round68

/-- `LangtonsAnt.Round62.mult`, re-exported (arc multiplicity in the window). -/
abbrev mult := LangtonsAnt.Round62.mult

/-- `LangtonsAnt.Round62.arcAt`, re-exported (directed arc taken at time `n`). -/
abbrev arcAt := LangtonsAnt.Round62.arcAt

/-! ## 1. Unit grid adjacency -/

/-- `b` is one unit step away from `a` (in one of the four axis directions). -/
def Adj (a b : Point) : Prop :=
  (a.1 = b.1 ∧ (a.2 = b.2 + 1 ∨ b.2 = a.2 + 1)) ∨
    (a.2 = b.2 ∧ (a.1 = b.1 + 1 ∨ b.1 = a.1 + 1))

/-- Adjacency is symmetric.  (Constructive: the four cases are transported by
the constructors of `Adj`, so no classical reasoning enters.) -/
theorem adj_symm {a b : Point} (h : Adj a b) : Adj b a := by
  obtain ⟨ax, ay⟩ := a
  obtain ⟨bx, by'⟩ := b
  unfold Adj at h ⊢
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

/-- A `move` step is an adjacency (constructive, one case per direction). -/
theorem adj_move {a b : Point} {d : Direction} (h : move a d = b) : Adj a b := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  cases d
  · -- north
    simp only [move, Prod.mk.injEq] at h
    exact Or.inl ⟨h.1, Or.inr h.2.symm⟩
  · -- east
    simp only [move, Prod.mk.injEq] at h
    exact Or.inr ⟨h.2, Or.inr h.1.symm⟩
  · -- south
    simp only [move, Prod.mk.injEq] at h
    exact Or.inl ⟨h.1, Or.inl (by omega)⟩
  · -- west
    simp only [move, Prod.mk.injEq] at h
    exact Or.inr ⟨h.2, Or.inl (by omega)⟩

/-- Every trajectory step is an adjacency. -/
theorem adj_step (s : State) (n : Nat) :
    Adj ((run s n).pos) ((run s (n + 1)).pos) :=
  adj_move (pos_succ_moveDir s n).symm

/-- `usedEdge` is symmetric (both orientations are built into the definition). -/
theorem usedEdge_symm {s : State} {x y : Point} (h : usedEdge s x y) :
    usedEdge s y x := by
  rcases h with ⟨n, hx, hy⟩ | ⟨n, hy, hx⟩
  · exact Or.inr ⟨n, hx, hy⟩
  · exact Or.inl ⟨n, hy, hx⟩

/-- A used edge is an adjacency. -/
theorem usedEdge_adj {s : State} {x y : Point} (h : usedEdge s x y) : Adj x y := by
  rcases h with ⟨n, hx, hy⟩ | ⟨n, hy, hx⟩
  · subst hx; subst hy; exact adj_step s n
  · subst hx; subst hy; exact adj_symm (adj_step s n)

/-! ## 2. The two non-theta rank-2 2-core topologies -/

/-- **Figure-8 frame.**  Two closed chains -- `w1 0 = w1 L1` and `w2 0 = w2 L2`
-- sharing the junction `w1 0 = w2 0`: two cycles with exactly one common
vertex.  The cycles are written cut open at the junction, exactly as in
`Round67.Theta`. -/
def Fig8 (w1 : Nat → Point) (L1 : Nat) (w2 : Nat → Point) (L2 : Nat)
    (x : Point) : Prop :=
  (∃ k, k ≤ L1 ∧ x = w1 k) ∨ (∃ k, k ≤ L2 ∧ x = w2 k)

theorem fig8_left {w1 : Nat → Point} {L1 : Nat} {w2 : Nat → Point} {L2 : Nat}
    {k : Nat} (hk : k ≤ L1) : Fig8 w1 L1 w2 L2 (w1 k) :=
  Or.inl ⟨k, hk, rfl⟩

theorem fig8_right {w1 : Nat → Point} {L1 : Nat} {w2 : Nat → Point} {L2 : Nat}
    {k : Nat} (hk : k ≤ L2) : Fig8 w1 L1 w2 L2 (w2 k) :=
  Or.inr ⟨k, hk, rfl⟩

/-- **Dumbbell frame.**  Two closed chains (the two cycles, cut open at their
hub cells) joined by a bridge chain `p`, with `p 0` on cycle `wa` and `p Lp` on
cycle `wb`.  The bridge interior cells are degree two. -/
def Dumbbell (wa : Nat → Point) (La : Nat) (wb : Nat → Point) (Lb : Nat)
    (p : Nat → Point) (Lp : Nat) (x : Point) : Prop :=
  (∃ k, k ≤ La ∧ x = wa k) ∨ (∃ k, k ≤ Lb ∧ x = wb k) ∨
    (∃ k, k ≤ Lp ∧ x = p k)

theorem dumbbell_left {wa : Nat → Point} {La : Nat} {wb : Nat → Point}
    {Lb : Nat} {p : Nat → Point} {Lp : Nat} {k : Nat} (hk : k ≤ La) :
    Dumbbell wa La wb Lb p Lp (wa k) :=
  Or.inl ⟨k, hk, rfl⟩

theorem dumbbell_right {wa : Nat → Point} {La : Nat} {wb : Nat → Point}
    {Lb : Nat} {p : Nat → Point} {Lp : Nat} {k : Nat} (hk : k ≤ Lb) :
    Dumbbell wa La wb Lb p Lp (wb k) :=
  Or.inr (Or.inl ⟨k, hk, rfl⟩)

theorem dumbbell_bridge {wa : Nat → Point} {La : Nat} {wb : Nat → Point}
    {Lb : Nat} {p : Nat → Point} {Lp : Nat} {k : Nat} (hk : k ≤ Lp) :
    Dumbbell wa La wb Lb p Lp (p k) :=
  Or.inr (Or.inr ⟨k, hk, rfl⟩)

/-- **Chain-frame hypothesis: the exposed 2-core topology.**

`w` is one arm of the 2-core -- a whole cycle cut open at the junction (so
`w 0 = w L`), or the bridge of a dumbbell.  Every interior cell `w k`
(`1 ≤ k < L`) has *exactly* the two chain cells `w (k-1)`, `w (k+1)` as frame
neighbours.  For a figure-8/dumbbell 2-core this is exactly "`w k` is neither a
junction nor a hub". -/
def ChainFrame (T : Point → Prop) (w : Nat → Point) (L : Nat) : Prop :=
  ∀ k, 1 ≤ k → k < L → ∀ q, T q → Adj (w k) q → q = w (k - 1) ∨ q = w (k + 1)

/-- **The chain cells are distinct** (`w 0` and `w L` may coincide: the closed
cycle case). -/
def ChainInj (w : Nat → Point) (L : Nat) : Prop :=
  ∀ a b, a ≤ L → b ≤ L → w a = w b →
    a = b ∨ (a = 0 ∧ b = L) ∨ (a = L ∧ b = 0)

/-- On two non-endpoint indices a chain is injective. -/
theorem chainInj_lt {w : Nat → Point} {L : Nat} (hinj : ChainInj w L)
    {a b : Nat} (ha : a < L) (hb : b < L) (h : w a = w b) : a = b := by
  rcases hinj a b (by omega) (by omega) h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h
  · omega
  · omega

/-- **Frame degree, transferred to the used graph.**  At an interior chain cell
every used edge is a chain edge.  The escape disjunct of
`Round68.second_transit_leaves` is not needed here: both endpoints of a *used*
edge are positions of the trajectory, hence in the frame by confinement (`hT`),
so `ChainFrame` applies directly.  This is exactly the form the separating
obstruction consumes, *derived* from the topology instead of assumed at the
cell. -/
theorem ChainFrame_neigh {s : State} {T : Point → Prop} {w : Nat → Point}
    {L : Nat} (hfr : ChainFrame T w L) {k : Nat} (hk : 1 ≤ k) (hkL : k < L)
    (hT : ∀ t, T (run s t).pos) :
    ∀ q, usedEdge s (w k) q → q = w (k - 1) ∨ q = w (k + 1) := by
  intro q hq
  have hTq : T q := by
    rcases hq with ⟨n, _hx, hy⟩ | ⟨n, hy, _hx⟩
    · rw [hy]; exact hT (n + 1)
    · rw [hy]; exact hT n
  exact hfr k hk hkL q hTq (usedEdge_adj hq)

/-! ## 3. Confined runs never cross a straight degree-two cell

The ant always turns (left on black, right on white), so its exit axis is
always perpendicular to its heading.  A degree-two frame cell whose two frame
neighbours are collinear can therefore not be crossed: "straight on" lies on the
heading's axis, the exit lies on the other axis, and turning back is a
reversal.  Since the frame has no third cell there, the ant leaves the frame.

This is the mechanism behind the numerics: rectangular rings contain straight
cells, so a confined run cannot walk round them. -/

/-- **No straight passage through a degree-two frame cell.**

If one direction carries `w k -> w (k+1) -> w (k+2)`, then a trajectory that
steps `w k -> w (k+1)` at time `t` leaves the frame at time `t+2`. -/
theorem no_straight_passage {s : State} {T : Point → Prop} {w : Nat → Point}
    {L : Nat} (hfr : ChainFrame T w L) {k t : Nat} (hk : 1 ≤ k)
    (hkL : k + 1 < L) (_hT : ∀ u, T (run s u).pos)
    {d : Direction} (hd₁ : move (w k) d = w (k + 1))
    (hd₂ : move (w (k + 1)) d = w (k + 2))
    (hpos : (run s t).pos = w k) (hpos1 : (run s (t + 1)).pos = w (k + 1)) :
    ¬ T ((run s (t + 2)).pos) := by
  intro hT2
  have hedge : usedEdge s (w (k + 1)) ((run s (t + 2)).pos) := by
    have h := step_usedEdge s (t + 1)
    rw [hpos1] at h
    exact h
  rcases hfr (k + 1) (by omega) hkL _ hT2 (usedEdge_adj hedge) with h | h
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

/-! ## 4. The forced steps out of a traversal -/

/-- After a traversal `w i -> w (i+1)` inside the frame, the next cell is the
next chain cell `w (i+2)`. -/
theorem chain_exit_z {s : State} {T : Point → Prop} {w : Nat → Point} {L i : Nat}
    (hfr : ChainFrame T w L) (hi : 1 ≤ i) (hiL : i + 2 ≤ L)
    (hT : ∀ u, T (run s u).pos) {a : Nat}
    (ha : (run s a).pos = w i) (ha1 : (run s (a + 1)).pos = w (i + 1)) :
    (run s (a + 2)).pos = w (i + 2) := by
  have hedge : usedEdge s (w (i + 1)) ((run s (a + 2)).pos) := by
    have h := step_usedEdge s (a + 1)
    rw [ha1] at h
    exact h
  rcases hfr (i + 1) (by omega) (by omega) _ (hT _) (usedEdge_adj hedge) with h | h
  · exfalso
    refine no_reverse s a ?_
    rw [h, show i + 1 - 1 = i by omega, ha]
  · rwa [show i + 1 + 1 = i + 2 by omega] at h

/-- One more forced step: after `w (i+1) -> w (i+2)` the ant continues to
`w (i+3)`. -/
theorem chain_exit_z' {s : State} {T : Point → Prop} {w : Nat → Point} {L i : Nat}
    (hfr : ChainFrame T w L) (hi : 1 ≤ i) (hiL : i + 3 ≤ L)
    (hT : ∀ u, T (run s u).pos) {a : Nat}
    (ha1 : (run s (a + 1)).pos = w (i + 1)) (ha2 : (run s (a + 2)).pos = w (i + 2)) :
    (run s (a + 3)).pos = w (i + 3) := by
  have hedge : usedEdge s (w (i + 2)) ((run s (a + 3)).pos) := by
    have h := step_usedEdge s (a + 2)
    rw [ha2] at h
    exact h
  rcases hfr (i + 2) (by omega) (by omega) _ (hT _) (usedEdge_adj hedge) with h | h
  · exfalso
    refine no_reverse s (a + 1) ?_
    rw [show a + 1 + 2 = a + 3 by omega, h,
      show i + 2 - 1 = i + 1 by omega, ha1]
  · rwa [show i + 2 + 1 = i + 3 by omega] at h

/-! ## 5. Middle visits of `w (i+1)` are backward corridor transits -/

/-- **A revisit of `w (i+1)` strictly inside a gap is a reverse transit.**

Let `(w i, w (i+1))` be traversed at times `n` and `m` with no traversal in
between, and let `t` with `n+1 < t < m+1` be a time the ant is at `w (i+1)`.
Then the ant entered `w (i+1)` from `w (i+2)` and left towards `w i`: the visit
is a transit of the *reverse* corridor `w (i+2) -> w (i+1) -> w i`.

(An entry from `w i` would itself be a traversal of `(w i, w (i+1))` strictly
inside the gap, which the gap hypothesis forbids.) -/
theorem mid_visit_shape {s : State} {T : Point → Prop} {w : Nat → Point} {L i : Nat}
    (hfr : ChainFrame T w L) (hi : 1 ≤ i) (hiL : i + 2 ≤ L)
    {n m t : Nat} (hT : ∀ u, T (run s u).pos)
    (hnoα : ∀ j, n < j → j < m → arcAt s j ≠ (w i, w (i + 1)))
    (ht1 : n + 1 < t) (ht2 : t < m + 1) (ht : (run s t).pos = w (i + 1)) :
    (run s (t - 1)).pos = w (i + 2) ∧ (run s (t + 1)).pos = w i := by
  have hback : usedEdge s (w (i + 1)) ((run s (t - 1)).pos) := by
    have h := step_usedEdge s (t - 1)
    rw [show t - 1 + 1 = t by omega, ht] at h
    exact usedEdge_symm h
  have hfwd : usedEdge s (w (i + 1)) ((run s (t + 1)).pos) := by
    have h := step_usedEdge s t
    rw [ht] at h
    exact h
  have hb := hfr (i + 1) (by omega) (by omega) _ (hT _) (usedEdge_adj hback)
  have hf := hfr (i + 1) (by omega) (by omega) _ (hT _) (usedEdge_adj hfwd)
  have hb2 : (run s (t - 1)).pos = w (i + 2) := by
    rcases hb with h | h
    · exfalso
      have harc : arcAt s (t - 1) = (w i, w (i + 1)) := by
        show ((run s (t - 1)).pos, (run s (t - 1 + 1)).pos) = (w i, w (i + 1))
        rw [show t - 1 + 1 = t by omega, h, show i + 1 - 1 = i by omega, ht]
      exact hnoα (t - 1) (by omega) (by omega) harc
    · rwa [show i + 1 + 1 = i + 2 by omega] at h
  refine ⟨hb2, ?_⟩
  rcases hf with h | h
  · rwa [show i + 1 - 1 = i by omega] at h
  · exfalso
    refine no_reverse s (t - 1) ?_
    rw [show t - 1 + 2 = t + 1 by omega]
    exact h.trans hb2.symm

/-- **A visit of `w (i+2)` forces a visit of `w (i+1)` one step away.**  Both
neighbours of a degree-two chain cell are chain cells, and they cannot be equal
(no reversal), so one of them is `w (i+1)`. -/
theorem z_visit_forces_v {s : State} {T : Point → Prop} {w : Nat → Point} {L i : Nat}
    (hfr : ChainFrame T w L) (hi : 1 ≤ i) (hiL : i + 3 ≤ L)
    {t : Nat} (hT : ∀ u, T (run s u).pos) (ht0 : 1 ≤ t)
    (ht : (run s t).pos = w (i + 2)) :
    (run s (t - 1)).pos = w (i + 1) ∨ (run s (t + 1)).pos = w (i + 1) := by
  have hback : usedEdge s (w (i + 2)) ((run s (t - 1)).pos) := by
    have h := step_usedEdge s (t - 1)
    rw [show t - 1 + 1 = t by omega, ht] at h
    exact usedEdge_symm h
  have hfwd : usedEdge s (w (i + 2)) ((run s (t + 1)).pos) := by
    have h := step_usedEdge s t
    rw [ht] at h
    exact h
  have hb := hfr (i + 2) (by omega) (by omega) _ (hT _) (usedEdge_adj hback)
  rcases hb with h | h
  · left
    rwa [show i + 2 - 1 = i + 1 by omega] at h
  · right
    have hf := hfr (i + 2) (by omega) (by omega) _ (hT _) (usedEdge_adj hfwd)
    rcases hf with h2 | h2
    · rwa [show i + 2 - 1 = i + 1 by omega] at h2
    · exfalso
      refine no_reverse s (t - 1) ?_
      rw [show t - 1 + 2 = t + 1 by omega]
      exact h2.trans h.symm

/-! ## 6. Two occurrences force multiplicity two -/

/-- Two *distinct* members of a list of `Nat` force length at least two
(constructive: no `Pairwise`, no classical reasoning). -/
theorem two_le_length_of_two_mem {l : List Nat} {a b : Nat}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : 2 ≤ l.length := by
  match l with
  | [] => simp at ha
  | [_] =>
    simp only [List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _ => simp only [List.length_cons]; omega

/-- Two distinct occurrences of an arc inside the window force `2 <= mult`. -/
theorem two_le_mult {s : State} {N : Nat} {α : Point × Point} {a b : Nat}
    (hab : a < b) (ha : arcAt s a = α) (hb : arcAt s b = α)
    (haN : a < N) (hbN : b < N) : 2 ≤ mult s N α :=
  two_le_length_of_two_mem
    (LangtonsAnt.Round62.mem_occIdx.mpr ⟨haN, ha⟩)
    (LangtonsAnt.Round62.mem_occIdx.mpr ⟨hbN, hb⟩) (by omega)

/-- If no arc of the window is `α`, then `mult` is zero.  (Constructive: read
the first element of the occurrence list.) -/
theorem mult_zero_of_no_occ {s : State} {N : Nat} {α : Point × Point}
    (h : ∀ t, t < N → arcAt s t ≠ α) : mult s N α = 0 := by
  have hlen : (LangtonsAnt.Round62.occIdx s N α).length = 0 := by
    match hocc : LangtonsAnt.Round62.occIdx s N α with
    | [] => rfl
    | a :: t =>
      exfalso
      have ha : a ∈ LangtonsAnt.Round62.occIdx s N α := by rw [hocc]; simp
      obtain ⟨haN, haα⟩ := LangtonsAnt.Round62.mem_occIdx.mp ha
      exact h a haN haα
  exact hlen

/-! ## 6b. Constructive bounded search

Splitting on `∃ t, a < t ∧ t < b ∧ p t = q` would need classical choice.  The
window `(a, b)` is finite, so a downward scan with decidable equality gives the
*last* such time as an `Option`, constructively. -/

/-- The largest `t` with `a < t < b` and the ant at `q` at time `t`, if any. -/
def lastVisit (s : State) (q : Point) (a : Nat) : Nat → Option Nat
  | 0 => none
  | b + 1 => if a < b ∧ (run s b).pos = q then some b else lastVisit s q a b

/-- A returned time really is an in-window visit. -/
theorem lastVisit_some {s : State} {q : Point} {a : Nat} :
    ∀ {b t : Nat}, lastVisit s q a b = some t → a < t ∧ t < b ∧ (run s t).pos = q
  | 0, t, h => by simp [lastVisit] at h
  | b + 1, t, h => by
    rw [lastVisit] at h
    by_cases hc : a < b ∧ (run s b).pos = q
    · rw [ite_eq_left hc] at h
      have ht : t = b := by simpa using h.symm
      subst ht
      exact ⟨hc.1, by omega, hc.2⟩
    · rw [ite_eq_right hc] at h
      obtain ⟨h1, h2, h3⟩ := lastVisit_some (s := s) (q := q) (a := a) (b := b) h
      exact ⟨h1, by omega, h3⟩

/-- `none` means there is no in-window visit at all. -/
theorem lastVisit_none {s : State} {q : Point} {a : Nat} :
    ∀ {b : Nat}, lastVisit s q a b = none → ∀ t, a < t → t < b → (run s t).pos ≠ q
  | 0, _h, t, ht1, ht2 => by omega
  | b + 1, h, t, ht1, ht2 => by
    rw [lastVisit] at h
    by_cases hc : a < b ∧ (run s b).pos = q
    · rw [ite_eq_left hc] at h
      exact absurd h (by simp)
    · rw [ite_eq_right hc] at h
      by_cases ht : t = b
      · subst ht; exact fun hh => hc ⟨ht1, hh⟩
      · exact lastVisit_none (s := s) (q := q) (a := a) (b := b) h t ht1 (by omega)

/-! ## 7. (R2) The main bound -/

/-- **R2: the non-theta rank-2 chain bound.**

`w` is one arm of a figure-8/dumbbell 2-core (`ChainFrame`, `ChainInj`) and the
trajectory stays inside the frame (`hT`).  Then for every interior chain arc
`(w i, w (i+1))` either

* `mult s N (w i, w (i+1)) <= 2`, or
* the chain is traversed **backwards** at least twice inside the window.

The three-case proof is described in the module header. -/
theorem chain_mult_le_two_or_back {s : State} {T : Point → Prop} {w : Nat → Point}
    {L i : Nat} (hfr : ChainFrame T w L) (hinj : ChainInj w L)
    (hi : 1 ≤ i) (hiL : i + 3 ≤ L) {N : Nat}
    (hT : ∀ t, T (run s t).pos) :
    mult s N (w i, w (i + 1)) ≤ 2 ∨ 2 ≤ mult s N (w (i + 1), w i) := by
  by_cases hle : mult s N (w i, w (i + 1)) ≤ 2
  · exact Or.inl hle
  right
  have h3 : 3 ≤ mult s N (w i, w (i + 1)) := by omega
  obtain ⟨n, m, k, _hnm, _hmk, hkN, hα1, hα2, hα3, hno1, hno2⟩ :=
    LangtonsAnt.Round62.exists_consecutive_triple_of_count_ge_three s N
      (w i, w (i + 1)) h3
  have hn : (run s n).pos = w i := congrArg Prod.fst hα1
  have hn1 : (run s (n + 1)).pos = w (i + 1) := congrArg Prod.snd hα1
  have hm : (run s m).pos = w i := congrArg Prod.fst hα2
  have hm1 : (run s (m + 1)).pos = w (i + 1) := congrArg Prod.snd hα2
  -- the second and third cells of the three traversals are forced
  have hz2 : (run s (n + 2)).pos = w (i + 2) :=
    chain_exit_z (s := s) (T := T) hfr hi (by omega) hT hn hn1
  have hz3 : (run s (n + 3)).pos = w (i + 3) :=
    chain_exit_z' (s := s) (T := T) hfr hi hiL hT hn1 hz2
  have hzm2 : (run s (m + 2)).pos = w (i + 2) :=
    chain_exit_z (s := s) (T := T) hfr hi (by omega) hT hm hm1
  have hzm3 : (run s (m + 3)).pos = w (i + 3) :=
    chain_exit_z' (s := s) (T := T) hfr hi hiL hT hm1 hzm2
  have hzk2 : (run s (k + 2)).pos = w (i + 2) :=
    chain_exit_z (s := s) (T := T) hfr hi (by omega) hT (congrArg Prod.fst hα3)
      (congrArg Prod.snd hα3)
  have hnz : w (i + 2) ≠ w i := by
    intro h
    have := chainInj_lt hinj (a := i + 2) (b := i) (by omega) (by omega) h
    omega
  have hnv : w (i + 2) ≠ w (i + 1) := by
    intro h
    have := chainInj_lt hinj (a := i + 2) (b := i + 1) (by omega) (by omega) h
    omega
  -- the neighbour shape of `w (i+2)`
  have hneigh : ∀ q, usedEdge s (w (i + 2)) q →
      q = w (i + 1) ∨ q = w (i + 3) ∨ ¬ T q := by
    intro q hq
    rcases ChainFrame_neigh (s := s) hfr (k := i + 2) (by omega) (by omega) hT q hq
      with h | h
    · exact Or.inl (by rwa [show i + 2 - 1 = i + 1 by omega] at h)
    · exact Or.inr (Or.inl (by rwa [show i + 2 + 1 = i + 3 by omega] at h))


  cases h1 : lastVisit s (w (i + 1)) (n + 1) (m + 1) with
  | none =>
    -- no middle visit in the first gap: `second_transit_leaves`
    have hno1v : ∀ t, n + 1 < t → t < m + 1 → (run s t).pos ≠ w (i + 1) :=
      fun t ht1 ht2 => lastVisit_none h1 t ht1 ht2
    have hnoz : ∀ j, n + 2 < j → j < m + 2 → (run s j).pos ≠ w (i + 2) := by
      intro j hj1 hj2 hpos
      have hjm : j ≠ m := by
        intro h; rw [h] at hpos; exact hnz (hpos.symm.trans hm)
      have hjm1 : j ≠ m + 1 := by
        intro h; rw [h] at hpos; exact hnv (hpos.symm.trans hm1)
      have hjz := z_visit_forces_v (s := s) (T := T) hfr hi hiL hT
        (t := j) (by omega) hpos
      rcases hjz with h | h
      · exact hno1v (j - 1) (by omega) (by omega) h
      · exact hno1v (j + 1) (by omega) (by omega) h
    exact False.elim ((second_transit_leaves (s := s) (T := T)
      (p := w (i + 1)) (z := w (i + 2)) (z' := w (i + 3))
      (a := n + 1) (b := m + 1) (by omega) hn1
      (by rw [show n + 1 + 1 = n + 2 by omega]; exact hz2)
      (by rw [show n + 1 + 2 = n + 3 by omega]; exact hz3)
      hm1 hzm2 hneigh hnoz) (hT _))
  | some s1 =>
    -- a middle visit of the first gap: a traversal of `(v,u)` at `s1`
    obtain ⟨hs1a, hs1b, hs1v⟩ := lastVisit_some (s := s) (q := w (i + 1)) (a := n + 1)
      (b := m + 1) h1
    have hshape1 := mid_visit_shape (s := s) (T := T) hfr hi (by omega) hT
      (n := n) (m := m) (t := s1) hno1 hs1a (by omega) hs1v
    cases h2 : lastVisit s (w (i + 1)) (m + 1) (k + 1) with
    | none =>
      -- no middle visit in the second gap: `second_transit_leaves` again
      have hno2v : ∀ t, m + 1 < t → t < k + 1 → (run s t).pos ≠ w (i + 1) :=
        fun t ht1 ht2 => lastVisit_none h2 t ht1 ht2
      have hnoz : ∀ j, m + 2 < j → j < k + 2 → (run s j).pos ≠ w (i + 2) := by
        intro j hj1 hj2 hpos
        have hjk : j ≠ k := by
          intro h; rw [h] at hpos
          exact hnz (hpos.symm.trans (congrArg Prod.fst hα3))
        have hjk1 : j ≠ k + 1 := by
          intro h; rw [h] at hpos
          exact hnv (hpos.symm.trans (congrArg Prod.snd hα3))
        have hjz := z_visit_forces_v (s := s) (T := T) hfr hi hiL hT
          (t := j) (by omega) hpos
        rcases hjz with h | h
        · exact hno2v (j - 1) (by omega) (by omega) h
        · exact hno2v (j + 1) (by omega) (by omega) h
      exact False.elim ((second_transit_leaves (s := s) (T := T)
        (p := w (i + 1)) (z := w (i + 2)) (z' := w (i + 3))
        (a := m + 1) (b := k + 1) (by omega) hm1
        (by rw [show m + 1 + 1 = m + 2 by omega]; exact hzm2)
        (by rw [show m + 1 + 2 = m + 3 by omega]; exact hzm3)
        (congrArg Prod.snd hα3) hzk2 hneigh hnoz) (hT _))
    | some s3 =>
      -- a middle visit of the second gap: a second, distinct traversal of `(v,u)`
      obtain ⟨hs3a, hs3b, hs3v⟩ := lastVisit_some (s := s) (q := w (i + 1)) (a := m + 1)
        (b := k + 1) h2
      have hshape3 := mid_visit_shape (s := s) (T := T) hfr hi (by omega) hT
        (n := m) (m := k) (t := s3) hno2 hs3a (by omega) hs3v
      exact two_le_mult (α := (w (i + 1), w i)) (a := s1) (b := s3)
        (by omega)
        (by show ((run s s1).pos, (run s (s1 + 1)).pos) = (w (i + 1), w i)
            rw [hs1v, hshape1.2])
        (by show ((run s s3).pos, (run s (s3 + 1)).pos) = (w (i + 1), w i)
            rw [hs3v, hshape3.2])
        (by omega) (by omega)

/-! ## 8. The one-way form and the two frame instances -/

/-- **R2, one-way form.**  If the chain is never traversed backwards inside the
window (the one-way / no-return reading of a confined run), then every interior
chain arc has multiplicity at most two. -/
theorem chain_mult_le_two_of_oneway {s : State} {T : Point → Prop}
    {w : Nat → Point} {L i N : Nat} (hfr : ChainFrame T w L) (hinj : ChainInj w L)
    (hi : 1 ≤ i) (hiL : i + 3 ≤ L) (hT : ∀ t, T (run s t).pos)
    (hback : ∀ t, t < N → arcAt s t ≠ (w (i + 1), w i)) :
    mult s N (w i, w (i + 1)) ≤ 2 := by
  rcases chain_mult_le_two_or_back (s := s) hfr hinj hi hiL (N := N) hT with h | h
  · exact h
  · have hz := mult_zero_of_no_occ (s := s) (N := N) (α := (w (i + 1), w i)) hback
    omega

/-- **R2 for a figure-8 cycle.**  `w1` is one of the two cycles, cut open at the
junction. -/
theorem fig8_mult_le_two_or_back {s : State} {w1 : Nat → Point} {L1 : Nat}
    {w2 : Nat → Point} {L2 : Nat} {i N : Nat}
    (hfr : ChainFrame (Fig8 w1 L1 w2 L2) w1 L1) (hinj : ChainInj w1 L1)
    (hi : 1 ≤ i) (hiL : i + 3 ≤ L1)
    (hT : ∀ t, Fig8 w1 L1 w2 L2 (run s t).pos) :
    mult s N (w1 i, w1 (i + 1)) ≤ 2 ∨ 2 ≤ mult s N (w1 (i + 1), w1 i) :=
  chain_mult_le_two_or_back (s := s) hfr hinj hi hiL hT

/-- **R2 for a dumbbell arm.**  `p` is the bridge, or one of the two cycles cut
open at its hub. -/
theorem dumbbell_mult_le_two_or_back {s : State} {wa : Nat → Point} {La : Nat}
    {wb : Nat → Point} {Lb : Nat} {p : Nat → Point} {Lp : Nat} {i N : Nat}
    (hfr : ChainFrame (Dumbbell wa La wb Lb p Lp) p Lp) (hinj : ChainInj p Lp)
    (hi : 1 ≤ i) (hiL : i + 3 ≤ Lp)
    (hT : ∀ t, Dumbbell wa La wb Lb p Lp (run s t).pos) :
    mult s N (p i, p (i + 1)) ≤ 2 ∨ 2 ≤ mult s N (p (i + 1), p i) :=
  chain_mult_le_two_or_back (s := s) hfr hinj hi hiL hT

/-! ## 9. Honest stratification

Proved above, purely in the kernel (imports: `Round62`, `Round68Chord`;
no `sorry`, no `axiom`, no `native_decide`, no Mathlib):

* the two non-theta rank-2 topologies (`Fig8`, `Dumbbell`), and the exact
  chain-frame degree condition they induce, transferred to the used graph
  (`ChainFrame_neigh`);
* the *geometric* separator that actually explains the numerics
  (`no_straight_passage`: a confined run cannot cross a straight degree-two
  cell, because the ant always turns) -- so a frame containing a straight cell
  admits no confined run at all;
* the forced corridor anatomy of a repeated traversal (`chain_exit_z`,
  `chain_exit_z'`, `mid_visit_shape`, `z_visit_forces_v`);
* **`chain_mult_le_two_or_back`**: `mult <= 2` on every interior chain arc,
  **or** the chain is traversed backwards at least twice -- i.e.
  `mult (u,v) >= 3  =>  2 <= mult (v,u)`;
* **`chain_mult_le_two_of_oneway`**: hence `mult <= 2` in the one-way reading.

The bound is therefore *complete in the shape the argument can reach*: the only
configuration that survives corridor rigidity is the one in which both gaps
between the three traversals contain a reverse transit of the chain, and then
the two reverse traversals are produced explicitly.  What is **not** proved, and
not claimed, is `mult (u,v) <= 2` **without** that alternative.  Corridor
rigidity cannot give it: in the surviving configuration every directed corridor
around `u`, `v`, `z` sees an odd number of intermediate visits, so all four
demanded colour bits agree (`propext`-level bookkeeping, verified by hand) and
the obstruction is not local.  Numerically the surviving configuration never
occurs -- on every pure non-theta rank-2 frame tested the maximum directed-arc
multiplicity is 2, and the reason is global: frames with a straight cell eject
the ant within two steps, and the two-4-cycle figure-8 within ten.  Closing the
last case therefore needs the escape analysis (obligation R2'), not another
corridor lemma.
-/

end LangtonsAnt.Round69
