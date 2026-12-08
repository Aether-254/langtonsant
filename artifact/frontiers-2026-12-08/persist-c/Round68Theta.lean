/-
  Round68Theta.lean -- Round 68 kernel contribution (track C).

  Goal of this round: *weaken* the one-way door hypothesis of
  `Round67.mult_le_three_of_theta_escape` as far as the kernel proof actually
  needs it, and thereby provide the bridge toward the unconditional
  `r(used) = 2  ==>  mult <= 3` target.

  What Round 67 proves (`mult_le_three_of_theta_escape`):

      (frame)  every used edge at a theta cell is a theta edge or leaves Theta
      (door)   `honeway : forall t, Not (Theta pos_t) -> Theta pos_{t+1} -> False`
      ==>      mult s N (u,v) <= 3.

  The door is used in exactly one place: `inside_of_later` propagates
  `Theta`-membership *backwards* from the last of the four consecutive chord
  traversals `t4` to every earlier time.  That backward propagation only ever
  inspects steps strictly before `t4`, and `t4 < N` (the four traversals are
  within the first `N` steps).  Hence the door is only needed up to time `N`,
  *not* for all time:

      (door_N)  forall t, t < N -> Not (Theta pos_t) -> Theta pos_{t+1} -> False.

  This is a **strictly weaker** hypothesis than Round 67's unbounded door, and
  it is exactly the form a cycle-rank argument gives when it is only applied
  to the finite window `[0,N)` of the trajectory that `mult s N` counts.

  New theorems (all pure kernel, no `sorry`, no `axiom`, no `native_decide`,
  no Mathlib):

  1. `outside_forever_bounded` / `inside_of_later_bounded`
       Time-bounded forms of Round 67's membership-propagation lemmas: the
       door only needs to hold for `t < M`.

  2. `usedEdgeUpTo` / `trajectory_usedEdgeUpTo`
       The finite-window used graph: an edge is "used up to `N`" if some step
       `t < N` traces it (in either orientation).

  3. `mult_le_three_of_theta_escape_bounded`
       The main theorem: the Round-67 theta bound with the door weakened to
       the finite window `[0,N)`.

  4. `honeway_of_edge_door_bounded`
       The *static* finite-window door (`no used edge up to N goes from
       outside Theta into Theta`) implies the dynamic door up to `N`.

  5. `mult_le_three_of_theta_door_bounded`
       The static finite-window form, which is the statement obligation (R1)
       of the Round-67 handoff feeds into: `r(used) = 2` over `[0,N)` implies
       no re-entering edge up to `N`.

  Honest stratification: the door is still an explicit hypothesis here, only
  weakened from "forever" to "up to N".  Deriving `door_N` from the cycle rank
  of the finite used graph is obligation (R1) and is *not* proved in this file.
-/
import Round67

namespace LangtonsAnt.Round68

open LangtonsAnt
open LangtonsAnt.Round62
open LangtonsAnt.Round63
open LangtonsAnt.Round67

/-! ## 1. Time-bounded one-way door propagation -/

/-- **Bounded escape permanence.**  If no step `t < M` re-enters `T` from
outside `T`, then from any `t` with `t <= t' <= M`, being outside `T` at `t`
implies being outside `T` at `t'`.  This is `Round67.outside_forever` with the
door restricted to the finite horizon `M`. -/
theorem outside_forever_bounded (s : State) {T : Point → Prop} (M : Nat)
    (honeway : ∀ t, t < M → ¬ T (run s t).pos → T (run s (t + 1)).pos → False) :
    ∀ t t', t ≤ t' → t' ≤ M → ¬ T (run s t).pos → ¬ T (run s t').pos := by
  intro t t' htt ht'M
  induction t' with
  | zero =>
    intro h
    have ht0 : t = 0 := by omega
    subst ht0
    exact h
  | succ n ih =>
    intro hout
    by_cases hn : t ≤ n
    · have hnM : n < M := by omega
      exact honeway n hnM (ih hn (by omega) hout)
    · have htn : t = n + 1 := by omega
      subst htn
      exact hout

/-- **Bounded backward membership.**  Membership in `T` propagates backwards in
time up to the horizon `M`, using only door instances `t < M`. -/
theorem inside_of_later_bounded (s : State) {T : Point → Prop} (M : Nat)
    (honeway : ∀ t, t < M → ¬ T (run s t).pos → T (run s (t + 1)).pos → False)
    {t t' : Nat} (htt : t ≤ t') (ht'M : t' ≤ M) (hT : T (run s t').pos) :
    T (run s t).pos := by
  by_cases h : T (run s t).pos
  · exact h
  · exact absurd hT (outside_forever_bounded s M honeway t t' htt ht'M h)

/-! ## 2. The finite-window used graph -/

/-- The undirected edge `{x,y}` is used by some step strictly before `N`. -/
def usedEdgeUpTo (s : State) (N : Nat) (x y : Point) : Prop :=
  (∃ t, t < N ∧ arcAt s t = (x, y)) ∨ (∃ t, t < N ∧ arcAt s t = (y, x))

/-- Every step `t < N` is an edge of the finite-window used graph. -/
theorem trajectory_usedEdgeUpTo (s : State) (N : Nat) (n : Nat) (hn : n < N) :
    usedEdgeUpTo s N ((run s n).pos) ((run s (n + 1)).pos) :=
  Or.inl ⟨n, hn, rfl⟩

/-- The static finite-window door implies the dynamic door up to `N`. -/
theorem honeway_of_edge_door_bounded (s : State) (N : Nat) {w1 w2 : Nat → Point}
    {L1 L2 : Nat}
    (hdoor : ∀ x y, ¬ Theta w1 w2 L1 L2 x → Theta w1 w2 L1 L2 y →
      ¬ usedEdgeUpTo s N x y) :
    ∀ t, t < N → ¬ Theta w1 w2 L1 L2 (run s t).pos →
      Theta w1 w2 L1 L2 (run s (t + 1)).pos → False :=
  fun t ht h1 h2 => hdoor _ _ h1 h2 (trajectory_usedEdgeUpTo s N t ht)

/-! ## 3. Main theorem: the theta bound with a finite-horizon door -/

/-- **`mult <= 3` on a theta that may be escaped, with the one-way door only
required up to time `N`.**

Identical frame to `Round67.mult_le_three_of_theta_escape`, but the door is
`forall t, t < N -> Not (Theta pos_t) -> Theta pos_{t+1} -> False` instead of
the unbounded `forall t, ...`.  This is a strictly weaker hypothesis: the proof
only ever propagates membership backwards from the last chord traversal `t4`,
and `t4 < N`. -/
theorem mult_le_three_of_theta_escape_bounded (s : State) (N : Nat) {u v : Point}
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
    (honeway : ∀ t, t < N →
      ¬ Theta w1 w2 L1 L2 (run s t).pos → Theta w1 w2 L1 L2 (run s (t + 1)).pos →
      False) :
    mult s N (u, v) ≤ 3 := by
  by_cases hle : mult s N (u, v) ≤ 3
  · exact hle
  · exfalso
    have h4 : 4 ≤ mult s N (u, v) := by omega
    obtain ⟨t1, t2, t3, t4, h12, h23, h34, h4N, hα1, hα2, hα3, hα4, hn1, hn2, hn3⟩ :=
      exists_consecutive_quad_of_count_ge_four s N (u, v) h4
    have g12 : 3 ≤ t2 - t1 := three_le_alpha_gap s h12 hα1 hα2
    have g23 : 3 ≤ t3 - t2 := three_le_alpha_gap s h23 hα2 hα3
    have g34 : 3 ≤ t4 - t3 := three_le_alpha_gap s h34 hα3 hα4
    -- membership in the theta propagates backwards from the last traversal
    have hT4 : Theta w1 w2 L1 L2 (run s t4).pos := by
      have hu0 : (run s t4).pos = u := congrArg Prod.fst hα4
      have hu : (run s t4).pos = w1 (L1 + 1) := hu0.trans h1u.symm
      rw [hu]
      exact theta_left (by omega)
    have hTall : ∀ t, t ≤ t4 → Theta w1 w2 L1 L2 (run s t).pos :=
      fun t ht => inside_of_later_bounded s N honeway ht (by omega) hT4
    have gap1 := gap_route_theta s h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1
      hdeg_u hdeg_v hchain1 hchain2 h12 hα1 hα2 hn1
      (fun t _ ht => hTall t (by omega))
    have gap2 := gap_route_theta s h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1
      hdeg_u hdeg_v hchain1 hchain2 h23 hα2 hα3 hn2
      (fun t _ ht => hTall t (by omega))
    have gap3 := gap_route_theta s h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1
      hdeg_u hdeg_v hchain1 hchain2 h34 hα3 hα4 hn3
      (fun t _ ht => hTall t (by omega))
    rcases gap1 with ⟨e1, p1⟩ | ⟨e1, p1⟩ <;>
      rcases gap2 with ⟨e2, p2⟩ | ⟨e2, p2⟩ <;>
      rcases gap3 with ⟨e3, p3⟩ | ⟨e3, p3⟩
    · -- w1, w1, _ : two same-branch gaps at the start
      exact two_gaps_same_branch_false_escape s hchain1 hinj1 h10 hL1 e1 p1
        (congrArg Prod.snd hα2) (p2 1 (by omega))
        (hTall _ (by omega)) (hTall _ (by omega))
    · -- w1, w1, w2
      exact two_gaps_same_branch_false_escape s hchain1 hinj1 h10 hL1 e1 p1
        (congrArg Prod.snd hα2) (p2 1 (by omega))
        (hTall _ (by omega)) (hTall _ (by omega))
    · -- w1, w2, w1 : alternating
      exact alternating_branch_false_escape s hchain1 hinj1 hdisj2 h10 h20 hL1
        e1 p1 e2 p2 (congrArg Prod.snd hα3) (p3 1 (by omega))
        (hTall _ (by omega)) (hTall _ (by omega))
    · -- w1, w2, w2 : two same-branch gaps at the end
      exact two_gaps_same_branch_false_escape s hchain2 hinj2 h20 hL2 e2 p2
        (congrArg Prod.snd hα3) (p3 1 (by omega))
        (hTall _ (by omega)) (hTall _ (by omega))
    · -- w2, w1, w1
      exact two_gaps_same_branch_false_escape s hchain1 hinj1 h10 hL1 e2 p2
        (congrArg Prod.snd hα3) (p3 1 (by omega))
        (hTall _ (by omega)) (hTall _ (by omega))
    · -- w2, w1, w2 : alternating
      exact alternating_branch_false_escape s hchain2 hinj2 hdisj1 h20 h10 hL2
        e1 p1 e2 p2 (congrArg Prod.snd hα3) (p3 1 (by omega))
        (hTall _ (by omega)) (hTall _ (by omega))
    · -- w2, w2, w1 : two same-branch gaps at the start
      exact two_gaps_same_branch_false_escape s hchain2 hinj2 h20 hL2 e1 p1
        (congrArg Prod.snd hα2) (p2 1 (by omega))
        (hTall _ (by omega)) (hTall _ (by omega))
    · -- w2, w2, w2
      exact two_gaps_same_branch_false_escape s hchain2 hinj2 h20 hL2 e1 p1
        (congrArg Prod.snd hα2) (p2 1 (by omega))
        (hTall _ (by omega)) (hTall _ (by omega))

/-! ## 4. Static finite-window door form -/

/-- **Static finite-window form of the escape-frame theta bound.**

The door is `hdoor : no used edge up to N goes from outside Theta into Theta`.
This is the exact statement obligation (R1) of the Round-67 handoff feeds into:
`r(used) = 2` over `[0,N)` forces no such re-entering edge up to `N`. -/
theorem mult_le_three_of_theta_door_bounded (s : State) (N : Nat) {u v : Point}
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
    (hdoor : ∀ x y, ¬ Theta w1 w2 L1 L2 x → Theta w1 w2 L1 L2 y →
      ¬ usedEdgeUpTo s N x y) :
    mult s N (u, v) ≤ 3 :=
  mult_le_three_of_theta_escape_bounded s N h10 h1u h20 h2u hL1 hL2 hinj1 hinj2
    hdisj2 hdisj1 hdeg_u hdeg_v hchain1 hchain2
    (honeway_of_edge_door_bounded s N hdoor)

end LangtonsAnt.Round68
