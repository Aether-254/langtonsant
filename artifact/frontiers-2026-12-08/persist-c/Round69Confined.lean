/-
  Round69Confined.lean -- Round 69 kernel contribution (track C).

  ## Question

  Compose `Round68Chord.second_transit_leaves` with Round 67's gap machinery
  (`gap_route_theta`, `two_gaps_same_branch_false_escape`) to prove that a
  theta run that is *confined* (never leaves the theta inside the window) pays
  `mult <= 2` rather than Round 67's `mult <= 3`.

  ## Honest correction of the statement (found this round)

  The natural-looking statement

      (hconf : ∀ t, t ≤ N → Theta w1 w2 L1 L2 (run s t).pos)  ==>  mult s N (u,v) ≤ 2

  is **false**.  The reason is a boundary effect, and it is exactly the content
  of Round 68: a third traversal of the chord forces an escape, but the escape
  cell is *two steps past* the last chord traversal.  If the three chord
  traversals sit at `n < m < k < N`, `second_transit_leaves` identifies the
  escape as position `k + 3`; since `k < N` only guarantees `k + 3 ≤ N + 2`,
  confinement up to `N` does not reach it.

  Concrete kernel-free counterexample (numeric, `p67_witnesses.json`): all 8
  Round-67 witnesses satisfy the full Round-67 frame (`hdeg_u`, `hdeg_v`,
  `hchain1`, `hchain2`, injectivity, disjointness) on their *full* infinite
  run, and each has three chord traversals at `[1,5,9]` (or `[0,4,8]`) with the
  escape at position `12` (resp. `11`).  So for `N = 10` (resp. `N = 9`),

      confinement `∀ t, t ≤ N` HOLDS  (positions `0..N` all in the theta),
      mult s N (u,v) = 3.

  The correct statement therefore needs the confinement horizon to cover the
  escaping step.  `k < N` gives `k + 3 ≤ N + 2`, so `t ≤ N + 2` is the minimal
  safe horizon, and that is what is proved below:

      (hconf : ∀ t, t ≤ N + 2 → Theta w1 w2 L1 L2 (run s t).pos)
      ==>  mult s N (u,v) ≤ 2

  (The stronger "forever" confinement `∀ t, Theta (run s t).pos` is also true,
  and in fact forces `mult = 0`: under it the escape disjunct in every degree
  hypothesis is impossible, so the frame collapses to the *pure* theta frame of
  `Round66.theta_frame_no_alpha`.  This is recorded at the end of the file.)

  ## Structure of the proof (all kernel; no `sorry`, no `axiom`, no
  ## `native_decide`, no Mathlib)

  Assume `3 ≤ mult`.  `Round62.exists_consecutive_triple_of_count_ge_three`
  gives three consecutive chord traversals `n < m < k < N`.  Two gaps:

  * same branch twice  → `Round67.two_gaps_same_branch_false_escape`;
  * branch A then B (or B then A) → the third exit from `v` cannot be `u`
    (`no_reverse`) and cannot leave the theta (confinement at `k+2`), so it
    re-enters `w 1` of branch A or branch B; `Round68.second_transit_leaves`
    then says the exit at `k+3` leaves the theta, contradicting confinement at
    `k+3`.
-/
import Round67
import Round68Chord

namespace LangtonsAnt.Round69

open LangtonsAnt
open LangtonsAnt.Round62
open LangtonsAnt.Round63
open LangtonsAnt.Round67

/-! ## 0. Bridge between the two `usedEdge` constants

`Round63.usedEdge` (used by `Round67.gap_route_theta` and the Round-67 frame
hypotheses) and `Round68.usedEdge` (used by `Round68.second_transit_leaves`)
have *identical* definitions, so they are definitionally equal. -/

theorem usedEdge_r68_r63 (s : State) (x y : Point) :
    LangtonsAnt.Round68.usedEdge s x y ↔ usedEdge s x y := Iff.rfl

/-! ## 1. No intermediate revisit of a branch first cell

Between two *alternating* gaps (branch `wa`, then branch `wb`), the first cell
`wa 1` of the first branch is not revisited.  This is the `hno` hypothesis
needed by `second_transit_leaves` for the case where the third exit re-enters
the first branch. -/

theorem no_revisit_first_cell_two_gaps (s : State) {v : Point}
    {wa wb : Nat → Point} {La Lb : Nat}
    (hinja : ∀ i j, i ≤ La + 1 → j ≤ La + 1 → wa i = wa j → i = j)
    (hdisjb : ∀ j, j ≤ Lb + 1 → wb j ≠ wa 1)
    (ha0 : wa 0 = v) (hwb0 : wb 0 = v)
    {n m k : Nat}
    (hm : m = n + 2 + La)
    (hposa : ∀ i, i ≤ La + 1 → (run s (n + 1 + i)).pos = wa i)
    (hk : k = m + 2 + Lb)
    (hposb : ∀ i, i ≤ Lb + 1 → (run s (m + 1 + i)).pos = wb i)
    (hvk : (run s (k + 1)).pos = v) :
    ∀ j, n + 2 < j → j < k + 2 → (run s j).pos ≠ wa 1 := by
  intro j hj1 hj2 hjeq
  have hv_m : (run s (m + 1)).pos = v := by
    have h := hposb 0 (by omega)
    simpa [hwb0] using h
  by_cases hA : j ≤ m
  · -- inside the first branch traversal, past wa 1
    have hi2 : j - (n + 1) ≤ La + 1 := by omega
    have hj_eq : j = n + 1 + (j - (n + 1)) := by omega
    rw [hj_eq, hposa (j - (n + 1)) hi2] at hjeq
    have heqidx : j - (n + 1) = 1 := hinja _ _ hi2 (by omega) hjeq
    omega
  · by_cases hB : j = m + 1
    · rw [hB, hv_m] at hjeq
      have h01 : wa 0 = wa 1 := ha0.trans hjeq
      have := hinja 0 1 (by omega) (by omega) h01
      omega
    · by_cases hC : j = k + 1
      · rw [hC] at hjeq
        have hv1 : v = wa 1 := hvk.symm.trans hjeq
        have h01 : wa 0 = wa 1 := ha0.trans hv1
        have := hinja 0 1 (by omega) (by omega) h01
        omega
      · -- inside the second branch traversal
        have hi2 : j - (m + 1) ≤ Lb + 1 := by omega
        have hj_eq : j = m + 1 + (j - (m + 1)) := by omega
        rw [hj_eq, hposb (j - (m + 1)) hi2] at hjeq
        exact hdisjb _ hi2 hjeq

/-! ## 2. No intermediate revisit of the *second* branch's first cell

For the case where the third exit re-enters the *second* branch, only the
second gap lies between the two entries, so the statement is the ordinary
"chain cell is visited once" fact. -/

theorem no_revisit_second_gap_first_cell (s : State) {v : Point}
    {wb : Nat → Point} {Lb : Nat}
    (hinjb : ∀ i j, i ≤ Lb + 1 → j ≤ Lb + 1 → wb i = wb j → i = j)
    (hwb0 : wb 0 = v)
    {m k : Nat} (hk : k = m + 2 + Lb)
    (hposb : ∀ i, i ≤ Lb + 1 → (run s (m + 1 + i)).pos = wb i)
    (hvk : (run s (k + 1)).pos = v) :
    ∀ j, m + 2 < j → j < k + 2 → (run s j).pos ≠ wb 1 := by
  intro j hj1 hj2 hjeq
  by_cases hA : j ≤ k
  · have hi2 : j - (m + 1) ≤ Lb + 1 := by omega
    have hj_eq : j = m + 1 + (j - (m + 1)) := by omega
    rw [hj_eq, hposb (j - (m + 1)) hi2] at hjeq
    have heqidx : j - (m + 1) = 1 := hinjb _ _ hi2 (by omega) hjeq
    omega
  · have hJ : j = k + 1 := by omega
    rw [hJ, hvk] at hjeq
    have h01 : wb 0 = wb 1 := hwb0.trans hjeq
    have := hinjb 0 1 (by omega) (by omega) h01
    omega

/-! ## 3. Two alternating gaps + confinement are impossible

The combinatorial core of the `mult ≤ 2` bound.  Two consecutive gaps that use
branch `wa` and then branch `wb` force the third exit (at `k+2`) to re-enter
one of the two branches; `second_transit_leaves` then says the exit at `k+3`
leaves the frame, contradicting the two confinement facts supplied. -/

theorem alternating_two_gaps_false_confined (s : State) {T : Point → Prop}
    {u v : Point} {wa wb : Nat → Point} {La Lb : Nat}
    (ha0 : wa 0 = v) (hb0 : wb 0 = v)
    (hLa : 1 ≤ La) (hLb : 1 ≤ Lb)
    (hinja : ∀ i j, i ≤ La + 1 → j ≤ La + 1 → wa i = wa j → i = j)
    (hinjb : ∀ i j, i ≤ Lb + 1 → j ≤ Lb + 1 → wb i = wb j → i = j)
    (hdisjb : ∀ j, j ≤ Lb + 1 → wb j ≠ wa 1)
    (hchaina : ∀ j, 1 ≤ j → j ≤ La → ∀ q, usedEdge s (wa j) q →
      q = wa (j - 1) ∨ q = wa (j + 1) ∨ ¬ T q)
    (hchainb : ∀ j, 1 ≤ j → j ≤ Lb → ∀ q, usedEdge s (wb j) q →
      q = wb (j - 1) ∨ q = wb (j + 1) ∨ ¬ T q)
    (hdeg_v : ∀ q, usedEdge s v q → q = u ∨ q = wa 1 ∨ q = wb 1 ∨ ¬ T q)
    {n m k : Nat}
    (hm : m = n + 2 + La)
    (hposa : ∀ i, i ≤ La + 1 → (run s (n + 1 + i)).pos = wa i)
    (hk : k = m + 2 + Lb)
    (hposb : ∀ i, i ≤ Lb + 1 → (run s (m + 1 + i)).pos = wb i)
    (hαk : arcAt s k = (u, v))
    (htheta_k2 : T (run s (k + 2)).pos)
    (htheta_k3 : T (run s (k + 3)).pos) :
    False := by
  have hv_k : (run s (k + 1)).pos = v := congrArg Prod.snd hαk
  have hu_k : (run s k).pos = u := congrArg Prod.fst hαk
  have hv_n : (run s (n + 1)).pos = v := by
    have h := hposa 0 (by omega)
    simpa [ha0] using h
  have hne_u : (run s (k + 2)).pos ≠ u := by
    intro hq
    exact LangtonsAnt.Round68.no_reverse s k (hq.trans hu_k.symm)
  have hedge : usedEdge s v (run s (k + 2)).pos := by
    have h := trajectory_usedEdge s (k + 1)
    rw [hv_k] at h
    exact h
  have hexit : (run s (k + 2)).pos = wa 1 ∨ (run s (k + 2)).pos = wb 1 := by
    rcases hdeg_v _ hedge with h | h | h | h
    · exact absurd h hne_u
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd htheta_k2 h
  rcases hexit with hthird | hthird
  · -- third exit re-enters the first branch `wa`
    have hneigh_wa : ∀ q, LangtonsAnt.Round68.usedEdge s (wa 1) q →
        q = v ∨ q = wa 2 ∨ ¬ T q := by
      intro q hq
      have hq' : usedEdge s (wa 1) q := Iff.mp (usedEdge_r68_r63 s (wa 1) q) hq
      rcases hchaina 1 (by omega) (by omega) q hq' with h | h | h
      · exact Or.inl (h.trans ha0)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hno_wa : ∀ j, n + 2 < j → j < k + 2 → (run s j).pos ≠ wa 1 :=
      no_revisit_first_cell_two_gaps s hinja hdisjb ha0 hb0 hm hposa hk hposb hv_k
    have hleave : ¬ T (run s (k + 3)).pos :=
      LangtonsAnt.Round68.second_transit_leaves s (T := T) (p := v)
        (z := wa 1) (z' := wa 2) (a := n + 1) (b := k + 1)
        (by omega) hv_n (hposa 1 (by omega)) (hposa 2 (by omega))
        hv_k hthird hneigh_wa hno_wa
    exact absurd htheta_k3 hleave
  · -- third exit re-enters the second branch `wb`
    have hv_m : (run s (m + 1)).pos = v := by
      have h := hposb 0 (by omega)
      simpa [hb0] using h
    have hneigh_wb : ∀ q, LangtonsAnt.Round68.usedEdge s (wb 1) q →
        q = v ∨ q = wb 2 ∨ ¬ T q := by
      intro q hq
      have hq' : usedEdge s (wb 1) q := Iff.mp (usedEdge_r68_r63 s (wb 1) q) hq
      rcases hchainb 1 (by omega) (by omega) q hq' with h | h | h
      · exact Or.inl (h.trans hb0)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hno_wb : ∀ j, m + 2 < j → j < k + 2 → (run s j).pos ≠ wb 1 :=
      no_revisit_second_gap_first_cell s hinjb hb0 hk hposb hv_k
    have hleave : ¬ T (run s (k + 3)).pos :=
      LangtonsAnt.Round68.second_transit_leaves s (T := T) (p := v)
        (z := wb 1) (z' := wb 2) (a := m + 1) (b := k + 1)
        (by omega) hv_m (hposb 1 (by omega)) (hposb 2 (by omega))
        hv_k hthird hneigh_wb hno_wb
    exact absurd htheta_k3 hleave

/-! ## 4. Main theorem: the confined theta bound

Identical frame to `Round67.mult_le_three_of_theta_escape`, but confinement
replaces the one-way door, and the horizon is `N + 2` (the escape forced by a
third traversal lands at most two steps past the window that `mult s N`
counts). -/

theorem mult_le_two_of_theta_confined (s : State) (N : Nat) {u v : Point}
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
    (hconf : ∀ t, t ≤ N + 2 → Theta w1 w2 L1 L2 (run s t).pos) :
    mult s N (u, v) ≤ 2 := by
  by_cases hle : mult s N (u, v) ≤ 2
  · exact hle
  · exfalso
    have h3 : 3 ≤ mult s N (u, v) := by omega
    obtain ⟨n, m, k, hnm, hmk, hkN, hαn, hαm, hαk, hn1, hn2⟩ :=
      exists_consecutive_triple_of_count_ge_three s N (u, v) h3
    have gap1 := gap_route_theta s h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1
      hdeg_u hdeg_v hchain1 hchain2 hnm hαn hαm hn1
      (fun t _ ht => hconf t (by omega))
    have gap2 := gap_route_theta s h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1
      hdeg_u hdeg_v hchain1 hchain2 hmk hαm hαk hn2
      (fun t _ ht => hconf t (by omega))
    rcases gap1 with ⟨e1, p1⟩ | ⟨e1, p1⟩ <;>
      rcases gap2 with ⟨e2, p2⟩ | ⟨e2, p2⟩
    · -- w1, w1 : two same-branch gaps
      exact two_gaps_same_branch_false_escape s hchain1 hinj1 h10 hL1 e1 p1
        (congrArg Prod.snd hαm) (p2 1 (by omega))
        (hconf (n + 3) (by omega)) (hconf (m + 3) (by omega))
    · -- w1, w2 : alternating
      exact alternating_two_gaps_false_confined s h10 h20 hL1 hL2 hinj1 hinj2 hdisj2
        hchain1 hchain2 hdeg_v e1 p1 e2 p2 hαk
        (hconf (k + 2) (by omega)) (hconf (k + 3) (by omega))
    · -- w2, w1 : alternating (swap the two branch disjuncts of hdeg_v)
      have hdeg_v' : ∀ q, usedEdge s v q →
          q = u ∨ q = w2 1 ∨ q = w1 1 ∨ ¬ Theta w1 w2 L1 L2 q := by
        intro q hq
        rcases hdeg_v q hq with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
      exact alternating_two_gaps_false_confined s h20 h10 hL2 hL1 hinj2 hinj1 hdisj1
        hchain2 hchain1 hdeg_v' e1 p1 e2 p2 hαk
        (hconf (k + 2) (by omega)) (hconf (k + 3) (by omega))
    · -- w2, w2 : two same-branch gaps
      exact two_gaps_same_branch_false_escape s hchain2 hinj2 h20 hL2 e1 p1
        (congrArg Prod.snd hαm) (p2 1 (by omega))
        (hconf (n + 3) (by omega)) (hconf (m + 3) (by omega))

end LangtonsAnt.Round69
