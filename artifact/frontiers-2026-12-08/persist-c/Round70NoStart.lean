/-
  Round70NoStart.lean -- Round 70 (track C): drop the `hstart` hypothesis.

  `Round69Rank.mult_le_three_of_rank_le_two` still carries the hypothesis

      `hstart : Theta (run s 0).pos`   (the ant starts inside the theta).

  The only reason `hstart` is needed is the backward propagation in Round 68:
  `Round68Theta` consumes the one-way door for *every* `t < N`, so its proof
  needs `Theta (run s 0).pos` to seed the backward induction.  But a first
  entry into `Theta` from outside (at some time `t0 > 0`) is *not* a re-entry:
  the dynamic one-way door only ever has to hold **after** the first visit `t0`.

  This file proves:

  1. `outside_forever_bounded_after` / `inside_of_later_bounded_after`
       Time-bounded membership propagation that only needs the door for
       `t0 ≤ t < M`.

  2. `honeway_after_of_rank_le_two`
       The **post-`t0`** dynamic one-way door, derived *unconditionally* from
       `rUsedUpTo s N ≤ 2` by the gate `rank_ge_three_of_theta_reentry` (no
       `hstart`): for any `t0 ≤ t < N`, a step from outside `Theta` back into
       it would be a re-entry after an exit, forcing rank ≥ 3.

  3. `mult_le_three_of_theta_escape_after`
       A sharpened escape engine where the door is only required after `t0`
       (the first visit), while the trajectory may start outside the theta.

  4. `mult_le_three_of_rank_le_two_nostart`
       The composition: `rUsedUpTo s N ≤ 2 ==> mult s N (u,v) ≤ 3` **without**
       `hstart`.

  Pure Lean 4 kernel only: no `sorry`, no `axiom`, no `native_decide`, no
  Mathlib.  The only new witness is the *least* `Theta`-visit `t0`, obtained
  constructively from `exists_least_of_exists`; its existence follows from
  `hθE` (the chord is used, so one of its two `Theta` endpoints is visited
  within `[0,N)`).
-/
import r69_rank_theta

namespace LangtonsAnt.Round70

open LangtonsAnt
open LangtonsAnt.Round62
open LangtonsAnt.Round63
open LangtonsAnt.Round67
open LangtonsAnt.Round69
open Classical

/-! ## 1. Membership propagation from a lower bound `t0` -/

/-- **Bounded escape permanence after `t0`.**  If no step `t` with `t0 ≤ t < M`
re-enters `T` from outside `T`, then from any `t0 ≤ t ≤ t' ≤ M`, being outside
`T` at `t` implies being outside `T` at `t'`. -/
theorem outside_forever_bounded_after (s : State) {T : Point → Prop} (t0 M : Nat)
    (honeway : ∀ t, t0 ≤ t → t < M → ¬ T (run s t).pos → T (run s (t + 1)).pos → False) :
    ∀ t t', t0 ≤ t → t ≤ t' → t' ≤ M → ¬ T (run s t).pos → ¬ T (run s t').pos := by
  intro t t' ht0t htt' ht'M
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
      have htn0 : t0 ≤ n := by omega
      exact honeway n htn0 hnM (ih hn (by omega) hout)
    · have htn : t = n + 1 := by omega
      subst htn
      exact hout

/-- **Bounded backward membership after `t0`.**  Membership in `T` propagates
backwards in time from `t'` down to any `t` with `t0 ≤ t`, using only door
instances `t0 ≤ t < M`. -/
theorem inside_of_later_bounded_after (s : State) {T : Point → Prop} (t0 M : Nat)
    (honeway : ∀ t, t0 ≤ t → t < M → ¬ T (run s t).pos → T (run s (t + 1)).pos → False)
    {t t' : Nat} (ht0t : t0 ≤ t) (htt' : t ≤ t') (ht'M : t' < M) (hT : T (run s t').pos) :
    T (run s t).pos := by
  by_cases h : T (run s t).pos
  · exact h
  · exact absurd hT (outside_forever_bounded_after s t0 M honeway t t' ht0t htt' (by omega) h)

/-! ## 2. The post-`t0` one-way door from `rUsedUpTo ≤ 2` -/

/-- **The dynamic one-way door after the first visit `t0` follows from
`rUsedUpTo s N ≤ 2`** (no `hstart`).  A step from outside the theta back into
it at some time `t0 ≤ t < N` would be a re-entry after an exit (the exit is the
greatest `Theta`-visit in `[t0, t]`, which exists because `t0` is a visit), and
the gate `rank_ge_three_of_theta_reentry` forbids that. -/
theorem honeway_after_of_rank_le_two (s : State) (N : Nat)
    {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = w2 0) (h1u : w1 (L1 + 1) = w2 (L2 + 1))
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hcross : ∀ i, i ≤ L1 + 1 → ∀ j, j ≤ L2 + 1 → w1 i = w2 j →
      (i = 0 ∧ j = 0) ∨ (i = L1 + 1 ∧ j = L2 + 1))
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hθE : ∀ e ∈ thetaEdgeList w1 w2 L1 L2, arcUsedUpTo s N e)
    (t0 : Nat) (ht0θ : Theta w1 w2 L1 L2 (run s t0).pos)
    (hrank : rUsedUpTo s N ≤ 2) :
    ∀ t, t0 ≤ t → t < N → ¬ Theta w1 w2 L1 L2 (run s t).pos →
      Theta w1 w2 L1 L2 (run s (t + 1)).pos → False := by
  intro t ht0t htN hout' hin
  obtain ⟨tEx, htExle, htExP, hmax⟩ :=
    exists_greatest_le (P := fun k => t0 ≤ k ∧ Theta w1 w2 L1 L2 (run s k).pos) t
      ⟨t0, ht0t, ⟨Nat.le_refl t0, ht0θ⟩⟩
  have htEx0 : t0 ≤ tEx := htExP.1
  have htExθ : Theta w1 w2 L1 L2 (run s tEx).pos := htExP.2
  have htExt : tEx < t := by
    rcases Nat.lt_or_ge tEx t with h | h
    · exact h
    · have hte : tEx = t := by omega
      rw [hte] at htExθ
      exact absurd htExθ hout'
  have houtW : ∀ k, tEx < k → k ≤ t → ¬ Theta w1 w2 L1 L2 (run s k).pos := by
    intro k hk hkle hθ
    have hkt0 : t0 ≤ k := by omega
    exact absurd (hmax k hkle ⟨hkt0, hθ⟩) (by omega)
  have h3 := rank_ge_three_of_theta_reentry (s := s) (N := N) h10 h1u hL1 hL2
    hinj1 hinj2 hcross hdisj2 hθE (tEx := tEx) (tRe := t) (by omega) (by omega)
    htExt htExθ (fun hq => houtW (tEx + 1) (by omega) (by omega) hq) hout' hin houtW
  omega

/-! ## 3. The sharpened escape engine (door only after `t0`) -/

/-- **`mult ≤ 3` on a theta whose first visit is at time `t0`.**

Identical frame to `Round68Theta.mult_le_three_of_theta_escape_bounded`, except
that the one-way door is only required for `t0 ≤ t < N` (after the first visit
`t0`), and the ant need not start inside the theta.  The four chord traversals
all happen at `Theta` cells, hence at or after `t0`; backward propagation from
the last traversal `t4` only needs to reach back to `t0`. -/
theorem mult_le_three_of_theta_escape_after (s : State) (N : Nat) (t0 : Nat)
    {u v : Point} {w1 w2 : Nat → Point} {L1 L2 : Nat}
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
    (hfirst : ∀ t, t < t0 → ¬ Theta w1 w2 L1 L2 (run s t).pos)
    (hdoor : ∀ t, t0 ≤ t → t < N →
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
    -- every chord traversal is a Theta visit, hence at or after t0
    have hT1 : Theta w1 w2 L1 L2 (run s t1).pos := by
      have hu0 : (run s t1).pos = u := congrArg Prod.fst hα1
      have hu : (run s t1).pos = w1 (L1 + 1) := hu0.trans h1u.symm
      rw [hu]
      exact theta_left (by omega)
    have ht0t1 : t0 ≤ t1 := by
      by_cases h : t0 ≤ t1
      · exact h
      · exfalso
        have h1lt : t1 < t0 := by omega
        exact absurd hT1 (hfirst t1 h1lt)
    have hT4 : Theta w1 w2 L1 L2 (run s t4).pos := by
      have hu0 : (run s t4).pos = u := congrArg Prod.fst hα4
      have hu : (run s t4).pos = w1 (L1 + 1) := hu0.trans h1u.symm
      rw [hu]
      exact theta_left (by omega)
    have ht0t4 : t0 ≤ t4 := by omega
    -- membership propagates backwards from t4 down to t0
    have hTall : ∀ t, t0 ≤ t → t ≤ t4 → Theta w1 w2 L1 L2 (run s t).pos :=
      fun t ht0t ht4 => inside_of_later_bounded_after s t0 N hdoor ht0t ht4 (by omega) hT4
    have gap1 := gap_route_theta s h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1
      hdeg_u hdeg_v hchain1 hchain2 h12 hα1 hα2 hn1
      (fun t hn hm => hTall t (by omega) (by omega))
    have gap2 := gap_route_theta s h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1
      hdeg_u hdeg_v hchain1 hchain2 h23 hα2 hα3 hn2
      (fun t hn hm => hTall t (by omega) (by omega))
    have gap3 := gap_route_theta s h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1
      hdeg_u hdeg_v hchain1 hchain2 h34 hα3 hα4 hn3
      (fun t hn hm => hTall t (by omega) (by omega))
    rcases gap1 with ⟨e1, p1⟩ | ⟨e1, p1⟩ <;>
      rcases gap2 with ⟨e2, p2⟩ | ⟨e2, p2⟩ <;>
      rcases gap3 with ⟨e3, p3⟩ | ⟨e3, p3⟩
    · -- w1, w1, _ : two same-branch gaps at the start
      exact two_gaps_same_branch_false_escape s hchain1 hinj1 h10 hL1 e1 p1
        (congrArg Prod.snd hα2) (p2 1 (by omega))
        (hTall _ (by omega) (by omega)) (hTall _ (by omega) (by omega))
    · -- w1, w1, w2
      exact two_gaps_same_branch_false_escape s hchain1 hinj1 h10 hL1 e1 p1
        (congrArg Prod.snd hα2) (p2 1 (by omega))
        (hTall _ (by omega) (by omega)) (hTall _ (by omega) (by omega))
    · -- w1, w2, w1 : alternating
      exact alternating_branch_false_escape s hchain1 hinj1 hdisj2 h10 h20 hL1
        e1 p1 e2 p2 (congrArg Prod.snd hα3) (p3 1 (by omega))
        (hTall _ (by omega) (by omega)) (hTall _ (by omega) (by omega))
    · -- w1, w2, w2 : two same-branch gaps at the end
      exact two_gaps_same_branch_false_escape s hchain2 hinj2 h20 hL2 e2 p2
        (congrArg Prod.snd hα3) (p3 1 (by omega))
        (hTall _ (by omega) (by omega)) (hTall _ (by omega) (by omega))
    · -- w2, w1, w1
      exact two_gaps_same_branch_false_escape s hchain1 hinj1 h10 hL1 e2 p2
        (congrArg Prod.snd hα3) (p3 1 (by omega))
        (hTall _ (by omega) (by omega)) (hTall _ (by omega) (by omega))
    · -- w2, w1, w2 : alternating
      exact alternating_branch_false_escape s hchain2 hinj2 hdisj1 h20 h10 hL2
        e1 p1 e2 p2 (congrArg Prod.snd hα3) (p3 1 (by omega))
        (hTall _ (by omega) (by omega)) (hTall _ (by omega) (by omega))
    · -- w2, w2, w1 : two same-branch gaps at the start
      exact two_gaps_same_branch_false_escape s hchain2 hinj2 h20 hL2 e1 p1
        (congrArg Prod.snd hα2) (p2 1 (by omega))
        (hTall _ (by omega) (by omega)) (hTall _ (by omega) (by omega))
    · -- w2, w2, w2
      exact two_gaps_same_branch_false_escape s hchain2 hinj2 h20 hL2 e1 p1
        (congrArg Prod.snd hα2) (p2 1 (by omega))
        (hTall _ (by omega) (by omega)) (hTall _ (by omega) (by omega))

/-! ## 4. The first Theta visit exists -/

/-- **The least `Theta`-visit is constructively available** once every theta
edge is used within `[0,N)`: the chord `{u,v}` is used, so one of its two
`Theta` endpoints is visited strictly before `N`. -/
theorem exists_least_theta_visit (s : State) (N : Nat)
    {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (hθE : ∀ e ∈ thetaEdgeList w1 w2 L1 L2, arcUsedUpTo s N e) :
    ∃ t0, Theta w1 w2 L1 L2 (run s t0).pos ∧
      ∀ t, t < t0 → ¬ Theta w1 w2 L1 L2 (run s t).pos := by
  have hchord : arcUsedUpTo s N (w1 (L1 + 1), w1 0) :=
    hθE (w1 (L1 + 1), w1 0) chord_mem
  have hexists : ∃ t, Theta w1 w2 L1 L2 (run s t).pos := by
    obtain ⟨t, htN, hse⟩ := hchord
    rw [sameEdge_iff] at hse
    rcases hse with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine ⟨t, ?_⟩
      have hp : (run s t).pos = w1 (L1 + 1) := e1
      rw [hp]
      exact theta_left (by omega)
    · refine ⟨t, ?_⟩
      have hp : (run s t).pos = w1 0 := e1
      rw [hp]
      exact theta_left (by omega)
  obtain ⟨t0, ht0θ, hfirst⟩ :=
    exists_least_of_exists (P := fun t => Theta w1 w2 L1 L2 (run s t).pos) hexists
  exact ⟨t0, ht0θ, hfirst⟩

/-! ## 5. Composition: `mult ≤ 3` from `rUsedUpTo ≤ 2`, with no `hstart` -/

/-- **Unconditional theta bound from cycle rank at most two (no `hstart`).**

Frame as in `Round68Theta.mult_le_three_of_theta_escape_bounded`, plus the
cycle-rank bound.  The ant may start anywhere: the first visit `t0` to the
theta is extracted from `hθE`, the post-`t0` door is derived from the rank bound
by the gate, and the sharpened engine gives `mult s N (u,v) ≤ 3`. -/
theorem mult_le_three_of_rank_le_two_nostart (s : State) (N : Nat) {u v : Point}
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
    (hcross : ∀ i, i ≤ L1 + 1 → ∀ j, j ≤ L2 + 1 → w1 i = w2 j →
      (i = 0 ∧ j = 0) ∨ (i = L1 + 1 ∧ j = L2 + 1))
    (hθE : ∀ e ∈ thetaEdgeList w1 w2 L1 L2, arcUsedUpTo s N e)
    (hrank : rUsedUpTo s N ≤ 2) :
    mult s N (u, v) ≤ 3 := by
  obtain ⟨t0, ht0θ, hfirst⟩ := exists_least_theta_visit s N hθE
  have hdoor := honeway_after_of_rank_le_two s N (h10.trans h20.symm) (h1u.trans h2u.symm)
    hL1 hL2 hinj1 hinj2 hcross hdisj2 hθE t0 ht0θ hrank
  exact mult_le_three_of_theta_escape_after s N t0 h10 h1u h20 h2u hL1 hL2
    hinj1 hinj2 hdisj2 hdisj1 hdeg_u hdeg_v hchain1 hchain2 hfirst hdoor

/-- The `Int`-valued form of the cycle-rank hypothesis (no `hstart`). -/
theorem mult_le_three_of_rankZ_le_two_nostart (s : State) (N : Nat) {u v : Point}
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
    (hcross : ∀ i, i ≤ L1 + 1 → ∀ j, j ≤ L2 + 1 → w1 i = w2 j →
      (i = 0 ∧ j = 0) ∨ (i = L1 + 1 ∧ j = L2 + 1))
    (hθE : ∀ e ∈ thetaEdgeList w1 w2 L1 L2, arcUsedUpTo s N e)
    (hrank : rUsedUpToZ s N ≤ 2) :
    mult s N (u, v) ≤ 3 := by
  refine mult_le_three_of_rank_le_two_nostart s N h10 h1u h20 h2u hL1 hL2 hinj1 hinj2
    hdisj2 hdisj1 hdeg_u hdeg_v hchain1 hchain2 hcross hθE ?_
  rw [rUsedUpTo_eq_qUsed, rUsedUpToZ_eq_qUsed] at *
  omega

end LangtonsAnt.Round70

/-! ## Axiom audit -/

#print axioms LangtonsAnt.Round70.outside_forever_bounded_after
#print axioms LangtonsAnt.Round70.inside_of_later_bounded_after
#print axioms LangtonsAnt.Round70.honeway_after_of_rank_le_two
#print axioms LangtonsAnt.Round70.mult_le_three_of_theta_escape_after
#print axioms LangtonsAnt.Round70.exists_least_theta_visit
#print axioms LangtonsAnt.Round70.mult_le_three_of_rank_le_two_nostart
#print axioms LangtonsAnt.Round70.mult_le_three_of_rankZ_le_two_nostart
