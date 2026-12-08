/-
  Round74FiniteHorizon.lean -- Front C, Round 74 (track C kernel contribution).

  ## Question

  Round 73 (`Round73GlobalR2.lean`) proved that *forever* confinement
  (`∀ t, T (run s t).pos`) is unsatisfiable for every finite core (theta,
  figure-8, dumbbell), because `LangtonsAnt.escapes_finite_set` shows that no
  trajectory stays inside any finite cell set forever.  Consequently every
  Round-71 / Round-72 theorem with a `∀ t` confinement hypothesis is **vacuous**
  (its premise is `False`), and the *genuinely non-vacuous* Front C statements
  are the **finite-horizon** ones -- exactly as `Round69Confined` was already
  written for the theta on the horizon `t ≤ N + 2`.

  This file proves the finite-horizon analogues for the two **non-theta**
  rank-2 2-cores of `Round69NonTheta` (the figure-8 and the dumbbell), with
  **zero** forever-confinement hypothesis.  The confinement is only required on
  the bounded window `∀ t, t ≤ N + 2`, and the proof re-runs
  `Round69.chain_mult_le_two_or_back` against that bounded window: every
  confinement instance that proof consumes sits at a time `≤ k + 3 ≤ N + 2`
  (where `k < N` is the third of the three consecutive traversals), so the
  whole argument survives the truncation.

  The file also records an **explicit pure-kernel non-vacuity witness**: a real
  Langton-ant trajectory (the blank board started at the junction of a two-square
  figure-8, heading east) that stays inside the figure-8 frame for the first 10
  positions (times `0 .. 9`), so the finite-horizon confinement hypothesis
  holds non-trivially at `N = 7` (horizon `N + 2 = 9`).  This is in sharp
  contrast with Round 73: the *bounded* hypothesis is satisfiable, only the
  *unbounded* one is not.

  ## Trust base

  Imports `Round69NonTheta` (hence `Round62`, `Round68Chord`, `LangtonsAnt`).
  No `sorry`, no `axiom`, no `native_decide`, no Mathlib.  The bounded helpers
  mirror `Round69.chain_exit_z` / `chain_exit_z'` / `mid_visit_shape` /
  `z_visit_forces_v` with the confinement hypothesis restricted to a bound `B`.
  The only `Classical.choice` is the one inherited through
  `Round62.exists_consecutive_triple_of_count_ge_three`, exactly as in
  `Round69.chain_mult_le_two_or_back` (see the axiom audit at the end).
-/
import Round69NonTheta

namespace LangtonsAnt.Round74

open LangtonsAnt
open LangtonsAnt.Round68
open LangtonsAnt.Round69

/-! ## 0. Vocabulary

`Round62.arcAt` / `Round62.mult` are the canonical declarations; `Round69`
abbreviates them as `Round69.mult` / `Round69.arcAt` (brought into scope by
`open LangtonsAnt.Round69` below), so the multiplicity statements here match
`Round69`'s own `mult_zero_of_no_occ` / `two_le_mult` exactly.  `Round68.usedEdge`
/ `step_usedEdge` / `no_reverse` / `corridor_rigid` / `colour_flip_parity` are the
local geometry of the chain argument. -/

/-! ## 1. Bounded helper lemmas

Each of these is `Round69`'s helper with the unbounded confinement
`hT : ∀ t, T (run s t).pos` replaced by the bounded form
`hT : ∀ t, t ≤ B → T (run s t).pos`, plus an explicit side condition that the
queried time is within `B`.  The queried times are exactly the ones the original
proofs use. -/

/-- **Bounded `chain_exit_z`.**  After a traversal `w i → w (i+1)` at time `a`,
the next cell is `w (i+2)`, using only confinement at time `a + 2`. -/
theorem chain_exit_z_horizon (s : State) {T : Point → Prop} {w : Nat → Point}
    {L i : Nat} (hfr : ChainFrame T w L) (hi : 1 ≤ i) (hiL : i + 2 ≤ L)
    {a B : Nat} (hT : ∀ t, t ≤ B → T (run s t).pos) (haB : a + 2 ≤ B)
    (ha : (run s a).pos = w i) (ha1 : (run s (a + 1)).pos = w (i + 1)) :
    (run s (a + 2)).pos = w (i + 2) := by
  have hedge : usedEdge s (w (i + 1)) ((run s (a + 2)).pos) := by
    have h := step_usedEdge s (a + 1)
    rw [ha1] at h
    exact h
  rcases hfr (i + 1) (by omega) (by omega) ((run s (a + 2)).pos)
      (hT (a + 2) haB) (usedEdge_adj hedge) with h | h
  · exfalso
    refine no_reverse s a ?_
    rw [h, show i + 1 - 1 = i by omega, ha]
  · rwa [show i + 1 + 1 = i + 2 by omega] at h

/-- **Bounded `chain_exit_z'`.**  One more forced step to `w (i+3)`, using only
confinement at time `a + 3`. -/
theorem chain_exit_z'_horizon (s : State) {T : Point → Prop} {w : Nat → Point}
    {L i : Nat} (hfr : ChainFrame T w L) (hi : 1 ≤ i) (hiL : i + 3 ≤ L)
    {a B : Nat} (hT : ∀ t, t ≤ B → T (run s t).pos) (haB : a + 3 ≤ B)
    (ha1 : (run s (a + 1)).pos = w (i + 1)) (ha2 : (run s (a + 2)).pos = w (i + 2)) :
    (run s (a + 3)).pos = w (i + 3) := by
  have hedge : usedEdge s (w (i + 2)) ((run s (a + 3)).pos) := by
    have h := step_usedEdge s (a + 2)
    rw [ha2] at h
    exact h
  rcases hfr (i + 2) (by omega) (by omega) ((run s (a + 3)).pos)
      (hT (a + 3) haB) (usedEdge_adj hedge) with h | h
  · exfalso
    refine no_reverse s (a + 1) ?_
    rw [show a + 1 + 2 = a + 3 by omega, h, show i + 2 - 1 = i + 1 by omega, ha1]
  · rwa [show i + 2 + 1 = i + 3 by omega] at h

/-- **Bounded `mid_visit_shape`.**  A middle visit of `w (i+1)` is a reverse
transit `w (i+2) → w (i+1) → w i`; confinement is used only at `t - 1` and
`t + 1`. -/
theorem mid_visit_shape_horizon (s : State) {T : Point → Prop} {w : Nat → Point}
    {L i : Nat} (hfr : ChainFrame T w L) (hi : 1 ≤ i) (hiL : i + 2 ≤ L)
    {n m t B : Nat} (hT : ∀ u, u ≤ B → T (run s u).pos) (htB : t + 1 ≤ B)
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
  have hb := hfr (i + 1) (by omega) (by omega) ((run s (t - 1)).pos)
    (hT (t - 1) (by omega)) (usedEdge_adj hback)
  have hf := hfr (i + 1) (by omega) (by omega) ((run s (t + 1)).pos)
    (hT (t + 1) (by omega)) (usedEdge_adj hfwd)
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

/-- **Bounded `z_visit_forces_v`.**  A visit of `w (i+2)` at time `t ≥ 1` forces
a visit of `w (i+1)` one step earlier or later; confinement at `t - 1`, `t + 1`. -/
theorem z_visit_forces_v_horizon (s : State) {T : Point → Prop} {w : Nat → Point}
    {L i : Nat} (hfr : ChainFrame T w L) (hi : 1 ≤ i) (hiL : i + 3 ≤ L)
    {t B : Nat} (hT : ∀ u, u ≤ B → T (run s u).pos) (htB : t + 1 ≤ B) (ht0 : 1 ≤ t)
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
  have hb := hfr (i + 2) (by omega) (by omega) ((run s (t - 1)).pos)
    (hT (t - 1) (by omega)) (usedEdge_adj hback)
  rcases hb with h | h
  · left
    rwa [show i + 2 - 1 = i + 1 by omega] at h
  · right
    have hf := hfr (i + 2) (by omega) (by omega) ((run s (t + 1)).pos)
      (hT (t + 1) (by omega)) (usedEdge_adj hfwd)
    rcases hf with h2 | h2
    · rwa [show i + 2 - 1 = i + 1 by omega] at h2
    · exfalso
      refine no_reverse s (t - 1) ?_
      rw [show t - 1 + 2 = t + 1 by omega]
      exact h2.trans h.symm

/-- **Bounded second-transit obstruction on a degree-two chain.**

`Round68.second_transit_leaves` specialised to the chain context of
`Round69.chain_mult_le_two_or_back`: the cell `z` is `w (i+2)`, the entry source
`p` is `w (i+1)`, the demanded target `z'` is `w (i+3)`, and the neighbour shape
is *derived* from the geometric `ChainFrame` at the single time `b + 2` instead
of being supplied as a global `∀ q` hypothesis. -/
theorem second_transit_leaves_chain_horizon (s : State) {T : Point → Prop}
    {w : Nat → Point} {L i : Nat} (hfr : ChainFrame T w L) (hi : 1 ≤ i)
    (hiL : i + 3 ≤ L) {a b B : Nat} (hab : a < b) (hbB : b + 2 ≤ B)
    (hT : ∀ t, t ≤ B → T (run s t).pos)
    (ha0 : (run s a).pos = w (i + 1)) (ha1 : (run s (a + 1)).pos = w (i + 2))
    (ha2 : (run s (a + 2)).pos = w (i + 3))
    (hb0 : (run s b).pos = w (i + 1)) (hb1 : (run s (b + 1)).pos = w (i + 2))
    (hno : ∀ j, a + 1 < j → j < b + 1 → (run s j).pos ≠ w (i + 2)) :
    ¬ T ((run s (b + 2)).pos) := by
  intro hT2
  have hedge : usedEdge s (w (i + 2)) ((run s (b + 2)).pos) := by
    have h := step_usedEdge s (b + 1)
    rw [hb1] at h
    exact h
  have hneigh : (run s (b + 2)).pos = w (i + 1) ∨
      (run s (b + 2)).pos = w (i + 3) := by
    rcases hfr (i + 2) (by omega) (by omega) ((run s (b + 2)).pos)
        (hT (b + 2) hbB) (usedEdge_adj hedge) with h | h
    · exact Or.inl (by rwa [show i + 2 - 1 = i + 1 by omega] at h)
    · exact Or.inr (by rwa [show i + 2 + 1 = i + 3 by omega] at h)
  rcases hneigh with h | h
  · exact no_reverse s b (h.trans hb0.symm)
  · refine corridor_rigid s ha0 ha1 ha2 hb0 hb1 h ?_
    exact (colour_flip_parity s (n := a + 1) (m := b + 1) (q := w (i + 2))
      (by omega) ha1 hno).symm

/-! ## 2. The finite-horizon chain bound

This is `Round69.chain_mult_le_two_or_back` with the confinement hypothesis
truncated to `t ≤ N + 2`.  Every confinement instance used in the proof is at a
time `≤ k + 3`, where `k < N` is the last of the three consecutive traversals,
so `k + 3 ≤ N + 2`. -/

theorem chain_mult_le_two_or_back_horizon (s : State) {T : Point → Prop}
    {w : Nat → Point} {L i N : Nat} (hfr : ChainFrame T w L) (hinj : ChainInj w L)
    (hi : 1 ≤ i) (hiL : i + 3 ≤ L)
    (hT : ∀ t, t ≤ N + 2 → T (run s t).pos) :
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
    chain_exit_z_horizon (s := s) (T := T) hfr hi (by omega) (B := N + 2) hT (by omega) hn hn1
  have hz3 : (run s (n + 3)).pos = w (i + 3) :=
    chain_exit_z'_horizon (s := s) (T := T) hfr hi hiL (B := N + 2) hT (by omega) hn1 hz2
  have hzm2 : (run s (m + 2)).pos = w (i + 2) :=
    chain_exit_z_horizon (s := s) (T := T) hfr hi (by omega) (B := N + 2) hT (by omega) hm hm1
  have hzm3 : (run s (m + 3)).pos = w (i + 3) :=
    chain_exit_z'_horizon (s := s) (T := T) hfr hi hiL (B := N + 2) hT (by omega) hm1 hzm2
  have hzk2 : (run s (k + 2)).pos = w (i + 2) :=
    chain_exit_z_horizon (s := s) (T := T) hfr hi (by omega) (B := N + 2) hT (by omega)
      (congrArg Prod.fst hα3) (congrArg Prod.snd hα3)
  have hnz : w (i + 2) ≠ w i := by
    intro h
    have := chainInj_lt hinj (a := i + 2) (b := i) (by omega) (by omega) h
    omega
  have hnv : w (i + 2) ≠ w (i + 1) := by
    intro h
    have := chainInj_lt hinj (a := i + 2) (b := i + 1) (by omega) (by omega) h
    omega
  cases h1 : lastVisit s (w (i + 1)) (n + 1) (m + 1) with
  | none =>
    -- no middle visit in the first gap: the second transit leaves the frame
    have hno1v : ∀ t, n + 1 < t → t < m + 1 → (run s t).pos ≠ w (i + 1) :=
      fun t ht1 ht2 => lastVisit_none h1 t ht1 ht2
    have hnoz : ∀ j, n + 2 < j → j < m + 2 → (run s j).pos ≠ w (i + 2) := by
      intro j hj1 hj2 hpos
      have hjm : j ≠ m := by
        intro h; rw [h] at hpos; exact hnz (hpos.symm.trans hm)
      have hjm1 : j ≠ m + 1 := by
        intro h; rw [h] at hpos; exact hnv (hpos.symm.trans hm1)
      have hjz := z_visit_forces_v_horizon (s := s) hfr hi hiL (t := j) (B := N + 2)
        hT (by omega) (by omega) hpos
      rcases hjz with h | h
      · exact hno1v (j - 1) (by omega) (by omega) h
      · exact hno1v (j + 1) (by omega) (by omega) h
    exact False.elim ((second_transit_leaves_chain_horizon (s := s) hfr hi hiL
      (a := n + 1) (b := m + 1) (B := N + 2) (by omega) (by omega) hT hn1
      (by rw [show n + 1 + 1 = n + 2 by omega]; exact hz2)
      (by rw [show n + 1 + 2 = n + 3 by omega]; exact hz3)
      hm1 hzm2 hnoz) (hT (m + 3) (by omega)))
  | some s1 =>
    -- a middle visit of the first gap: a traversal of `(v,u)` at `s1`
    obtain ⟨hs1a, hs1b, hs1v⟩ := lastVisit_some (s := s) (q := w (i + 1)) (a := n + 1)
      (b := m + 1) h1
    have hshape1 := mid_visit_shape_horizon (s := s) hfr hi (by omega)
      (n := n) (m := m) (t := s1) (B := N + 2) hT (by omega) hno1 hs1a (by omega) hs1v
    cases h2 : lastVisit s (w (i + 1)) (m + 1) (k + 1) with
    | none =>
      -- no middle visit in the second gap: the second transit leaves the frame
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
        have hjz := z_visit_forces_v_horizon (s := s) hfr hi hiL (t := j) (B := N + 2)
          hT (by omega) (by omega) hpos
        rcases hjz with h | h
        · exact hno2v (j - 1) (by omega) (by omega) h
        · exact hno2v (j + 1) (by omega) (by omega) h
      exact False.elim ((second_transit_leaves_chain_horizon (s := s) hfr hi hiL
        (a := m + 1) (b := k + 1) (B := N + 2) (by omega) (by omega) hT hm1
        (by rw [show m + 1 + 1 = m + 2 by omega]; exact hzm2)
        (by rw [show m + 1 + 2 = m + 3 by omega]; exact hzm3)
        (congrArg Prod.snd hα3) hzk2 hnoz) (hT (k + 3) (by omega)))
    | some s3 =>
      -- a middle visit of the second gap: a second, distinct traversal of `(v,u)`
      obtain ⟨hs3a, hs3b, hs3v⟩ := lastVisit_some (s := s) (q := w (i + 1)) (a := m + 1)
        (b := k + 1) h2
      have hshape3 := mid_visit_shape_horizon (s := s) hfr hi (by omega)
        (n := m) (m := k) (t := s3) (B := N + 2) hT (by omega) hno2 hs3a (by omega) hs3v
      exact two_le_mult (α := (w (i + 1), w i)) (a := s1) (b := s3)
        (by omega)
        (by show ((run s s1).pos, (run s (s1 + 1)).pos) = (w (i + 1), w i)
            rw [hs1v, hshape1.2])
        (by show ((run s s3).pos, (run s (s3 + 1)).pos) = (w (i + 1), w i)
            rw [hs3v, hshape3.2])
        (by omega) (by omega)

/-! ## 3. The one-way (no-reenter) finite-horizon form -/

theorem chain_mult_le_two_of_oneway_horizon (s : State) {T : Point → Prop}
    {w : Nat → Point} {L i N : Nat} (hfr : ChainFrame T w L) (hinj : ChainInj w L)
    (hi : 1 ≤ i) (hiL : i + 3 ≤ L)
    (hT : ∀ t, t ≤ N + 2 → T (run s t).pos)
    (hback : ∀ t, t < N → arcAt s t ≠ (w (i + 1), w i)) :
    mult s N (w i, w (i + 1)) ≤ 2 := by
  rcases chain_mult_le_two_or_back_horizon (s := s) hfr hinj hi hiL (N := N) hT with h | h
  · exact h
  · have hz := mult_zero_of_no_occ (s := s) (N := N) (α := (w (i + 1), w i)) hback
    omega

/-! ## 4. The figure-8 and dumbbell instances -/

/-- **Figure-8, finite horizon: chain-arc bound** (`≤ 2`, or two reverse
traversals).  Zero forever-confinement hypothesis. -/
theorem fig8_mult_le_two_or_back_horizon (s : State) {w1 : Nat → Point} {L1 : Nat}
    {w2 : Nat → Point} {L2 : Nat} {i N : Nat}
    (hfr : ChainFrame (Fig8 w1 L1 w2 L2) w1 L1) (hinj : ChainInj w1 L1)
    (hi : 1 ≤ i) (hiL : i + 3 ≤ L1)
    (hconf : ∀ t, t ≤ N + 2 → Fig8 w1 L1 w2 L2 (run s t).pos) :
    mult s N (w1 i, w1 (i + 1)) ≤ 2 ∨ 2 ≤ mult s N (w1 (i + 1), w1 i) :=
  chain_mult_le_two_or_back_horizon (s := s) hfr hinj hi hiL hconf

/-- **Dumbbell, finite horizon: chain-arc bound** (`≤ 2`, or two reverse
traversals).  Zero forever-confinement hypothesis. -/
theorem dumbbell_mult_le_two_or_back_horizon (s : State)
    {wa : Nat → Point} {La : Nat} {wb : Nat → Point} {Lb : Nat}
    {p : Nat → Point} {Lp : Nat} {i N : Nat}
    (hfr : ChainFrame (Dumbbell wa La wb Lb p Lp) p Lp) (hinj : ChainInj p Lp)
    (hi : 1 ≤ i) (hiL : i + 3 ≤ Lp)
    (hconf : ∀ t, t ≤ N + 2 → Dumbbell wa La wb Lb p Lp (run s t).pos) :
    mult s N (p i, p (i + 1)) ≤ 2 ∨ 2 ≤ mult s N (p (i + 1), p i) :=
  chain_mult_le_two_or_back_horizon (s := s) hfr hinj hi hiL hconf

/-- **Figure-8, finite horizon and no reverse traversal: `mult ≤ 2`.** -/
theorem fig8_mult_le_two_of_oneway_horizon (s : State) {w1 : Nat → Point} {L1 : Nat}
    {w2 : Nat → Point} {L2 : Nat} {i N : Nat}
    (hfr : ChainFrame (Fig8 w1 L1 w2 L2) w1 L1) (hinj : ChainInj w1 L1)
    (hi : 1 ≤ i) (hiL : i + 3 ≤ L1)
    (hconf : ∀ t, t ≤ N + 2 → Fig8 w1 L1 w2 L2 (run s t).pos)
    (hback : ∀ t, t < N → arcAt s t ≠ (w1 (i + 1), w1 i)) :
    mult s N (w1 i, w1 (i + 1)) ≤ 2 :=
  chain_mult_le_two_of_oneway_horizon (s := s) hfr hinj hi hiL hconf hback

/-- **Dumbbell, finite horizon and no reverse traversal: `mult ≤ 2`.** -/
theorem dumbbell_mult_le_two_of_oneway_horizon (s : State)
    {wa : Nat → Point} {La : Nat} {wb : Nat → Point} {Lb : Nat}
    {p : Nat → Point} {Lp : Nat} {i N : Nat}
    (hfr : ChainFrame (Dumbbell wa La wb Lb p Lp) p Lp) (hinj : ChainInj p Lp)
    (hi : 1 ≤ i) (hiL : i + 3 ≤ Lp)
    (hconf : ∀ t, t ≤ N + 2 → Dumbbell wa La wb Lb p Lp (run s t).pos)
    (hback : ∀ t, t < N → arcAt s t ≠ (p (i + 1), p i)) :
    mult s N (p i, p (i + 1)) ≤ 2 :=
  chain_mult_le_two_of_oneway_horizon (s := s) hfr hinj hi hiL hconf hback

/-! ## 5. Explicit pure-kernel non-vacuity witness

A concrete figure-8: two 4-cycles (unit squares) sharing the junction `(0,0)`.

    cycle 1:  (0,0) → (1,0) → (1,1) → (0,1) → (0,0)
    cycle 2:  (0,0) → (0,-1) → (-1,-1) → (-1,0) → (0,0)

Start the ant at the junction heading east on the blank (all-white) board.  Its
first ten positions stay inside the frame:

    (0,0) (0,-1) (-1,-1) (-1,0) (0,0) (0,1) (1,1) (1,0) (0,0) (0,1)

so the finite-horizon confinement hypothesis holds at `N = 7` (horizon
`N + 2 = 9`).  Every membership is proved by `rfl` (the `run` of a concrete
state reduces definitionally) with an explicit chain index as the `∃` witness:
the whole witness is pure kernel. -/

/-- The first cycle of the witness figure-8, cut open at the junction. -/
def w1 : Nat → Point
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 1) | 4 => (0, 0)
  | _ => (99, 99)

/-- The second cycle of the witness figure-8, cut open at the junction. -/
def w2 : Nat → Point
  | 0 => (0, 0) | 1 => (0, -1) | 2 => (-1, -1) | 3 => (-1, 0) | 4 => (0, 0)
  | _ => (99, 99)

/-- The witness initial state: blank board, junction, heading east. -/
def s0 : State := { board := fun _ => false, pos := (0, 0), dir := .east }

/-- The witness trajectory stays inside the figure-8 frame for its first ten
positions (times `0 .. 9`). -/
theorem fig8_finite_horizon_witness_confinement :
    ∀ t, t ≤ 9 → Fig8 w1 4 w2 4 (run s0 t).pos := by
  intro t ht
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
      t = 8 ∨ t = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨0, by omega, rfl⟩
  · exact Or.inr ⟨1, by omega, rfl⟩
  · exact Or.inr ⟨2, by omega, rfl⟩
  · exact Or.inr ⟨3, by omega, rfl⟩
  · exact Or.inl ⟨0, by omega, rfl⟩
  · exact Or.inl ⟨3, by omega, rfl⟩
  · exact Or.inl ⟨2, by omega, rfl⟩
  · exact Or.inl ⟨1, by omega, rfl⟩
  · exact Or.inl ⟨0, by omega, rfl⟩
  · exact Or.inl ⟨3, by omega, rfl⟩

/-- **Non-vacuity witness.**  There exist a state `s` and a non-trivial horizon
`N` such that the finite-horizon confinement hypothesis holds: `N = 7`, so the
hypothesis is `∀ t, t ≤ 9 → Fig8 w1 4 w2 4 (run s t).pos`. -/
theorem fig8_finite_horizon_witness :
    ∃ s N, 1 ≤ N ∧ ∀ t, t ≤ N + 2 → Fig8 w1 4 w2 4 (run s t).pos := by
  refine ⟨s0, 7, by omega, ?_⟩
  intro t ht
  have ht9 : t ≤ 9 := by omega
  exact fig8_finite_horizon_witness_confinement t ht9

end LangtonsAnt.Round74

/-! ## Axiom audit -/

#print axioms LangtonsAnt.Round74.chain_exit_z_horizon
#print axioms LangtonsAnt.Round74.chain_exit_z'_horizon
#print axioms LangtonsAnt.Round74.mid_visit_shape_horizon
#print axioms LangtonsAnt.Round74.z_visit_forces_v_horizon
#print axioms LangtonsAnt.Round74.second_transit_leaves_chain_horizon
#print axioms LangtonsAnt.Round74.chain_mult_le_two_or_back_horizon
#print axioms LangtonsAnt.Round74.chain_mult_le_two_of_oneway_horizon
#print axioms LangtonsAnt.Round74.fig8_mult_le_two_or_back_horizon
#print axioms LangtonsAnt.Round74.dumbbell_mult_le_two_or_back_horizon
#print axioms LangtonsAnt.Round74.fig8_mult_le_two_of_oneway_horizon
#print axioms LangtonsAnt.Round74.dumbbell_mult_le_two_of_oneway_horizon
#print axioms LangtonsAnt.Round74.fig8_finite_horizon_witness_confinement
#print axioms LangtonsAnt.Round74.fig8_finite_horizon_witness
