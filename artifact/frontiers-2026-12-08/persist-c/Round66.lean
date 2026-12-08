/-
  Round66.lean -- Round 66 kernel contribution (track C).

  Track C target: unconditional visited-cell growth bounds and the
  confinement-window / cycle-rank bounds
    (H')  mult - 1 <= r(used)
    (H'') mult  <= 1 + #routes .

  Round 65 kernelized the *local* mechanism (degree-two forcing, corridor
  rigidity, "the alpha edge is never a return route").  This round closes the
  *global* theta step: on a used graph which **is** a theta (two branch
  vertices `u`, `v`, three internally disjoint branches, every branch cell of
  degree exactly two) an arc is traversed at most three times.

  The proof has four layers, each of independent interest:

  1. `deg2_chain_forces` / `deg2_chain_backward`
     Determinism along a degree-two chain, in both directions: entering a
     chain cell from a chain neighbour forces the next chain cell, so a whole
     branch traversal is forced.  (This is the "branch determinism" of the
     Round-65 handoff, item 1, in its sharp form.)

  2. `chain_visit_unique`
     Consequence: on an injective chain each chain cell is visited exactly
     once during the forced traversal.  In particular the branch's first cell
     `z1` is visited only at its entry time.

  3. `no_bounce`
     At the branch vertex `u` the ant can leave either back along `alpha` or
     into the *other* branch.  A "bounce" (leaving into the other branch)
     would force: full backward traversal of the other branch, forced exit at
     `v` into the first branch again, and a second full forward traversal of
     the first branch.  That is two transits of the three-cell corridor
     `(v, z1, z2)` with no intermediate visit of `z1`, contradicting corridor
     rigidity (`no_same_corridor_transit_of_no_revisit`).  Hence no bounce is
     possible, i.e. every arrival at `u` along a branch immediately traverses
     `alpha`.

  4. `mult_le_three_of_theta`
     Three consecutive returns from `v` into the two branches: each return is a
     full branch traversal (layer 3).  If two of them use the same branch their
     entries into that branch's first cell `z1` are two entries from `v` with
     no intermediate visit of `z1` (the other branch is internally disjoint),
     which `no_reenter_deg2_cell` forbids.  With only two branches and three
     returns this is unavoidable (pigeonhole), so four traversals of `alpha`
     are impossible.

  Honest stratification: the theorem below assumes that the used graph `is` a
  theta, i.e. the three `deg` hypotheses rule out *any* step outside the theta
  (in particular hanging trees, or a later escape).  The numbers of Round 66
  show that trajectories with `r_used = 2` and `mult >= 4` do not occur, and
  the "pure theta" probe shows that a pure theta cannot even confine the ant
  for long, so this hypothesis is a genuine hypothesis, not a consequence.
-/
import Round65

namespace LangtonsAnt.Round66

open LangtonsAnt
open LangtonsAnt.Round62
open LangtonsAnt.Round63
open LangtonsAnt.Round64
open LangtonsAnt.Round65

/-! ## 0. A two-step induction principle -/

/-- Induction with two base cases and a step that uses the previous two
values. -/
theorem nat_two_step {P : Nat → Prop} {M : Nat} (h0 : P 0) (h1 : P 1)
    (hstep : ∀ k, k + 2 ≤ M → P k → P (k + 1) → P (k + 2)) :
    ∀ k, k ≤ M → P k := by
  intro k
  apply Nat.strongRecOn (motive := fun k => k ≤ M → P k) k
  intro k ih hk
  cases k with
  | zero => exact h0
  | succ k1 =>
    cases k1 with
    | zero => exact h1
    | succ m =>
      exact hstep m (by omega) (ih m (by omega) (by omega))
        (ih (m + 1) (by omega) (by omega))

/-! ## 1. Degree-two chain determinism -/

/-- One forced forward step of a degree-two chain: entered `w j` from `w (j-1)`
and standing on `w (j+1)` (the previous position), the ant must continue to
`w (j+2)`; going back to `w j` is excluded by `forced_exit_ne_entry_source`. -/
theorem chain_step_fwd (s : State) {w : Nat → Point} {L : Nat}
    (hchain : ∀ j, 1 ≤ j → j ≤ L →
      ∀ q, usedEdge s (w j) q → q = w (j - 1) ∨ q = w (j + 1))
    {σ j : Nat} (hjL : j + 1 ≤ L)
    (hprev : (run s (σ + j)).pos = w j)
    (hcur : (run s (σ + j + 1)).pos = w (j + 1)) :
    (run s (σ + j + 2)).pos = w (j + 2) := by
  have hedge : usedEdge s (w (j + 1)) ((run s (σ + j + 2)).pos) := by
    have h := trajectory_usedEdge s (σ + j + 1)
    rw [hcur] at h
    exact h
  rcases hchain (j + 1) (by omega) (by omega) _ hedge with h | h
  · exfalso
    exact (forced_exit_ne_entry_source s (σ := σ + j) hprev hcur) h
  · exact h

/-- **Forward branch determinism.**  If the ant stands on `w 0` and moves to
`w 1`, and each `w j` (`1 <= j <= L`) has only the used-graph neighbours
`w (j-1)` and `w (j+1)`, then it walks the whole chain: it is at `w k` at time
`σ + k` for every `k <= L + 1`. -/
theorem deg2_chain_forces (s : State) {w : Nat → Point} {L : Nat}
    (hchain : ∀ j, 1 ≤ j → j ≤ L →
      ∀ q, usedEdge s (w j) q → q = w (j - 1) ∨ q = w (j + 1))
    {σ : Nat} (h0 : (run s σ).pos = w 0) (h1 : (run s (σ + 1)).pos = w 1) :
    ∀ k, k ≤ L + 1 → (run s (σ + k)).pos = w k := by
  apply nat_two_step (M := L + 1) (P := fun k => (run s (σ + k)).pos = w k)
  · exact h0
  · exact h1
  · intro k hk hP hQ
    exact chain_step_fwd s hchain (σ := σ) (j := k) (by omega) hP hQ

/-- **Backward branch determinism.**  If the ant stands on `w j` and moves to
`w (j-1)` (`1 <= j <= L`), it walks the chain backwards: it is at `w (j - k)`
at time `σ + k` for every `k <= j`. -/
theorem deg2_chain_backward (s : State) {w : Nat → Point} {L : Nat}
    (hchain : ∀ j, 1 ≤ j → j ≤ L →
      ∀ q, usedEdge s (w j) q → q = w (j - 1) ∨ q = w (j + 1))
    {σ j : Nat} (_hj1 : 1 ≤ j) (hjL : j ≤ L + 1)
    (h0 : (run s σ).pos = w j) (h1 : (run s (σ + 1)).pos = w (j - 1)) :
    ∀ k, k ≤ j → (run s (σ + k)).pos = w (j - k) := by
  apply nat_two_step (M := j) (P := fun k => (run s (σ + k)).pos = w (j - k))
  · exact h0
  · exact h1
  · intro k hk hP hQ
    have hz1 : 1 ≤ j - k - 1 := by omega
    have hzL : j - k - 1 ≤ L := by omega
    have hQ' : (run s (σ + k + 1)).pos = w (j - k - 1) := by
      have e : j - (k + 1) = j - k - 1 := by omega
      rw [e] at hQ
      exact hQ
    have hedge : usedEdge s (w (j - k - 1)) ((run s (σ + k + 2)).pos) := by
      have h := trajectory_usedEdge s (σ + k + 1)
      rw [hQ'] at h
      exact h
    rcases hchain (j - k - 1) hz1 hzL _ hedge with h | h
    · have e : j - k - 1 - 1 = j - (k + 2) := by omega
      rwa [e] at h
    · exfalso
      have hne := forced_exit_ne_entry_source s (σ := σ + k) (p := w (j - k)) hP hQ'
      have h' : (run s (σ + k + 2)).pos = w (j - k) := by
        rwa [show j - k - 1 + 1 = j - k by omega] at h
      exact hne h'

/-- A chain traversal is injective in time: a chain cell is visited at most
once during the forced traversal. -/
theorem chain_visit_unique {w : Nat → Point} {L : Nat}
    (hinj : ∀ i j, i ≤ L + 1 → j ≤ L + 1 → w i = w j → i = j)
    {a b : Nat} (ha : a ≤ L + 1) (hb : b ≤ L + 1) (h : w a = w b) : a = b :=
  hinj a b ha hb h


/-! ## 2. Exits at the two branch vertices -/

/-- At `v`, entered along `alpha` from `u`, the ant must leave into one of the
two branch first cells: leaving back to `u` would traverse the reverse arc
`(v,u)`, which `no_reverse_arc` forbids. -/
theorem v_exit_branch (s : State) {u v : Point} {w1 w2 : Nat → Point}
    (hdeg_v : ∀ q, usedEdge s v q → q = u ∨ q = w1 1 ∨ q = w2 1)
    {n : Nat} (hα : arcAt s n = (u, v)) :
    (run s (n + 2)).pos = w1 1 ∨ (run s (n + 2)).pos = w2 1 := by
  have hv : (run s (n + 1)).pos = v := congrArg Prod.snd hα
  have hedge : usedEdge s v ((run s (n + 2)).pos) := by
    have h := trajectory_usedEdge s (n + 1)
    rw [hv] at h
    exact h
  rcases hdeg_v _ hedge with h | h | h
  · exfalso
    refine no_reverse_arc s hα ⟨n + 1, ?_⟩
    show ((run s (n + 1)).pos, (run s (n + 2)).pos) = (v, u)
    rw [hv, h]
  · exact Or.inl h
  · exact Or.inr h

/-- At `u`, entered along a branch whose last cell is `x`, the ant leaves either
back along `alpha` to `v`, or into the other branch's last cell `y`. -/
theorem u_exit_of_branch (s : State) {u v x y : Point}
    (hdeg_u : ∀ q, usedEdge s u q → q = v ∨ q = x ∨ q = y)
    {τ : Nat} (hprev : (run s τ).pos = x) (hcur : (run s (τ + 1)).pos = u) :
    (run s (τ + 2)).pos = v ∨ (run s (τ + 2)).pos = y := by
  have hedge : usedEdge s u ((run s (τ + 2)).pos) := by
    have h := trajectory_usedEdge s (τ + 1)
    rw [hcur] at h
    exact h
  rcases hdeg_u _ hedge with h | h | h
  · exact Or.inl h
  · exfalso
    exact (forced_exit_ne_entry_source s (σ := τ) hprev hcur) h
  · exact Or.inr h

/-! ## 3. No bounce -/

/-- **No bounce.**  On a theta, a return that enters the branch `wa` (first
cell `wa 1`) from `v` cannot, at the first arrival at `u`, leave into the other
branch `wb`: that would force a backward traversal of `wb`, a forced exit at
`v` back into `wa 1`, and a *second* forward transit of the corridor
`(v, wa 1, wa 2)`.  Between the two transits `wa 1` is not visited (the other
branch is internally disjoint), so corridor rigidity gives
`board (wa 1) ≠ board (wa 1)`.

Hence the ant traverses `alpha` immediately: at time `n + 3 + La` it is at
`v`. -/
theorem no_bounce (s : State) {u v : Point} {wa wb : Nat → Point} {La Lb : Nat}
    (hchaina : ∀ j, 1 ≤ j → j ≤ La →
      ∀ q, usedEdge s (wa j) q → q = wa (j - 1) ∨ q = wa (j + 1))
    (hchainb : ∀ j, 1 ≤ j → j ≤ Lb →
      ∀ q, usedEdge s (wb j) q → q = wb (j - 1) ∨ q = wb (j + 1))
    (hinja : ∀ i j, i ≤ La + 1 → j ≤ La + 1 → wa i = wa j → i = j)
    (hdisjb : ∀ j, j ≤ Lb + 1 → wb j ≠ wa 1)
    (hwa0 : wa 0 = v) (hwa1 : wa (La + 1) = u)
    (hwb0 : wb 0 = v) (hwbL : wb (Lb + 1) = u)
    (hLa : 1 ≤ La)
    (hdeg_u : ∀ q, usedEdge s u q → q = v ∨ q = wa La ∨ q = wb Lb)
    (hdeg_v : ∀ q, usedEdge s v q → q = u ∨ q = wa 1 ∨ q = wb 1)
    {n : Nat} (hα : arcAt s n = (u, v)) (h1 : (run s (n + 2)).pos = wa 1) :
    (run s (n + 3 + La)).pos = v := by
  have hfwd : ∀ k, k ≤ La + 1 → (run s (n + 1 + k)).pos = wa k :=
    deg2_chain_forces s hchaina (σ := n + 1)
      (by rw [hwa0]; exact congrArg Prod.snd hα) h1
  have hτ1u : (run s (n + 2 + La)).pos = u := by
    have hh := hfwd (La + 1) (by omega)
    rw [show n + 1 + (La + 1) = n + 2 + La by omega, hwa1] at hh
    exact hh
  have hex := u_exit_of_branch s (u := u) (v := v) (x := wa La) (y := wb Lb) hdeg_u
    (τ := n + 1 + La) (hfwd La (by omega)) (by
      rw [show n + 1 + La + 1 = n + 2 + La by omega]
      exact hτ1u)
  rcases hex with hexv | hexb
  · rw [show n + 1 + La + 2 = n + 3 + La by omega] at hexv
    exact hexv
  · exfalso
    -- the bounce: `u -> wb Lb` starts a backward traversal of `wb`
    have hbwd : ∀ k, k ≤ Lb + 1 →
        (run s (n + 2 + La + k)).pos = wb (Lb + 1 - k) :=
      deg2_chain_backward s hchainb (σ := n + 2 + La) (j := Lb + 1) (by omega) (by omega)
        (by rw [hwbL]; exact hτ1u) (by
          have e : Lb + 1 - 1 = Lb := by omega
          rw [e]
          rw [show n + 1 + La + 2 = n + 2 + La + 1 by omega] at hexb
          exact hexb)
    have hτ2 : (run s (n + 2 + La + (Lb + 1))).pos = v := by
      have hh := hbwd (Lb + 1) (by omega)
      rw [show Lb + 1 - (Lb + 1) = 0 by omega, hwb0] at hh
      exact hh
    have hτ2prev : (run s (n + 2 + La + (Lb + 1) - 1)).pos = wb 1 := by
      have hh := hbwd Lb (by omega)
      have ht : n + 2 + La + Lb = n + 2 + La + (Lb + 1) - 1 := by omega
      rw [ht] at hh
      rwa [show Lb + 1 - Lb = 1 by omega] at hh
    -- at `v` the ant cannot go back to `wb 1`
    have hnotback : (run s (n + 2 + La + (Lb + 1) + 1)).pos ≠ wb 1 := by
      have hz : (run s (n + 2 + La + (Lb + 1) - 1 + 1)).pos = v := by
        have ht : n + 2 + La + (Lb + 1) - 1 + 1 = n + 2 + La + (Lb + 1) := by omega
        rw [ht]
        exact hτ2
      have hfe := forced_exit_ne_entry_source s
        (σ := n + 2 + La + (Lb + 1) - 1) (p := wb 1) (z := v) hτ2prev hz
      have ht : n + 2 + La + (Lb + 1) - 1 + 2 = n + 2 + La + (Lb + 1) + 1 := by omega
      rwa [ht] at hfe
    have hedge : usedEdge s v ((run s (n + 2 + La + (Lb + 1) + 1)).pos) := by
      have h := trajectory_usedEdge s (n + 2 + La + (Lb + 1))
      rw [hτ2] at h
      exact h
    rcases hdeg_v _ hedge with hexv | hexa | hexb2
    · -- exit `u`: that is the forbidden reverse arc
      refine no_reverse_arc s hα ⟨n + 2 + La + (Lb + 1), ?_⟩
      show ((run s (n + 2 + La + (Lb + 1))).pos,
            (run s (n + 2 + La + (Lb + 1) + 1)).pos) = (v, u)
      rw [hτ2, hexv]
    · -- exit `wa 1`: second forward transit of the first branch
      have hfwd2 : ∀ k, k ≤ La + 1 →
          (run s (n + 2 + La + (Lb + 1) + k)).pos = wa k :=
        deg2_chain_forces s hchaina (σ := n + 2 + La + (Lb + 1))
          (by rw [hwa0]; exact hτ2) hexa
      have hτ1 : n + 2 + La = n + (La + 2) := by omega
      have hno : ∀ j, n + 1 + 1 < j → j < n + 2 + La + (Lb + 1) + 1 →
          (run s j).pos ≠ wa 1 := by
        intro j hj1 hj2 hjeq
        by_cases hA : j ≤ n + 2 + La
        · have hk1 : 2 ≤ j - (n + 1) := by omega
          have hk2 : j - (n + 1) ≤ La + 1 := by omega
          have hj : j = n + 1 + (j - (n + 1)) := by omega
          rw [hj, hfwd (j - (n + 1)) hk2] at hjeq
          have hkeq := hinja _ _ hk2 (by omega) hjeq
          omega
        · by_cases hB : j = n + 2 + La + 1
          · have hpos : (run s (n + 2 + La + 1)).pos = wb Lb := by
              rw [show n + 1 + La + 2 = n + 2 + La + 1 by omega] at hexb
              exact hexb
            rw [hB, hpos] at hjeq
            exact hdisjb Lb (by omega) hjeq
          · have hk1 : 2 ≤ j - (n + 2 + La) := by omega
            have hk2 : j - (n + 2 + La) ≤ Lb + 1 := by omega
            have hj : j = n + 2 + La + (j - (n + 2 + La)) := by omega
            rw [hj, hbwd (j - (n + 2 + La)) hk2] at hjeq
            exact hdisjb _ (by omega) hjeq
      exact no_same_corridor_transit_of_no_revisit s
        (a := n + 1) (b := n + 2 + La + (Lb + 1)) (by omega)
        (p := v) (z := wa 1) (q := wa 2)
        (congrArg Prod.snd hα) h1 (hfwd 2 (by omega))
        hτ2 hexa (hfwd2 2 (by omega)) hno
    · exact hnotback hexb2

/-! ## 4. Each return is a full branch traversal

The hypothesis "the used graph is contained in the theta" is exactly the three
`deg` families below: the two branch vertices have only the three theta
neighbours, and every branch-internal cell has only the two chain neighbours.
Under it, every return between two consecutive `alpha` traversals is a full
forward traversal of branch 1 or branch 2 (`gap_route`). -/

theorem gap_route (s : State) {u v : Point} {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = v) (h1u : w1 (L1 + 1) = u)
    (h20 : w2 0 = v) (h2u : w2 (L2 + 1) = u)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hdeg_u : ∀ q, usedEdge s u q → q = v ∨ q = w1 L1 ∨ q = w2 L2)
    (hdeg_v : ∀ q, usedEdge s v q → q = u ∨ q = w1 1 ∨ q = w2 1)
    (hchain1 : ∀ j, 1 ≤ j → j ≤ L1 →
      ∀ q, usedEdge s (w1 j) q → q = w1 (j - 1) ∨ q = w1 (j + 1))
    (hchain2 : ∀ j, 1 ≤ j → j ≤ L2 →
      ∀ q, usedEdge s (w2 j) q → q = w2 (j - 1) ∨ q = w2 (j + 1))
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hdisj1 : ∀ j, j ≤ L1 + 1 → w1 j ≠ w2 1)
    {n m : Nat} (_hnm : n < m) (hαn : arcAt s n = (u, v)) (hαm : arcAt s m = (u, v))
    (hnext : ∀ j, n < j → j < m → arcAt s j ≠ (u, v)) :
    (m = n + 2 + L1 ∧ ∀ k, k ≤ L1 + 1 → (run s (n + 1 + k)).pos = w1 k) ∨
    (m = n + 2 + L2 ∧ ∀ k, k ≤ L2 + 1 → (run s (n + 1 + k)).pos = w2 k) := by
  have hdeg_v' : ∀ q, usedEdge s v q → q = u ∨ q = w2 1 ∨ q = w1 1 := by
    intro q hq
    rcases hdeg_v q hq with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hdeg_u' : ∀ q, usedEdge s u q → q = v ∨ q = w2 L2 ∨ q = w1 L1 := by
    intro q hq
    rcases hdeg_u q hq with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  rcases v_exit_branch s hdeg_v hαn with h1 | h1
  · -- branch 1
    have hfwd : ∀ k, k ≤ L1 + 1 → (run s (n + 1 + k)).pos = w1 k :=
      deg2_chain_forces s hchain1 (σ := n + 1)
        (by rw [h10]; exact congrArg Prod.snd hαn) h1
    have hb := no_bounce s hchain1 hchain2 hinj1 hdisj2 h10 h1u h20 h2u hL1
      hdeg_u hdeg_v hαn h1
    have hτu : (run s (n + 2 + L1)).pos = u := by
      have hh := hfwd (L1 + 1) (by omega)
      rw [show n + 1 + (L1 + 1) = n + 2 + L1 by omega, h1u] at hh
      exact hh
    have hτv : (run s (n + 2 + L1 + 1)).pos = v := by
      rw [show n + 2 + L1 + 1 = n + 3 + L1 by omega]
      exact hb
    have hατ : arcAt s (n + 2 + L1) = (u, v) := by
      show ((run s (n + 2 + L1)).pos, (run s (n + 2 + L1 + 1)).pos) = (u, v)
      rw [hτu, hτv]
    have hmle : m ≤ n + 2 + L1 := by
      by_cases h : n + 2 + L1 < m
      · exact False.elim (hnext (n + 2 + L1) (by omega) h hατ)
      · omega
    have hmge : n + 2 + L1 ≤ m := by
      by_cases h : m < n + 2 + L1
      · exfalso
        have hmpos : (run s m).pos = u := congrArg Prod.fst hαm
        have hk1 : m = n + 1 + (m - (n + 1)) := by omega
        have hk2 : m - (n + 1) ≤ L1 + 1 := by omega
        rw [hk1, hfwd (m - (n + 1)) hk2, ← h1u] at hmpos
        have := hinj1 _ _ hk2 (by omega) hmpos
        omega
      · omega
    exact Or.inl ⟨by omega, hfwd⟩
  · -- branch 2, symmetric
    have hfwd : ∀ k, k ≤ L2 + 1 → (run s (n + 1 + k)).pos = w2 k :=
      deg2_chain_forces s hchain2 (σ := n + 1)
        (by rw [h20]; exact congrArg Prod.snd hαn) h1
    have hb := no_bounce s hchain2 hchain1 hinj2 hdisj1 h20 h2u h10 h1u hL2
      hdeg_u' hdeg_v' hαn h1
    have hτu : (run s (n + 2 + L2)).pos = u := by
      have hh := hfwd (L2 + 1) (by omega)
      rw [show n + 1 + (L2 + 1) = n + 2 + L2 by omega, h2u] at hh
      exact hh
    have hτv : (run s (n + 2 + L2 + 1)).pos = v := by
      rw [show n + 2 + L2 + 1 = n + 3 + L2 by omega]
      exact hb
    have hατ : arcAt s (n + 2 + L2) = (u, v) := by
      show ((run s (n + 2 + L2)).pos, (run s (n + 2 + L2 + 1)).pos) = (u, v)
      rw [hτu, hτv]
    have hmle : m ≤ n + 2 + L2 := by
      by_cases h : n + 2 + L2 < m
      · exact False.elim (hnext (n + 2 + L2) (by omega) h hατ)
      · omega
    have hmge : n + 2 + L2 ≤ m := by
      by_cases h : m < n + 2 + L2
      · exfalso
        have hmpos : (run s m).pos = u := congrArg Prod.fst hαm
        have hk1 : m = n + 1 + (m - (n + 1)) := by omega
        have hk2 : m - (n + 1) ≤ L2 + 1 := by omega
        rw [hk1, hfwd (m - (n + 1)) hk2, ← h2u] at hmpos
        have := hinj2 _ _ hk2 (by omega) hmpos
        omega
      · omega
    exact Or.inr ⟨by omega, hfwd⟩

/-! ## 5. Two same-branch entries are impossible -/

/-- Two consecutive returns that both use the *same* branch are impossible: the
two entries into the branch's first cell `wa 1`, both from `v`, would have no
intermediate visit of `wa 1` (the first return is the branch itself, the
remaining positions are `v`), contradicting `no_reenter_deg2_cell`. -/
theorem two_gaps_same_branch_false (s : State) {v : Point} {wa : Nat → Point} {La : Nat}
    (hchain : ∀ j, 1 ≤ j → j ≤ La →
      ∀ q, usedEdge s (wa j) q → q = wa (j - 1) ∨ q = wa (j + 1))
    (hinj : ∀ i j, i ≤ La + 1 → j ≤ La + 1 → wa i = wa j → i = j)
    (ha0 : wa 0 = v) (hLa : 1 ≤ La)
    {n m : Nat} (hm : m = n + 2 + La)
    (hpos : ∀ k, k ≤ La + 1 → (run s (n + 1 + k)).pos = wa k)
    (hβ0 : (run s (m + 1)).pos = v) (hβ1 : (run s (m + 2)).pos = wa 1) : False := by
  refine no_reenter_deg2_cell s (p := v) (z := wa 1) (z' := wa 2)
    (a := n + 1) (b := m + 1) (by omega) ?_ ?_ hβ0 ?_ ?_ ?_
  · rw [← ha0]
    exact hpos 0 (by omega)
  · exact hpos 1 (by omega)
  · exact hβ1
  · intro q hq
    rcases hchain 1 (by omega) (by omega) q hq with h | h
    · exact Or.inl (by rw [← ha0]; exact h)
    · exact Or.inr h
  · intro j hj1 hj2 hjeq
    by_cases hA : j ≤ m
    · have hk1 : j = n + 1 + (j - (n + 1)) := by omega
      have hk2 : j - (n + 1) ≤ La + 1 := by omega
      rw [hk1, hpos (j - (n + 1)) hk2] at hjeq
      have := hinj _ _ hk2 (by omega) hjeq
      omega
    · have hB : j = m + 1 := by omega
      rw [hB] at hjeq
      have hv1 : v = wa 1 := hβ0.symm.trans hjeq
      have h01 : wa 0 = wa 1 := ha0.trans hv1
      have := hinj 0 1 (by omega) (by omega) h01
      omega

/-- Two returns that use the same branch, separated by a return that uses the
*other* branch, are impossible: the separating branch is internally disjoint
from `wa 1`, so again the two entries into `wa 1` have no intermediate visit. -/
theorem alternating_branch_false (s : State) {v : Point} {wa wb : Nat → Point}
    {La Lb : Nat}
    (hchain : ∀ j, 1 ≤ j → j ≤ La →
      ∀ q, usedEdge s (wa j) q → q = wa (j - 1) ∨ q = wa (j + 1))
    (hinj : ∀ i j, i ≤ La + 1 → j ≤ La + 1 → wa i = wa j → i = j)
    (hdisjb : ∀ j, j ≤ Lb + 1 → wb j ≠ wa 1)
    (ha0 : wa 0 = v) (hwb0 : wb 0 = v) (hLa : 1 ≤ La)
    {n m k : Nat} (hm : m = n + 2 + La)
    (hposa : ∀ i, i ≤ La + 1 → (run s (n + 1 + i)).pos = wa i)
    (hk : k = m + 2 + Lb)
    (hposb : ∀ i, i ≤ Lb + 1 → (run s (m + 1 + i)).pos = wb i)
    (hγ0 : (run s (k + 1)).pos = v) (hγ1 : (run s (k + 2)).pos = wa 1) : False := by
  refine no_reenter_deg2_cell s (p := v) (z := wa 1) (z' := wa 2)
    (a := n + 1) (b := k + 1) (by omega) ?_ ?_ hγ0 ?_ ?_ ?_
  · rw [← ha0]
    exact hposa 0 (by omega)
  · exact hposa 1 (by omega)
  · exact hγ1
  · intro q hq
    rcases hchain 1 (by omega) (by omega) q hq with h | h
    · exact Or.inl (by rw [← ha0]; exact h)
    · exact Or.inr h
  · intro j hj1 hj2 hjeq
    by_cases hA : j ≤ m
    · have hk1 : j = n + 1 + (j - (n + 1)) := by omega
      have hk2 : j - (n + 1) ≤ La + 1 := by omega
      rw [hk1, hposa (j - (n + 1)) hk2] at hjeq
      have := hinj _ _ hk2 (by omega) hjeq
      omega
    · by_cases hB : j = m + 1
      · have hwb1 : (run s (m + 1)).pos = wb 0 := hposb 0 (by omega)
        rw [hB, hwb1] at hjeq
        have h01 : wa 0 = wa 1 := ha0.trans (hwb0.symm.trans hjeq)
        have := hinj 0 1 (by omega) (by omega) h01
        omega
      · by_cases hC : j = k + 1
        · rw [hC] at hjeq
          have hv1 : v = wa 1 := hγ0.symm.trans hjeq
          have h01 : wa 0 = wa 1 := ha0.trans hv1
          have := hinj 0 1 (by omega) (by omega) h01
          omega
        · have hi1 : 1 ≤ j - (m + 1) := by omega
          have hi2 : j - (m + 1) ≤ Lb + 1 := by omega
          have hj : j = m + 1 + (j - (m + 1)) := by omega
          rw [hj, hposb (j - (m + 1)) hi2] at hjeq
          exact hdisjb _ hi2 hjeq

/-! ## 6. Counting four consecutive occurrences -/

theorem exists_quad_of_four_le_length {β : Type} :
    ∀ {l : List β}, 4 ≤ l.length → ∃ a b c d t, l = a :: b :: c :: d :: t
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | a :: b :: c :: d :: t, _ => ⟨a, b, c, d, t, rfl⟩

/-- From four occurrences of `α`, extract four *consecutive* occurrences. -/
theorem exists_consecutive_quad_of_count_ge_four (s : State) (N : Nat)
    (α : Point × Point) (h : 4 ≤ mult s N α) :
    ∃ t1 t2 t3 t4, t1 < t2 ∧ t2 < t3 ∧ t3 < t4 ∧ t4 < N ∧
      arcAt s t1 = α ∧ arcAt s t2 = α ∧ arcAt s t3 = α ∧ arcAt s t4 = α ∧
      (∀ j, t1 < j → j < t2 → arcAt s j ≠ α) ∧
      (∀ j, t2 < j → j < t3 → arcAt s j ≠ α) ∧
      (∀ j, t3 < j → j < t4 → arcAt s j ≠ α) := by
  have hlen : 4 ≤ (occIdx s N α).length := h
  obtain ⟨t1, t2, t3, t4, t, hlist⟩ := exists_quad_of_four_le_length (l := occIdx s N α) hlen
  have hpair := occIdx_pairwise s N α
  rw [hlist] at hpair
  have h12 : t1 < t2 := (List.pairwise_cons.mp hpair).1 t2 (by simp)
  have hp2 : (t2 :: t3 :: t4 :: t).Pairwise (fun a b => a < b) :=
    (List.pairwise_cons.mp hpair).2
  have h23 : t2 < t3 := (List.pairwise_cons.mp hp2).1 t3 (by simp)
  have hp3 : (t3 :: t4 :: t).Pairwise (fun a b => a < b) :=
    (List.pairwise_cons.mp hp2).2
  have h34 : t3 < t4 := (List.pairwise_cons.mp hp3).1 t4 (by simp)
  have hp4 : (t4 :: t).Pairwise (fun a b => a < b) :=
    (List.pairwise_cons.mp hp3).2
  have h1N : t1 < N := ((mem_occIdx).mp (by rw [hlist]; simp)).1
  have h2N : t2 < N := ((mem_occIdx).mp (by rw [hlist]; simp)).1
  have h3N : t3 < N := ((mem_occIdx).mp (by rw [hlist]; simp)).1
  have h4N : t4 < N := ((mem_occIdx).mp (by rw [hlist]; simp)).1
  have hα1 : arcAt s t1 = α := ((mem_occIdx).mp (by rw [hlist]; simp)).2
  have hα2 : arcAt s t2 = α := ((mem_occIdx).mp (by rw [hlist]; simp)).2
  have hα3 : arcAt s t3 = α := ((mem_occIdx).mp (by rw [hlist]; simp)).2
  have hα4 : arcAt s t4 = α := ((mem_occIdx).mp (by rw [hlist]; simp)).2
  refine ⟨t1, t2, t3, t4, h12, h23, h34, h4N, hα1, hα2, hα3, hα4, ?_, ?_, ?_⟩
  · intro j hj1 hj2 hjα
    have hmem : j ∈ occIdx s N α :=
      (mem_occIdx).mpr ⟨by omega, hjα⟩
    rw [hlist] at hmem
    rcases List.mem_cons.mp hmem with h | h
    · omega
    · rcases List.mem_cons.mp h with h | h
      · omega
      · rcases List.mem_cons.mp h with h | h
        · omega
        · rcases List.mem_cons.mp h with h | h
          · omega
          · have hj' : j ∈ t3 :: t4 :: t :=
              List.mem_cons_of_mem t3 (List.mem_cons_of_mem t4 h)
            have hlt := (List.pairwise_cons.mp hp2).1 j hj'
            omega
  · intro j hj1 hj2 hjα
    have hmem : j ∈ occIdx s N α :=
      (mem_occIdx).mpr ⟨by omega, hjα⟩
    rw [hlist] at hmem
    rcases List.mem_cons.mp hmem with h | h
    · omega
    · rcases List.mem_cons.mp h with h | h
      · omega
      · rcases List.mem_cons.mp h with h | h
        · omega
        · rcases List.mem_cons.mp h with h | h
          · omega
          · have hj' : j ∈ t4 :: t := List.mem_cons_of_mem t4 h
            have hlt := (List.pairwise_cons.mp hp3).1 j hj'
            omega
  · intro j hj1 hj2 hjα
    have hmem : j ∈ occIdx s N α :=
      (mem_occIdx).mpr ⟨by omega, hjα⟩
    rw [hlist] at hmem
    rcases List.mem_cons.mp hmem with h | h
    · omega
    · rcases List.mem_cons.mp h with h | h
      · omega
      · rcases List.mem_cons.mp h with h | h
        · omega
        · rcases List.mem_cons.mp h with h | h
          · omega
          · have hlt := (List.pairwise_cons.mp hp4).1 j h
            omega

/-! ## 7. No four consecutive traversals on a theta -/

/-- The combinatorial core: four consecutive traversals of `alpha` would give
three consecutive returns, each a full branch traversal (layer 4); with only two
branches two of them must use the same branch, and then the two entries into
that branch's first cell have no intermediate visit (`two_gaps_same_branch_false`,
`alternating_branch_false`). -/
theorem no_four_occurrences (s : State) {u v : Point}
    {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = v) (h1u : w1 (L1 + 1) = u)
    (h20 : w2 0 = v) (h2u : w2 (L2 + 1) = u)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hdeg_u : ∀ q, usedEdge s u q → q = v ∨ q = w1 L1 ∨ q = w2 L2)
    (hdeg_v : ∀ q, usedEdge s v q → q = u ∨ q = w1 1 ∨ q = w2 1)
    (hchain1 : ∀ j, 1 ≤ j → j ≤ L1 →
      ∀ q, usedEdge s (w1 j) q → q = w1 (j - 1) ∨ q = w1 (j + 1))
    (hchain2 : ∀ j, 1 ≤ j → j ≤ L2 →
      ∀ q, usedEdge s (w2 j) q → q = w2 (j - 1) ∨ q = w2 (j + 1))
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hdisj1 : ∀ j, j ≤ L1 + 1 → w1 j ≠ w2 1)
    {t1 t2 t3 t4 : Nat} (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4)
    (hα1 : arcAt s t1 = (u, v)) (hα2 : arcAt s t2 = (u, v))
    (hα3 : arcAt s t3 = (u, v)) (hα4 : arcAt s t4 = (u, v))
    (hn1 : ∀ j, t1 < j → j < t2 → arcAt s j ≠ (u, v))
    (hn2 : ∀ j, t2 < j → j < t3 → arcAt s j ≠ (u, v))
    (hn3 : ∀ j, t3 < j → j < t4 → arcAt s j ≠ (u, v)) : False := by
  have g1 := gap_route s h10 h1u h20 h2u hL1 hL2 hdeg_u hdeg_v hchain1 hchain2
    hinj1 hinj2 hdisj2 hdisj1 h12 hα1 hα2 hn1
  have g2 := gap_route s h10 h1u h20 h2u hL1 hL2 hdeg_u hdeg_v hchain1 hchain2
    hinj1 hinj2 hdisj2 hdisj1 h23 hα2 hα3 hn2
  have g3 := gap_route s h10 h1u h20 h2u hL1 hL2 hdeg_u hdeg_v hchain1 hchain2
    hinj1 hinj2 hdisj2 hdisj1 h34 hα3 hα4 hn3
  rcases g1 with ⟨e1, p1⟩ | ⟨e1, p1⟩ <;>
    rcases g2 with ⟨e2, p2⟩ | ⟨e2, p2⟩ <;>
    rcases g3 with ⟨e3, p3⟩ | ⟨e3, p3⟩
  · exact two_gaps_same_branch_false s hchain1 hinj1 h10 hL1 e1 p1
      (congrArg Prod.snd hα2) (p2 1 (by omega))
  · exact two_gaps_same_branch_false s hchain1 hinj1 h10 hL1 e1 p1
      (congrArg Prod.snd hα2) (p2 1 (by omega))
  · exact alternating_branch_false s hchain1 hinj1 hdisj2 h10 h20 hL1 e1 p1 e2 p2
      (congrArg Prod.snd hα3) (p3 1 (by omega))
  · exact two_gaps_same_branch_false s hchain2 hinj2 h20 hL2 e2 p2
      (congrArg Prod.snd hα3) (p3 1 (by omega))
  · exact two_gaps_same_branch_false s hchain1 hinj1 h10 hL1 e2 p2
      (congrArg Prod.snd hα3) (p3 1 (by omega))
  · exact alternating_branch_false s hchain2 hinj2 hdisj1 h20 h10 hL2 e1 p1 e2 p2
      (congrArg Prod.snd hα3) (p3 1 (by omega))
  · exact two_gaps_same_branch_false s hchain2 hinj2 h20 hL2 e1 p1
      (congrArg Prod.snd hα2) (p2 1 (by omega))
  · exact two_gaps_same_branch_false s hchain2 hinj2 h20 hL2 e1 p1
      (congrArg Prod.snd hα2) (p2 1 (by omega))

/-! ## 8. Conditional theta bound -/

/-- **Conditional theta bound.**  If the edges used by a Langton trajectory are
all inside the theta consisting of the two degree-two chains `w1`, `w2` from
`v` to `u` plus the edge `{u,v}`, then the directed arc `(u,v)` is traversed at
most three times in the first `N` steps. -/
theorem mult_le_three_of_theta (s : State) (N : Nat) {u v : Point}
    {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = v) (h1u : w1 (L1 + 1) = u)
    (h20 : w2 0 = v) (h2u : w2 (L2 + 1) = u)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hdeg_u : ∀ q, usedEdge s u q → q = v ∨ q = w1 L1 ∨ q = w2 L2)
    (hdeg_v : ∀ q, usedEdge s v q → q = u ∨ q = w1 1 ∨ q = w2 1)
    (hchain1 : ∀ j, 1 ≤ j → j ≤ L1 →
      ∀ q, usedEdge s (w1 j) q → q = w1 (j - 1) ∨ q = w1 (j + 1))
    (hchain2 : ∀ j, 1 ≤ j → j ≤ L2 →
      ∀ q, usedEdge s (w2 j) q → q = w2 (j - 1) ∨ q = w2 (j + 1))
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hdisj1 : ∀ j, j ≤ L1 + 1 → w1 j ≠ w2 1) :
    mult s N (u, v) ≤ 3 := by
  by_cases hle : mult s N (u, v) ≤ 3
  · exact hle
  · exfalso
    have h4 : 4 ≤ mult s N (u, v) := by omega
    obtain ⟨t1, t2, t3, t4, h12, h23, h34, _, hα1, hα2, hα3, hα4, hn1, hn2, hn3⟩ :=
      exists_consecutive_quad_of_count_ge_four s N (u, v) h4
    exact no_four_occurrences s h10 h1u h20 h2u hL1 hL2 hdeg_u hdeg_v
      hchain1 hchain2 hinj1 hinj2 hdisj2 hdisj1
      h12 h23 h34 hα1 hα2 hα3 hα4 hn1 hn2 hn3

/-! ## 9. Sharp form: on such a theta the arc is never traversed at all -/

/-- Under the same frame, a traversal of `alpha` produces the *next* traversal
of `alpha`, with no traversal in between (branch determinism plus no bounce). -/
theorem next_alpha_of_frame (s : State) {u v : Point}
    {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = v) (h1u : w1 (L1 + 1) = u)
    (h20 : w2 0 = v) (h2u : w2 (L2 + 1) = u)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hdeg_u : ∀ q, usedEdge s u q → q = v ∨ q = w1 L1 ∨ q = w2 L2)
    (hdeg_v : ∀ q, usedEdge s v q → q = u ∨ q = w1 1 ∨ q = w2 1)
    (hchain1 : ∀ j, 1 ≤ j → j ≤ L1 →
      ∀ q, usedEdge s (w1 j) q → q = w1 (j - 1) ∨ q = w1 (j + 1))
    (hchain2 : ∀ j, 1 ≤ j → j ≤ L2 →
      ∀ q, usedEdge s (w2 j) q → q = w2 (j - 1) ∨ q = w2 (j + 1))
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hdisj1 : ∀ j, j ≤ L1 + 1 → w1 j ≠ w2 1)
    {n : Nat} (hα : arcAt s n = (u, v)) :
    ∃ m, n < m ∧ arcAt s m = (u, v) ∧
      (∀ j, n < j → j < m → arcAt s j ≠ (u, v)) := by
  have huv : u ≠ v := by
    intro h
    have e : w1 0 = w1 (L1 + 1) := by rw [h10, ← h, h1u]
    have := hinj1 0 (L1 + 1) (by omega) (by omega) e
    omega
  rcases v_exit_branch s hdeg_v hα with h | h
  · refine ⟨n + 2 + L1, by omega, ?_, ?_⟩
    · have hfwd : ∀ k, k ≤ L1 + 1 → (run s (n + 1 + k)).pos = w1 k :=
        deg2_chain_forces s hchain1 (σ := n + 1)
          (by rw [h10]; exact congrArg Prod.snd hα) h
      have hb := no_bounce s hchain1 hchain2 hinj1 hdisj2 h10 h1u h20 h2u hL1
        hdeg_u hdeg_v hα h
      have hu : (run s (n + 2 + L1)).pos = u := by
        have hh := hfwd (L1 + 1) (by omega)
        rw [show n + 1 + (L1 + 1) = n + 2 + L1 by omega, h1u] at hh
        exact hh
      have hv : (run s (n + 2 + L1 + 1)).pos = v := by
        rw [show n + 2 + L1 + 1 = n + 3 + L1 by omega]
        exact hb
      show ((run s (n + 2 + L1)).pos, (run s (n + 2 + L1 + 1)).pos) = (u, v)
      rw [hu, hv]
    · intro j hj1 hj2 harc
      have hp : (run s j).pos = u := congrArg Prod.fst harc
      have hfwd : ∀ k, k ≤ L1 + 1 → (run s (n + 1 + k)).pos = w1 k :=
        deg2_chain_forces s hchain1 (σ := n + 1)
          (by rw [h10]; exact congrArg Prod.snd hα) h
      by_cases hj : j = n + 1
      · rw [hj] at hp
        exact huv (hp.symm.trans (congrArg Prod.snd hα))
      · have hj' : j = n + 1 + (j - (n + 1)) := by omega
        rw [hj', hfwd (j - (n + 1)) (by omega)] at hp
        have e : j - (n + 1) = L1 + 1 :=
          hinj1 _ _ (by omega) (by omega) (hp.trans h1u.symm)
        omega
  · refine ⟨n + 2 + L2, by omega, ?_, ?_⟩
    · have hdeg_u' : ∀ q, usedEdge s u q → q = v ∨ q = w2 L2 ∨ q = w1 L1 := by
        intro q hq
        rcases hdeg_u q hq with hq' | hq' | hq'
        · exact Or.inl hq'
        · exact Or.inr (Or.inr hq')
        · exact Or.inr (Or.inl hq')
      have hdeg_v' : ∀ q, usedEdge s v q → q = u ∨ q = w2 1 ∨ q = w1 1 := by
        intro q hq
        rcases hdeg_v q hq with hq' | hq' | hq'
        · exact Or.inl hq'
        · exact Or.inr (Or.inr hq')
        · exact Or.inr (Or.inl hq')
      have hfwd : ∀ k, k ≤ L2 + 1 → (run s (n + 1 + k)).pos = w2 k :=
        deg2_chain_forces s hchain2 (σ := n + 1)
          (by rw [h20]; exact congrArg Prod.snd hα) h
      have hb := no_bounce s hchain2 hchain1 hinj2 hdisj1 h20 h2u h10 h1u hL2
        hdeg_u' hdeg_v' hα h
      have hu : (run s (n + 2 + L2)).pos = u := by
        have hh := hfwd (L2 + 1) (by omega)
        rw [show n + 1 + (L2 + 1) = n + 2 + L2 by omega, h2u] at hh
        exact hh
      have hv : (run s (n + 2 + L2 + 1)).pos = v := by
        rw [show n + 2 + L2 + 1 = n + 3 + L2 by omega]
        exact hb
      show ((run s (n + 2 + L2)).pos, (run s (n + 2 + L2 + 1)).pos) = (u, v)
      rw [hu, hv]
    · intro j hj1 hj2 harc
      have hp : (run s j).pos = u := congrArg Prod.fst harc
      have hfwd : ∀ k, k ≤ L2 + 1 → (run s (n + 1 + k)).pos = w2 k :=
        deg2_chain_forces s hchain2 (σ := n + 1)
          (by rw [h20]; exact congrArg Prod.snd hα) h
      by_cases hj : j = n + 1
      · rw [hj] at hp
        exact huv (hp.symm.trans (congrArg Prod.snd hα))
      · have hj' : j = n + 1 + (j - (n + 1)) := by omega
        rw [hj', hfwd (j - (n + 1)) (by omega)] at hp
        have e : j - (n + 1) = L2 + 1 :=
          hinj2 _ _ (by omega) (by omega) (hp.trans h2u.symm)
        omega

/-- **The frame cannot confine an ant that uses `alpha`.**  Three applications
of `next_alpha_of_frame` would give four consecutive traversals, which
`no_four_occurrences` forbids.  Hence on a theta with a direct `u`--`v` edge
the arc `(u,v)` is *never* traversed: `mult s N (u,v) = 0`.

This is the honest sharpening of `mult_le_three_of_theta`: the theta frame with
the chord used is not merely bounded, it is *empty*.  The bound is therefore not
the place where `(H')` lives; Round 67 must either restrict the edge set to a
time window (`usedEdgeUpTo N`) or allow hanging trees at the branch vertices. -/
theorem theta_frame_no_alpha (s : State) {u v : Point}
    {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = v) (h1u : w1 (L1 + 1) = u)
    (h20 : w2 0 = v) (h2u : w2 (L2 + 1) = u)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hdeg_u : ∀ q, usedEdge s u q → q = v ∨ q = w1 L1 ∨ q = w2 L2)
    (hdeg_v : ∀ q, usedEdge s v q → q = u ∨ q = w1 1 ∨ q = w2 1)
    (hchain1 : ∀ j, 1 ≤ j → j ≤ L1 →
      ∀ q, usedEdge s (w1 j) q → q = w1 (j - 1) ∨ q = w1 (j + 1))
    (hchain2 : ∀ j, 1 ≤ j → j ≤ L2 →
      ∀ q, usedEdge s (w2 j) q → q = w2 (j - 1) ∨ q = w2 (j + 1))
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hdisj1 : ∀ j, j ≤ L1 + 1 → w1 j ≠ w2 1)
    (n : Nat) : arcAt s n ≠ (u, v) := by
  intro hα
  obtain ⟨t2, h12, hα2, hn1⟩ := next_alpha_of_frame s h10 h1u h20 h2u hL1 hL2
    hdeg_u hdeg_v hchain1 hchain2 hinj1 hinj2 hdisj2 hdisj1 hα
  obtain ⟨t3, h23, hα3, hn2⟩ := next_alpha_of_frame s h10 h1u h20 h2u hL1 hL2
    hdeg_u hdeg_v hchain1 hchain2 hinj1 hinj2 hdisj2 hdisj1 hα2
  obtain ⟨t4, h34, hα4, hn3⟩ := next_alpha_of_frame s h10 h1u h20 h2u hL1 hL2
    hdeg_u hdeg_v hchain1 hchain2 hinj1 hinj2 hdisj2 hdisj1 hα3
  exact no_four_occurrences s h10 h1u h20 h2u hL1 hL2 hdeg_u hdeg_v
    hchain1 hchain2 hinj1 hinj2 hdisj2 hdisj1 h12 h23 h34 hα hα2 hα3 hα4 hn1 hn2 hn3

end LangtonsAnt.Round66
