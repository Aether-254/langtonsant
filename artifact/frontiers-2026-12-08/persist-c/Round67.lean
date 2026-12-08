/-
  Round67.lean -- Round 67 kernel contribution (track C).

  Track C target: unconditional visited-cell growth bounds and the
  confinement-window / cycle-rank bounds
    (H')  mult - 1 <= r(used)
    (H'') mult  <= 1 + #routes .

  Where Round 65/66 stand.  `Round66.mult_le_three_of_theta` shows that on a
  used graph which **is** a theta (every theta cell has only its theta
  neighbours) an arc is traversed at most three times, and
  `Round66.theta_frame_no_alpha` shows the sharper fact that such a frame is
  *empty*: a single traversal forces the next one, so four traversals would
  exist.  Hence the pure-frame theorem is not the bridge to `(H')`: a real
  `r(used) = 2` trajectory that traverses its chord three times must leave the
  theta, and the numerics of Round 66 (`k = 13`: `r_used = 2 & mult >= 4`
  never occurs, `mult = 3` only on theta-shaped used graphs) say that the
  surviving case is **theta plus one-way escape**.

  This round proves that case.  The new frame is

    * `Theta w1 w2 L1 L2` : the theta (two chains plus the chord `{u,v}`),
    * theta cells may have used edges **leaving** the theta (hanging trees,
      escape), but every used edge from a theta cell is either a theta edge or
      leaves `Theta`   (`hdeg_*`, `hchain_*` with a `Not (Theta _)` disjunct),
    * **one-way door** `honeway`: a step from outside `Theta` back into
      `Theta` never happens.  This is exactly what cycle rank two buys: the
      theta already contributes rank 2, so no tree component can be attached
      twice (a second attachment creates a third independent cycle).

  Main theorem: `mult_le_three_of_theta_escape`
  ```
  mult s N (u,v) <= 3
  ```
  under those hypotheses.  This is **non-empty**, unlike the pure frame: the
  escape option is what makes three traversals possible, and the numerics of
  Round 66 (`chord_mult_3` on 66 of 175 pure-theta runs) realise the bound.

  Structure of the proof (all kernel, no `sorry`, no `native_decide`):

  1. `outside_forever` / `inside_of_later` : the one-way door makes "outside
     Theta" permanent in forward time, hence membership propagates backwards
     from any time the ant is in the theta.
  2. `forced_fwd` / `forced_bwd` : degree-two chain determinism, **truncated**
     at a deadline `M` (a branch may be longer than the window we can see), and
     with the escape disjunct eliminated by `Theta`-membership of the target.
  3. `gap_route_theta` : between two consecutive traversals of the chord the
     return walk is a full traversal of branch 1 or of branch 2.  Unlike
     `Round66.gap_route` this needs **no look-ahead**: a "bounce" (which would
     traverse the other branch and come back) is refuted by corridor rigidity
     strictly *inside* the gap, so the deadline is the next traversal itself.
  4. `two_gaps_same_branch_false_escape` / `alternating_branch_false_escape` :
     the two pigeonhole contradictions, with the escape disjunct in the
     degree-two condition.
  5. three consecutive gaps are impossible; hence `mult <= 3`.

  Honest stratification: the theorem is conditional on `honeway` (the one-way
  door) and on the theta frame.  What is *not* proved here, and is the exact
  remaining obligation for the unconditional `r(used) = 2` case, is

    (R1) rank 2 + chord in the used graph  =>  `honeway` and the theta frame
         (graph-theoretic: no tree component is attached twice, and the
         2-core is the theta), and
    (R2) the dumbbell / figure-eight `r = 2` cores, where the numerics of
         Round 66 (`r_used = 2 & mult >= 3` = 0 for non-theta cores) suggest
         the stronger bound `mult <= 2`.
-/
import Round66

namespace LangtonsAnt.Round67

open LangtonsAnt
open LangtonsAnt.Round62
open LangtonsAnt.Round63
open LangtonsAnt.Round64
open LangtonsAnt.Round65
open LangtonsAnt.Round66

/-! ## 0. The theta as a predicate on cells -/

/-- The theta skeleton: the two chains `w1` (from `w1 0 = v` to `w1 (L1+1) = u`)
and `w2` (from `w2 0 = v` to `w2 (L2+1) = u`).  The chord `{u,v}` is an edge,
not a cell set, so it need not appear here. -/
def Theta (w1 w2 : Nat → Point) (L1 L2 : Nat) (x : Point) : Prop :=
  (∃ i, i ≤ L1 + 1 ∧ x = w1 i) ∨ (∃ j, j ≤ L2 + 1 ∧ x = w2 j)

theorem theta_left {w1 w2 : Nat → Point} {L1 L2 : Nat} {i : Nat} (hi : i ≤ L1 + 1) :
    Theta w1 w2 L1 L2 (w1 i) :=
  Or.inl ⟨i, hi, rfl⟩

theorem theta_right {w1 w2 : Nat → Point} {L1 L2 : Nat} {j : Nat} (hj : j ≤ L2 + 1) :
    Theta w1 w2 L1 L2 (w2 j) :=
  Or.inr ⟨j, hj, rfl⟩

/-! ## 1. The one-way door -/

/-- **Escape is permanent.**  If no step ever re-enters `T` from outside `T`,
then once the ant is outside `T` it stays outside. -/
theorem outside_forever (s : State) {T : Point → Prop}
    (honeway : ∀ t, ¬ T (run s t).pos → T (run s (t + 1)).pos → False) :
    ∀ t t', t ≤ t' → ¬ T (run s t).pos → ¬ T (run s t').pos := by
  intro t t' htt
  induction t' with
  | zero =>
    intro h
    have ht0 : t = 0 := by omega
    subst ht0
    exact h
  | succ n ih =>
    intro hout
    by_cases hn : t ≤ n
    · exact honeway n (ih hn hout)
    · have htn : t = n + 1 := by omega
      subst htn
      exact hout

/-- Contrapositive reading: membership in `T` propagates **backwards** in
time.  This is the only place the one-way door is used below. -/
theorem inside_of_later (s : State) {T : Point → Prop}
    (honeway : ∀ t, ¬ T (run s t).pos → T (run s (t + 1)).pos → False)
    {t t' : Nat} (htt : t ≤ t') (hT : T (run s t').pos) : T (run s t).pos := by
  by_cases h : T (run s t).pos
  · exact h
  · exact absurd hT (outside_forever s honeway t t' htt h)

/-! ## 2. Truncated degree-two chain determinism -/

/-- One forced forward step of a degree-two chain, with the escape disjunct
removed by `T`-membership of the target cell. -/
theorem chain_step_fwd (s : State) {T : Point → Prop} {w : Nat → Point} {L : Nat}
    (hchain : ∀ j, 1 ≤ j → j ≤ L →
      ∀ q, usedEdge s (w j) q → q = w (j - 1) ∨ q = w (j + 1) ∨ ¬ T q)
    {σ j : Nat} (hjL : j + 1 ≤ L)
    (hprev : (run s (σ + j)).pos = w j)
    (hcur : (run s (σ + j + 1)).pos = w (j + 1))
    (hT : T ((run s (σ + j + 2)).pos)) :
    (run s (σ + j + 2)).pos = w (j + 2) := by
  have hedge : usedEdge s (w (j + 1)) ((run s (σ + j + 2)).pos) := by
    have h := trajectory_usedEdge s (σ + j + 1)
    rw [hcur] at h
    exact h
  rcases hchain (j + 1) (by omega) (by omega) _ hedge with h | h | h
  · exfalso
    exact (forced_exit_ne_entry_source s (σ := σ + j) hprev hcur) h
  · exact h
  · exfalso
    exact h hT

/-- **Forward chain determinism, truncated at the deadline `M`.**  The chain
condition only has to hold up to the first time the ant might have left, and
the conclusion is truncated at `M` (a branch may be longer than the part of the
trajectory we can inspect). -/
theorem forced_fwd (s : State) {T : Point → Prop} {w : Nat → Point} {L M σ : Nat}
    (hchain : ∀ j, 1 ≤ j → j ≤ L →
      ∀ q, usedEdge s (w j) q → q = w (j - 1) ∨ q = w (j + 1) ∨ ¬ T q)
    (h0 : (run s σ).pos = w 0) (h1 : (run s (σ + 1)).pos = w 1)
    (hT : ∀ k, k ≤ M → T ((run s (σ + k)).pos)) :
    ∀ k, k ≤ M → k ≤ L + 1 → (run s (σ + k)).pos = w k := by
  intro k
  apply Nat.strongRecOn (motive := fun k => k ≤ M → k ≤ L + 1 →
    (run s (σ + k)).pos = w k) k
  intro k ih hkM hkL
  cases k with
  | zero => exact h0
  | succ k1 =>
    cases k1 with
    | zero => exact h1
    | succ m =>
      have hmM : m ≤ M := by omega
      have hm1M : m + 1 ≤ M := by omega
      have hmL : m ≤ L + 1 := by omega
      have hm1L : m + 1 ≤ L + 1 := by omega
      have hPm : (run s (σ + m)).pos = w m := ih m (by omega) hmM hmL
      have hPm1 : (run s (σ + m + 1)).pos = w (m + 1) := by
        have h' := ih (m + 1) (by omega) hm1M hm1L
        have e : σ + (m + 1) = σ + m + 1 := by omega
        rwa [e] at h'
      have hstep := chain_step_fwd s hchain (σ := σ) (j := m) (by omega) hPm hPm1
        (hT (m + 2) hkM)
      have e : σ + (m + 1 + 1) = σ + m + 2 := by omega
      rw [e]
      exact hstep

/-- **Backward chain determinism, truncated at the deadline `M`.** -/
theorem forced_bwd (s : State) {T : Point → Prop} {w : Nat → Point} {L M σ j : Nat}
    (hchain : ∀ j, 1 ≤ j → j ≤ L →
      ∀ q, usedEdge s (w j) q → q = w (j - 1) ∨ q = w (j + 1) ∨ ¬ T q)
    (hjL : j ≤ L + 1)
    (h0 : (run s σ).pos = w j) (h1 : (run s (σ + 1)).pos = w (j - 1))
    (hT : ∀ k, k ≤ M → T ((run s (σ + k)).pos)) :
    ∀ k, k ≤ M → k ≤ j → (run s (σ + k)).pos = w (j - k) := by
  intro k
  apply Nat.strongRecOn (motive := fun k => k ≤ M → k ≤ j →
    (run s (σ + k)).pos = w (j - k)) k
  intro k ih hkM hkj
  cases k with
  | zero => exact h0
  | succ k1 =>
    cases k1 with
    | zero => exact h1
    | succ m =>
      have hmM : m ≤ M := by omega
      have hm1M : m + 1 ≤ M := by omega
      have hmj : m ≤ j := by omega
      have hm1j : m + 1 ≤ j := by omega
      have hPm : (run s (σ + m)).pos = w (j - m) := ih m (by omega) hmM hmj
      have hPm1 : (run s (σ + m + 1)).pos = w (j - m - 1) := by
        have h' := ih (m + 1) (by omega) hm1M hm1j
        have e1 : σ + (m + 1) = σ + m + 1 := by omega
        have e2 : j - (m + 1) = j - m - 1 := by omega
        rw [e1, e2] at h'
        exact h'
      have hz1 : 1 ≤ j - m - 1 := by omega
      have hzL : j - m - 1 ≤ L := by omega
      have hedge : usedEdge s (w (j - m - 1)) ((run s (σ + m + 2)).pos) := by
        have h := trajectory_usedEdge s (σ + m + 1)
        rw [hPm1] at h
        exact h
      rcases hchain (j - m - 1) hz1 hzL _ hedge with h | h | h
      · have e2 : σ + (m + 1 + 1) = σ + m + 2 := by omega
        have e3 : j - (m + 1 + 1) = j - m - 1 - 1 := by omega
        rw [e2, e3]
        exact h
      · exfalso
        have hne := forced_exit_ne_entry_source s (σ := σ + m) hPm hPm1
        have h' : (run s (σ + m + 2)).pos = w (j - m) := by
          rwa [show j - m - 1 + 1 = j - m by omega] at h
        exact hne h'
      · exfalso
        exact h (hT (m + 2) hkM)

/-! ## 3. Exits of a three-way cell -/

/-- At a cell `p` whose used-graph neighbours are `a`, `b`, `c` or cells
outside `Theta`, an ant that arrived from `a` and is heading back into `Theta`
leaves towards `b` or `c`. -/
theorem exit_of_three (s : State) {T : Point → Prop} {p a b c : Point} {τ : Nat}
    (hdeg : ∀ q, usedEdge s p q → q = a ∨ q = b ∨ q = c ∨ ¬ T q)
    (hp : (run s τ).pos = p)
    (hT : T ((run s (τ + 1)).pos))
    (hne : (run s (τ + 1)).pos ≠ a) :
    (run s (τ + 1)).pos = b ∨ (run s (τ + 1)).pos = c := by
  have hedge : usedEdge s p ((run s (τ + 1)).pos) := by
    have h := trajectory_usedEdge s τ
    rw [hp] at h
    exact h
  rcases hdeg _ hedge with h | h | h | h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hT h

/-! ## 4. Chain cells are not the chain ends -/

/-- An interior chain cell is not the far end `w (L+1)`. -/
theorem chain_ne_far {w : Nat → Point} {L i : Nat}
    (hinj : ∀ i j, i ≤ L + 1 → j ≤ L + 1 → w i = w j → i = j)
    (hi : i ≤ L) : w i ≠ w (L + 1) := by
  intro h
  have := hinj i (L + 1) (by omega) (by omega) h
  omega

/-- A non-initial chain cell is not `w 0`. -/
theorem chain_ne_near {w : Nat → Point} {L i : Nat}
    (hinj : ∀ i j, i ≤ L + 1 → j ≤ L + 1 → w i = w j → i = j)
    (h1 : 1 ≤ i) (hiL : i ≤ L + 1) : w i ≠ w 0 := by
  intro h
  have := hinj i 0 hiL (by omega) h
  omega

/-- A chain of length at least one has distinct endpoints. -/
theorem chain_ends_ne {w : Nat → Point} {L : Nat}
    (hinj : ∀ i j, i ≤ L + 1 → j ≤ L + 1 → w i = w j → i = j)
    (hL : 1 ≤ L) : w 0 ≠ w (L + 1) := by
  intro h
  have := hinj 0 (L + 1) (by omega) (by omega) h
  omega

/-! ## 5. Four consecutive occurrences (reused from Round 66) -/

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

/-! ## 6. No look-ahead gap structure

Between two consecutive traversals of the chord `(u,v)` the return walk from
`v` to `u` is a **full traversal of one branch**.  The Round-66 proof of this
(`Round66.gap_route`) needs the future of the trajectory after the gap to rule
out a "bounce" at `u` (entering the other branch instead of taking the chord).
Here the bounce is refuted *inside* the gap: a bounce forces a second transit
of the corridor `(v, wa 1, wa 2)` whose first three cells all occur strictly
before the next chord traversal, so corridor rigidity contradicts without any
look-ahead.  This is what makes the statement usable on a one-way-escape frame.
-/

theorem gap_route_theta (s : State) {T : Point → Prop} {u v : Point}
    {wa wb : Nat → Point} {La Lb : Nat}
    (ha0 : wa 0 = v) (hau : wa (La + 1) = u)
    (hb0 : wb 0 = v) (hbu : wb (Lb + 1) = u)
    (hLa : 1 ≤ La) (hLb : 1 ≤ Lb)
    (hinja : ∀ i j, i ≤ La + 1 → j ≤ La + 1 → wa i = wa j → i = j)
    (hinjb : ∀ i j, i ≤ Lb + 1 → j ≤ Lb + 1 → wb i = wb j → i = j)
    (hdisjb : ∀ j, j ≤ Lb + 1 → wb j ≠ wa 1)
    (hdisja : ∀ j, j ≤ La + 1 → wa j ≠ wb 1)
    (hdeg_u : ∀ q, usedEdge s u q → q = v ∨ q = wa La ∨ q = wb Lb ∨ ¬ T q)
    (hdeg_v : ∀ q, usedEdge s v q → q = u ∨ q = wa 1 ∨ q = wb 1 ∨ ¬ T q)
    (hchaina : ∀ j, 1 ≤ j → j ≤ La →
      ∀ q, usedEdge s (wa j) q → q = wa (j - 1) ∨ q = wa (j + 1) ∨ ¬ T q)
    (hchainb : ∀ j, 1 ≤ j → j ≤ Lb →
      ∀ q, usedEdge s (wb j) q → q = wb (j - 1) ∨ q = wb (j + 1) ∨ ¬ T q)
    {n m : Nat} (hnm : n < m) (hαn : arcAt s n = (u, v)) (hαm : arcAt s m = (u, v))
    (hnext : ∀ j, n < j → j < m → arcAt s j ≠ (u, v))
    (hstay : ∀ t, n ≤ t → t ≤ m → T (run s t).pos) :
    (m = n + 2 + La ∧ ∀ k, k ≤ La + 1 → (run s (n + 1 + k)).pos = wa k) ∨
    (m = n + 2 + Lb ∧ ∀ k, k ≤ Lb + 1 → (run s (n + 1 + k)).pos = wb k) := by
  have huv : u ≠ v := by
    intro h
    have e : wa 0 = wa (La + 1) := by rw [ha0, ← h, hau]
    have := hinja 0 (La + 1) (by omega) (by omega) e
    omega
  have hvpos : (run s (n + 1)).pos = v := congrArg Prod.snd hαn
  have hupos : (run s m).pos = u := congrArg Prod.fst hαm
  have hgap3 : 3 ≤ m - n := by
    have h2 := consecutive_alpha_gap_two s hnm hαn hαm
    by_cases h : m - n = 2
    · exfalso
      have hm2 : m = n + 2 := by omega
      have hrev : arcAt s (n + 1) = (v, u) := by
        show ((run s (n + 1)).pos, (run s (n + 1 + 1)).pos) = (v, u)
        rw [hvpos, show (run s (n + 1 + 1)).pos = u from by
          rw [show n + 1 + 1 = m by omega]; exact hupos]
      exact no_reverse_arc s hαn ⟨n + 1, hrev⟩
    · omega
  have hexit : (run s (n + 2)).pos = wa 1 ∨ (run s (n + 2)).pos = wb 1 := by
    have hT2 : T ((run s (n + 1 + 1)).pos) := hstay (n + 2) (by omega) (by omega)
    have hne : (run s (n + 1 + 1)).pos ≠ u := by
      intro hq
      refine no_reverse_arc s hαn ⟨n + 1, ?_⟩
      show ((run s (n + 1)).pos, (run s (n + 1 + 1)).pos) = (v, u)
      rw [hvpos, hq]
    exact exit_of_three s hdeg_v hvpos hT2 hne
  rcases hexit with h1 | h1
  · -- ===== branch `wa` =====
    have hM : ∀ k, k ≤ m - (n + 1) → T ((run s (n + 1 + k)).pos) :=
      fun k _ => hstay (n + 1 + k) (by omega) (by omega)
    have hfwd := forced_fwd s hchaina (σ := n + 1) (M := m - (n + 1))
      (by rw [ha0]; exact hvpos) h1 hM
    by_cases hshort : m - (n + 1) ≤ La + 1
    · -- the gap ends exactly at the arrival at `u`
      have hposm : (run s (n + 1 + (m - (n + 1)))).pos = wa (m - (n + 1)) :=
        hfwd _ (by omega) hshort
      have hm_eq : n + 1 + (m - (n + 1)) = m := by omega
      have hposu : (run s (n + 1 + (m - (n + 1)))).pos = u := by
        rw [hm_eq]; exact hupos
      have hw : wa (m - (n + 1)) = u := hposm.symm.trans hposu
      have hidx : m - (n + 1) = La + 1 :=
        hinja _ _ hshort (by omega) (hw.trans hau.symm)
      refine Or.inl ⟨by omega, ?_⟩
      intro k hk
      exact hfwd k (by omega) hk
    · -- the ant reaches `u` strictly before `m`: this is the bounce
      have hτlt : n + 2 + La < m := by omega
      have hτM : La + 1 ≤ m - (n + 1) := by omega
      have hτu : (run s (n + 2 + La)).pos = u := by
        have hh := hfwd (La + 1) hτM (by omega)
        rw [show n + 1 + (La + 1) = n + 2 + La by omega, hau] at hh
        exact hh
      have hexb : (run s (n + 3 + La)).pos = wb Lb := by
        have hT : T ((run s (n + 2 + La + 1)).pos) :=
          hstay (n + 2 + La + 1) (by omega) (by omega)
        have hne_v : (run s (n + 2 + La + 1)).pos ≠ v := by
          intro hq
          have harc : arcAt s (n + 2 + La) = (u, v) := by
            show ((run s (n + 2 + La)).pos, (run s (n + 2 + La + 1)).pos) = (u, v)
            rw [hτu, hq]
          exact hnext (n + 2 + La) (by omega) hτlt harc
        have hne_a : (run s (n + 2 + La + 1)).pos ≠ wa La := by
          intro hq
          have hprev : (run s (n + La + 1)).pos = wa La := by
            have hh := hfwd La (by omega) (by omega)
            rwa [show n + 1 + La = n + La + 1 by omega] at hh
          have hcur : (run s (n + La + 1 + 1)).pos = u := by
            rw [show n + La + 1 + 1 = n + 2 + La by omega]; exact hτu
          have hfe := forced_exit_ne_entry_source s (σ := n + La + 1) hprev hcur
          rw [show n + La + 1 + 2 = n + 2 + La + 1 by omega] at hfe
          exact hfe hq
        rcases exit_of_three s hdeg_u hτu hT hne_v with h | h
        · exact absurd h hne_a
        · rw [show n + 3 + La = n + 2 + La + 1 by omega]; exact h
      have hMb : ∀ k, k ≤ m - (n + 2 + La) → T ((run s (n + 2 + La + k)).pos) :=
        fun k _ => hstay (n + 2 + La + k) (by omega) (by omega)
      have hbwd := forced_bwd s hchainb (σ := n + 2 + La) (j := Lb + 1)
        (M := m - (n + 2 + La)) (by omega)
        (by rw [hbu]; exact hτu)
        (by
          rw [show Lb + 1 - 1 = Lb by omega]
          rw [show (n + 2 + La) + 1 = n + 3 + La by omega]
          exact hexb)
        hMb
      by_cases hback : m ≤ n + 2 + La + (Lb + 1)
      · have hk : m - (n + 2 + La) ≤ Lb + 1 := by omega
        have hpos := hbwd (m - (n + 2 + La)) (by omega) hk
        have hmeq : n + 2 + La + (m - (n + 2 + La)) = m := by omega
        rw [hmeq] at hpos
        have hw : wb (Lb + 1 - (m - (n + 2 + La))) = u := hpos.symm.trans hupos
        have hidx := hinjb _ (Lb + 1) (by omega) (by omega) (hw.trans hbu.symm)
        omega
      · have hTv : (run s (n + 2 + La + (Lb + 1))).pos = v := by
          have hh := hbwd (Lb + 1) (by omega) (by omega)
          rw [show Lb + 1 - (Lb + 1) = 0 by omega, hb0] at hh
          exact hh
        have hne_wb1 : (run s (n + 2 + La + (Lb + 1) + 1)).pos ≠ wb 1 := by
          intro hq
          have hprev : (run s (n + 2 + La + (Lb + 1) - 1)).pos = wb 1 := by
            have hh := hbwd Lb (by omega) (by omega)
            rw [show Lb + 1 - Lb = 1 by omega] at hh
            rw [show n + 2 + La + Lb = n + 2 + La + (Lb + 1) - 1 by omega] at hh
            exact hh
          have hcur : (run s (n + 2 + La + (Lb + 1) - 1 + 1)).pos = v := by
            rw [show n + 2 + La + (Lb + 1) - 1 + 1 = n + 2 + La + (Lb + 1) by omega]
            exact hTv
          have hfe := forced_exit_ne_entry_source s
            (σ := n + 2 + La + (Lb + 1) - 1) hprev hcur
          rw [show n + 2 + La + (Lb + 1) - 1 + 2
            = n + 2 + La + (Lb + 1) + 1 by omega] at hfe
          exact hfe hq
        have hT1 : (run s (n + 2 + La + (Lb + 1) + 1)).pos = wa 1 := by
          have hT : T ((run s (n + 2 + La + (Lb + 1) + 1)).pos) :=
            hstay (n + 2 + La + (Lb + 1) + 1) (by omega) (by omega)
          have hne_u : (run s (n + 2 + La + (Lb + 1) + 1)).pos ≠ u := by
            intro hq
            refine no_reverse_arc s hαn ⟨n + 2 + La + (Lb + 1), ?_⟩
            show ((run s (n + 2 + La + (Lb + 1))).pos,
              (run s (n + 2 + La + (Lb + 1) + 1)).pos) = (v, u)
            rw [hTv, hq]
          rcases exit_of_three s hdeg_v hTv hT hne_u with h | h
          · exact h
          · exact absurd h hne_wb1
        by_cases hfin : m = n + 2 + La + (Lb + 1) + 1
        · have hposm : (run s m).pos = wa 1 := by rw [hfin]; exact hT1
          have hw : wa 1 = u := hposm.symm.trans hupos
          have := hinja 1 (La + 1) (by omega) (by omega) (hw.trans hau.symm)
          omega
        · have hfin2 : n + 2 + La + (Lb + 1) + 2 ≤ m := by omega
          have hT2 : (run s (n + 2 + La + (Lb + 1) + 2)).pos = wa 2 := by
            have hT : T ((run s (n + 2 + La + (Lb + 1) + 2)).pos) :=
              hstay (n + 2 + La + (Lb + 1) + 2) (by omega) (by omega)
            have hedge : usedEdge s (wa 1)
                ((run s (n + 2 + La + (Lb + 1) + 1 + 1)).pos) := by
              have h := trajectory_usedEdge s (n + 2 + La + (Lb + 1) + 1)
              rw [hT1] at h
              rw [show n + 2 + La + (Lb + 1) + 1 + 1
                = n + 2 + La + (Lb + 1) + 2 by omega] at h
              exact h
            rcases hchaina 1 (by omega) (by omega) _ hedge with h | h | h
            · exfalso
              have hprev : (run s (n + 2 + La + (Lb + 1))).pos = wa 0 := by
                rw [ha0]; exact hTv
              have hfe := forced_exit_ne_entry_source s
                (σ := n + 2 + La + (Lb + 1)) hprev hT1
              rw [show n + 2 + La + (Lb + 1) + 2
                = n + 2 + La + (Lb + 1) + 1 + 1 by omega] at hfe
              exact hfe h
            · exact h
            · exact absurd hT h
          have hno : ∀ j, n + 2 < j → j < n + 2 + La + (Lb + 1) + 1 →
              (run s j).pos ≠ wa 1 := by
            intro j hj1 hj2 hjeq
            by_cases hjA : j ≤ n + 2 + La
            · have hk1 : j - (n + 1) ≤ La + 1 := by omega
              have hk2 : j - (n + 1) ≤ m - (n + 1) := by omega
              have hj : j = n + 1 + (j - (n + 1)) := by omega
              rw [hj, hfwd (j - (n + 1)) hk2 hk1] at hjeq
              have := hinja _ _ hk1 (by omega) hjeq
              omega
            · have hk1 : j - (n + 2 + La) ≤ Lb + 1 := by omega
              have hk2 : j - (n + 2 + La) ≤ m - (n + 2 + La) := by omega
              have hj : j = n + 2 + La + (j - (n + 2 + La)) := by omega
              rw [hj, hbwd (j - (n + 2 + La)) hk2 hk1] at hjeq
              exact hdisjb _ (by omega) hjeq
          have hbne := board_ne_of_no_revisit s (n := n + 2)
            (m := n + 2 + La + (Lb + 1) + 1) (q := wa 1) (by omega) h1 hno
          exact False.elim (no_same_corridor_transit s
            (p := v) (z := wa 1) (q := wa 2)
            (a := n + 1) (b := n + 2 + La + (Lb + 1))
            hvpos h1 (hfwd 2 (by omega) (by omega)) hTv hT1 hT2 hbne.symm)
  · -- ===== branch `wb` (mirror image) =====
    have hM : ∀ k, k ≤ m - (n + 1) → T ((run s (n + 1 + k)).pos) :=
      fun k _ => hstay (n + 1 + k) (by omega) (by omega)
    have hfwd := forced_fwd s hchainb (σ := n + 1) (M := m - (n + 1))
      (by rw [hb0]; exact hvpos) h1 hM
    by_cases hshort : m - (n + 1) ≤ Lb + 1
    · have hposm : (run s (n + 1 + (m - (n + 1)))).pos = wb (m - (n + 1)) :=
        hfwd _ (by omega) hshort
      have hm_eq : n + 1 + (m - (n + 1)) = m := by omega
      have hposu : (run s (n + 1 + (m - (n + 1)))).pos = u := by
        rw [hm_eq]; exact hupos
      have hw : wb (m - (n + 1)) = u := hposm.symm.trans hposu
      have hidx : m - (n + 1) = Lb + 1 := hinjb _ _ hshort (by omega) (hw.trans hbu.symm)
      refine Or.inr ⟨by omega, ?_⟩
      intro k hk
      exact hfwd k (by omega) hk
    · have hτlt : n + 2 + Lb < m := by omega
      have hτM : Lb + 1 ≤ m - (n + 1) := by omega
      have hτu : (run s (n + 2 + Lb)).pos = u := by
        have hh := hfwd (Lb + 1) hτM (by omega)
        rw [show n + 1 + (Lb + 1) = n + 2 + Lb by omega, hbu] at hh
        exact hh
      have hexa : (run s (n + 3 + Lb)).pos = wa La := by
        have hT : T ((run s (n + 2 + Lb + 1)).pos) :=
          hstay (n + 2 + Lb + 1) (by omega) (by omega)
        have hne_v : (run s (n + 2 + Lb + 1)).pos ≠ v := by
          intro hq
          have harc : arcAt s (n + 2 + Lb) = (u, v) := by
            show ((run s (n + 2 + Lb)).pos, (run s (n + 2 + Lb + 1)).pos) = (u, v)
            rw [hτu, hq]
          exact hnext (n + 2 + Lb) (by omega) hτlt harc
        have hne_b : (run s (n + 2 + Lb + 1)).pos ≠ wb Lb := by
          intro hq
          have hprev : (run s (n + Lb + 1)).pos = wb Lb := by
            have hh := hfwd Lb (by omega) (by omega)
            rwa [show n + 1 + Lb = n + Lb + 1 by omega] at hh
          have hcur : (run s (n + Lb + 1 + 1)).pos = u := by
            rw [show n + Lb + 1 + 1 = n + 2 + Lb by omega]; exact hτu
          have hfe := forced_exit_ne_entry_source s (σ := n + Lb + 1) hprev hcur
          rw [show n + Lb + 1 + 2 = n + 2 + Lb + 1 by omega] at hfe
          exact hfe hq
        rcases exit_of_three s hdeg_u hτu hT hne_v with h | h
        · rw [show n + 3 + Lb = n + 2 + Lb + 1 by omega]; exact h
        · exact absurd h hne_b
      have hMb : ∀ k, k ≤ m - (n + 2 + Lb) → T ((run s (n + 2 + Lb + k)).pos) :=
        fun k _ => hstay (n + 2 + Lb + k) (by omega) (by omega)
      have hbwd := forced_bwd s hchaina (σ := n + 2 + Lb) (j := La + 1)
        (M := m - (n + 2 + Lb)) (by omega)
        (by rw [hau]; exact hτu)
        (by
          rw [show La + 1 - 1 = La by omega]
          rw [show (n + 2 + Lb) + 1 = n + 3 + Lb by omega]
          exact hexa)
        hMb
      by_cases hback : m ≤ n + 2 + Lb + (La + 1)
      · have hk : m - (n + 2 + Lb) ≤ La + 1 := by omega
        have hpos := hbwd (m - (n + 2 + Lb)) (by omega) hk
        have hmeq : n + 2 + Lb + (m - (n + 2 + Lb)) = m := by omega
        rw [hmeq] at hpos
        have hw : wa (La + 1 - (m - (n + 2 + Lb))) = u := hpos.symm.trans hupos
        have hidx := hinja _ (La + 1) (by omega) (by omega) (hw.trans hau.symm)
        omega
      · have hTv : (run s (n + 2 + Lb + (La + 1))).pos = v := by
          have hh := hbwd (La + 1) (by omega) (by omega)
          rw [show La + 1 - (La + 1) = 0 by omega, ha0] at hh
          exact hh
        have hne_wa1 : (run s (n + 2 + Lb + (La + 1) + 1)).pos ≠ wa 1 := by
          intro hq
          have hprev : (run s (n + 2 + Lb + (La + 1) - 1)).pos = wa 1 := by
            have hh := hbwd La (by omega) (by omega)
            rw [show La + 1 - La = 1 by omega] at hh
            rw [show n + 2 + Lb + La = n + 2 + Lb + (La + 1) - 1 by omega] at hh
            exact hh
          have hcur : (run s (n + 2 + Lb + (La + 1) - 1 + 1)).pos = v := by
            rw [show n + 2 + Lb + (La + 1) - 1 + 1 = n + 2 + Lb + (La + 1) by omega]
            exact hTv
          have hfe := forced_exit_ne_entry_source s
            (σ := n + 2 + Lb + (La + 1) - 1) hprev hcur
          rw [show n + 2 + Lb + (La + 1) - 1 + 2
            = n + 2 + Lb + (La + 1) + 1 by omega] at hfe
          exact hfe hq
        have hT1 : (run s (n + 2 + Lb + (La + 1) + 1)).pos = wb 1 := by
          have hT : T ((run s (n + 2 + Lb + (La + 1) + 1)).pos) :=
            hstay (n + 2 + Lb + (La + 1) + 1) (by omega) (by omega)
          have hne_u : (run s (n + 2 + Lb + (La + 1) + 1)).pos ≠ u := by
            intro hq
            refine no_reverse_arc s hαn ⟨n + 2 + Lb + (La + 1), ?_⟩
            show ((run s (n + 2 + Lb + (La + 1))).pos,
              (run s (n + 2 + Lb + (La + 1) + 1)).pos) = (v, u)
            rw [hTv, hq]
          rcases exit_of_three s hdeg_v hTv hT hne_u with h | h
          · exact absurd h hne_wa1
          · exact h
        by_cases hfin : m = n + 2 + Lb + (La + 1) + 1
        · have hposm : (run s m).pos = wb 1 := by rw [hfin]; exact hT1
          have hw : wb 1 = u := hposm.symm.trans hupos
          have := hinjb 1 (Lb + 1) (by omega) (by omega) (hw.trans hbu.symm)
          omega
        · have hfin2 : n + 2 + Lb + (La + 1) + 2 ≤ m := by omega
          have hT2 : (run s (n + 2 + Lb + (La + 1) + 2)).pos = wb 2 := by
            have hT : T ((run s (n + 2 + Lb + (La + 1) + 2)).pos) :=
              hstay (n + 2 + Lb + (La + 1) + 2) (by omega) (by omega)
            have hedge : usedEdge s (wb 1)
                ((run s (n + 2 + Lb + (La + 1) + 1 + 1)).pos) := by
              have h := trajectory_usedEdge s (n + 2 + Lb + (La + 1) + 1)
              rw [hT1] at h
              rw [show n + 2 + Lb + (La + 1) + 1 + 1
                = n + 2 + Lb + (La + 1) + 2 by omega] at h
              exact h
            rcases hchainb 1 (by omega) (by omega) _ hedge with h | h | h
            · exfalso
              have hprev : (run s (n + 2 + Lb + (La + 1))).pos = wb 0 := by
                rw [hb0]; exact hTv
              have hfe := forced_exit_ne_entry_source s
                (σ := n + 2 + Lb + (La + 1)) hprev hT1
              rw [show n + 2 + Lb + (La + 1) + 2
                = n + 2 + Lb + (La + 1) + 1 + 1 by omega] at hfe
              exact hfe h
            · exact h
            · exact absurd hT h
          have hno : ∀ j, n + 2 < j → j < n + 2 + Lb + (La + 1) + 1 →
              (run s j).pos ≠ wb 1 := by
            intro j hj1 hj2 hjeq
            by_cases hjA : j ≤ n + 2 + Lb
            · have hk1 : j - (n + 1) ≤ Lb + 1 := by omega
              have hk2 : j - (n + 1) ≤ m - (n + 1) := by omega
              have hj : j = n + 1 + (j - (n + 1)) := by omega
              rw [hj, hfwd (j - (n + 1)) hk2 hk1] at hjeq
              have := hinjb _ _ hk1 (by omega) hjeq
              omega
            · have hk1 : j - (n + 2 + Lb) ≤ La + 1 := by omega
              have hk2 : j - (n + 2 + Lb) ≤ m - (n + 2 + Lb) := by omega
              have hj : j = n + 2 + Lb + (j - (n + 2 + Lb)) := by omega
              rw [hj, hbwd (j - (n + 2 + Lb)) hk2 hk1] at hjeq
              exact hdisja _ (by omega) hjeq
          have hbne := board_ne_of_no_revisit s (n := n + 2)
            (m := n + 2 + Lb + (La + 1) + 1) (q := wb 1) (by omega) h1 hno
          exact False.elim (no_same_corridor_transit s
            (p := v) (z := wb 1) (q := wb 2)
            (a := n + 1) (b := n + 2 + Lb + (La + 1))
            hvpos h1 (hfwd 2 (by omega) (by omega)) hTv hT1 hT2 hbne.symm)

/-! ## 7. Escape-aware pigeonhole: no three consecutive complete gaps -/

/-- Consecutive traversals of an arc are at least three steps apart (a gap of
two would traverse the reverse arc). -/
theorem three_le_alpha_gap (s : State) {u v : Point} {n m : Nat} (hnm : n < m)
    (hαn : arcAt s n = (u, v)) (hαm : arcAt s m = (u, v)) : 3 ≤ m - n := by
  have h2 := consecutive_alpha_gap_two s hnm hαn hαm
  by_cases h : m - n = 2
  · exfalso
    have hm2 : m = n + 2 := by omega
    have hv : (run s (n + 1)).pos = v := congrArg Prod.snd hαn
    have hu : (run s (n + 1 + 1)).pos = u := by
      rw [show n + 1 + 1 = m by omega]
      exact congrArg Prod.fst hαm
    have hrev : arcAt s (n + 1) = (v, u) := by
      show ((run s (n + 1)).pos, (run s (n + 1 + 1)).pos) = (v, u)
      rw [hv, hu]
    exact no_reverse_arc s hαn ⟨n + 1, hrev⟩
  · omega

/-- A degree-two branch cell cannot be entered twice from the same neighbour,
even when it is allowed to have further used edges leaving `T`: such an exit
would be permanent (`T`-membership of both entry targets rules it out). -/
theorem no_reenter_branch_cell (s : State) {T : Point → Prop} {p z z' : Point} {a b : Nat}
    (hab : a < b)
    (ha0 : (run s a).pos = p) (ha1 : (run s (a + 1)).pos = z)
    (hb0 : (run s b).pos = p) (hb1 : (run s (b + 1)).pos = z)
    (hneigh : ∀ q, usedEdge s z q → q = p ∨ q = z' ∨ ¬ T q)
    (hTa : T ((run s (a + 2)).pos)) (hTb : T ((run s (b + 2)).pos))
    (hno : ∀ j, a + 1 < j → j < b + 1 → (run s j).pos ≠ z) : False := by
  have ha2 : (run s (a + 2)).pos = z' := by
    have hedge : usedEdge s z ((run s (a + 2)).pos) := by
      have h := trajectory_usedEdge s (a + 1)
      rw [ha1] at h
      exact h
    rcases hneigh _ hedge with h | h | h
    · exact absurd h (forced_exit_ne_entry_source s ha0 ha1)
    · exact h
    · exact absurd hTa h
  have hb2 : (run s (b + 2)).pos = z' := by
    have hedge : usedEdge s z ((run s (b + 2)).pos) := by
      have h := trajectory_usedEdge s (b + 1)
      rw [hb1] at h
      exact h
    rcases hneigh _ hedge with h | h | h
    · exact absurd h (forced_exit_ne_entry_source s hb0 hb1)
    · exact h
    · exact absurd hTb h
  exact no_same_corridor_transit_of_no_revisit s hab ha0 ha1 ha2 hb0 hb1 hb2 hno

/-- Two consecutive returns along the **same** branch are impossible. -/
theorem two_gaps_same_branch_false_escape (s : State) {T : Point → Prop} {v : Point}
    {wa : Nat → Point} {La : Nat}
    (hchain : ∀ j, 1 ≤ j → j ≤ La →
      ∀ q, usedEdge s (wa j) q → q = wa (j - 1) ∨ q = wa (j + 1) ∨ ¬ T q)
    (hinj : ∀ i j, i ≤ La + 1 → j ≤ La + 1 → wa i = wa j → i = j)
    (ha0 : wa 0 = v) (hLa : 1 ≤ La)
    {n m : Nat} (hm : m = n + 2 + La)
    (hpos : ∀ k, k ≤ La + 1 → (run s (n + 1 + k)).pos = wa k)
    (hβ0 : (run s (m + 1)).pos = v) (hβ1 : (run s (m + 2)).pos = wa 1)
    (hTa : T ((run s (n + 3)).pos)) (hTb : T ((run s (m + 3)).pos)) : False := by
  refine no_reenter_branch_cell s (T := T) (p := v) (z := wa 1) (z' := wa 2)
    (a := n + 1) (b := m + 1) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← ha0]
    exact hpos 0 (by omega)
  · exact hpos 1 (by omega)
  · exact hβ0
  · exact hβ1
  · intro q hq
    rcases hchain 1 (by omega) (by omega) q hq with h | h | h
    · exact Or.inl (by rw [← ha0]; exact h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [show n + 1 + 2 = n + 3 by omega]
    exact hTa
  · rw [show m + 1 + 2 = m + 3 by omega]
    exact hTb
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

/-- Two returns along the same branch, separated by a return along the *other*
branch, are impossible. -/
theorem alternating_branch_false_escape (s : State) {T : Point → Prop} {v : Point}
    {wa wb : Nat → Point} {La Lb : Nat}
    (hchain : ∀ j, 1 ≤ j → j ≤ La →
      ∀ q, usedEdge s (wa j) q → q = wa (j - 1) ∨ q = wa (j + 1) ∨ ¬ T q)
    (hinj : ∀ i j, i ≤ La + 1 → j ≤ La + 1 → wa i = wa j → i = j)
    (hdisjb : ∀ j, j ≤ Lb + 1 → wb j ≠ wa 1)
    (ha0 : wa 0 = v) (hwb0 : wb 0 = v) (hLa : 1 ≤ La)
    {n m k : Nat} (hm : m = n + 2 + La)
    (hposa : ∀ i, i ≤ La + 1 → (run s (n + 1 + i)).pos = wa i)
    (hk : k = m + 2 + Lb)
    (hposb : ∀ i, i ≤ Lb + 1 → (run s (m + 1 + i)).pos = wb i)
    (hγ0 : (run s (k + 1)).pos = v) (hγ1 : (run s (k + 2)).pos = wa 1)
    (hTa : T ((run s (n + 3)).pos)) (hTb : T ((run s (k + 3)).pos)) : False := by
  refine no_reenter_branch_cell s (T := T) (p := v) (z := wa 1) (z' := wa 2)
    (a := n + 1) (b := k + 1) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← ha0]
    exact hposa 0 (by omega)
  · exact hposa 1 (by omega)
  · exact hγ0
  · exact hγ1
  · intro q hq
    rcases hchain 1 (by omega) (by omega) q hq with h | h | h
    · exact Or.inl (by rw [← ha0]; exact h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [show n + 1 + 2 = n + 3 by omega]
    exact hTa
  · rw [show k + 1 + 2 = k + 3 by omega]
    exact hTb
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

/-! ## 8. Main theorem: the escape-frame theta bound -/

/-- **`mult <= 3` on a theta that may be escaped but never re-entered.**

Hypotheses (see the module header for why they are the right frame for
`r(used) = 2`):

* `hdeg_u`, `hdeg_v`, `hchain1`, `hchain2` : every used edge incident with a
  theta cell is a theta edge or leaves `Theta`;
* `honeway` : the one-way door --- no step re-enters `Theta` from outside.

Conclusion: the chord arc `(u,v)` is traversed at most three times in the first
`N` steps.

This is the **non-empty** replacement for `Round66.mult_le_three_of_theta`:
a fourth traversal is impossible, so three is the sharp bound, matching the
Round-66 numerics (`chord_mult_3` occurs on `k = 13` theta-shaped used graphs,
`mult >= 4` never occurs). -/
theorem mult_le_three_of_theta_escape (s : State) (N : Nat) {u v : Point}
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
    (honeway : ∀ t,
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
      fun t ht => inside_of_later s honeway ht hT4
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

/-! ## 9. Static form of the one-way door

The dynamic condition `honeway` is equivalent (for this purpose) to a *static*
condition on the used graph: no used edge goes from outside `Theta` into
`Theta`.  This is the form a cycle-rank argument produces: if a tree component
outside the theta were attached twice, it would contribute an extra independent
cycle, so rank two forces a single attachment, and a single attachment cannot
be crossed back (`Round64.no_reverse_arc`). -/

theorem honeway_of_edge_door (s : State) {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (hdoor : ∀ x y, ¬ Theta w1 w2 L1 L2 x → Theta w1 w2 L1 L2 y →
      ¬ usedEdge s x y) :
    ∀ t, ¬ Theta w1 w2 L1 L2 (run s t).pos →
      Theta w1 w2 L1 L2 (run s (t + 1)).pos → False :=
  fun t h1 h2 => hdoor _ _ h1 h2 (trajectory_usedEdge s t)

/-- **Static-door form of the escape-frame theta bound.** -/
theorem mult_le_three_of_theta_door (s : State) (N : Nat) {u v : Point}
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
      ¬ usedEdge s x y) :
    mult s N (u, v) ≤ 3 :=
  mult_le_three_of_theta_escape s N h10 h1u h20 h2u hL1 hL2 hinj1 hinj2
    hdisj2 hdisj1 hdeg_u hdeg_v hchain1 hchain2
    (honeway_of_edge_door s hdoor)

end LangtonsAnt.Round67
