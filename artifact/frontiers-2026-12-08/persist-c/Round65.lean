/-
  Round65.lean -- Round 65 kernel contribution (track C).

  Track C target: unconditional visited-cell growth bounds and the confinement
  window / cycle-rank bounds (H') `mult - 1 <= r(used)` and (H'')
  `mult <= 1 + #routes`.

  This round kernelizes the *local mechanism* behind both bounds, and it does
  so **unconditionally**: none of the theorems below assume
  `CycleThroughAlpha` (which only holds when `r(used) = 1`).

  Main new theorems

  * `return_walk_no_alpha_edge`
      Between two consecutive traversals of the directed arc `alpha = (u,v)`
      during which `u` is not revisited, the returning walk never uses the
      *undirected* edge `{u,v}`.  Reason: the only trajectory-realisation of
      `{u,v}` other than `alpha` itself would be the reverse arc `(v,u)`,
      which `Round64.no_reverse_arc` forbids.
      This is the kernel form of the Round-64 insight "the third branch of a
      theta is the direct `u-v` edge, so it can never be a return route".

  * `no_same_corridor_transit`
      The ant can traverse the same three-cell corridor `p -> z -> q` at two
      different times only if the colour of the middle cell `z` is the *same*
      on both traversals.  (Entry direction and exit direction are both
      forced by the two cells, and `turn` is injective in the colour at a
      fixed entry direction.)

  * `no_same_corridor_transit_of_no_revisit`
      Hence a corridor whose middle cell is not revisited in between can
      never be traversed twice (`Round62.board_ne_of_no_revisit`).

  * `forced_exit_ne_entry_source`
      At a cell the ant entered from `p`, it can never leave back to `p`.

  * `forced_exit_of_two_neighbours` / `no_reenter_deg2_cell`
      A cell whose only used-graph neighbours are `p` and `z'` cannot be
      entered twice from `p` without being revisited in between: both entries
      are forced to leave to `z'`, which contradicts corridor rigidity.  This
      is exactly the "degree-two branch cell cannot be reused by a second
      return" step.

  * `mult_le_two_via_corridor_rigidity`
      An independent re-derivation of Round 64's `r = 1` theorem through the
      corridor-rigidity route, used here as an internal consistency check of
      the new machinery.
-/
import Round64

namespace LangtonsAnt.Round65

open LangtonsAnt
open LangtonsAnt.Round62
open LangtonsAnt.Round63
open LangtonsAnt.Round64

/-! ## 0. Colours are recoverable from turns -/

theorem left_ne_right (d : Direction) : d.left ≠ d.right := by
  cases d <;> simp [Direction.left, Direction.right]

/-- At a fixed entry direction, `turn` is injective in the colour. -/
theorem turn_color_inj {c₁ c₂ : Bool} {d : Direction}
    (h : turn c₁ d = turn c₂ d) : c₁ = c₂ := by
  cases d <;> cases c₁ <;> cases c₂ <;>
    simp_all [turn, Direction.left, Direction.right]

/-! ## 1. The used graph seen through arcs -/

/-- `usedEdge` is exactly "some arc of the trajectory is this pair, in one of
the two orientations". -/
theorem usedEdge_iff_arcAt (s : State) (x y : Point) :
    usedEdge s x y ↔ (∃ t, arcAt s t = (x, y)) ∨ (∃ t, arcAt s t = (y, x)) := by
  constructor
  · rintro (⟨n, hx, hy⟩ | ⟨n, hx, hy⟩)
    · exact Or.inl ⟨n, Prod.ext hx.symm hy.symm⟩
    · exact Or.inr ⟨n, Prod.ext hx.symm hy.symm⟩
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · have h' : ((run s t).pos, (run s (t + 1)).pos) = (x, y) := ht
      have h1 : (run s t).pos = x := congrArg Prod.fst h'
      have h2 : (run s (t + 1)).pos = y := congrArg Prod.snd h'
      exact Or.inl ⟨t, h1.symm, h2.symm⟩
    · have h' : ((run s t).pos, (run s (t + 1)).pos) = (y, x) := ht
      have h1 : (run s t).pos = y := congrArg Prod.fst h'
      have h2 : (run s (t + 1)).pos = x := congrArg Prod.snd h'
      exact Or.inr ⟨t, h1.symm, h2.symm⟩

/-- The source and the target of an arc determine the step direction: the ant
must leave the source along the unique direction that reaches the target. -/
theorem moveDir_eq_of_arc {s : State} {n : Nat} {x y : Point}
    (h : arcAt s n = (x, y)) : move x (moveDir s n) = y := by
  have h' : ((run s n).pos, (run s (n + 1)).pos) = (x, y) := h
  have hp : (run s n).pos = x := congrArg Prod.fst h'
  have hq : (run s (n + 1)).pos = y := congrArg Prod.snd h'
  have hstep := pos_succ_moveDir s n
  rw [hp, hq] at hstep
  exact hstep.symm

/-- The turn actually performed at time `τ` is `moveDir s τ`, with the cell
`z` made explicit. -/
theorem moveDir_at (s : State) (τ : Nat) {z : Point} (hz : (run s τ).pos = z) :
    moveDir s τ = turn ((run s τ).board z) ((run s τ).dir) := by
  unfold moveDir
  rw [hz]

/-! ## 2. The direct `u-v` edge is never a return route -/

/-- Inside a `u`-avoiding interval, the arc `(u,v)` is not used. -/
theorem no_alpha_edge_forward (s : State) {u v : Point} {n m : Nat}
    (hno : ∀ j, n < j → j < m → (run s j).pos ≠ u) :
    ∀ t, n < t → t < m → ¬ ((run s t).pos = u ∧ (run s (t + 1)).pos = v) := by
  intro t hnt htm h
  exact hno t hnt htm h.1

/-- The reverse arc `(v,u)` never occurs at all (`Round64.no_reverse_arc`),
written in the form needed below. -/
theorem no_backward_step_between_alpha (s : State) {u v : Point} {n m : Nat}
    (hnm : n < m) (hαn : arcAt s n = (u, v)) (_hαm : arcAt s m = (u, v))
    (hno : ∀ j, n < j → j < m → (run s j).pos ≠ u) :
    ∀ t, n ≤ t → t < m → ¬ ((run s t).pos = v ∧ (run s (t + 1)).pos = u) := by
  intro t hnt htm h
  have hvu : v ≠ u := by
    intro hvu
    have hstep := pos_succ_moveDir s n
    have hsrc : (run s n).pos = u := congrArg Prod.fst hαn
    have htgt : (run s (n + 1)).pos = v := congrArg Prod.snd hαn
    refine move_ne_self (run s n).pos (moveDir s n) ?_
    rw [← hstep, htgt, hvu, hsrc]
  by_cases htn : t = n
  · subst htn
    exact hvu (h.1.symm.trans (congrArg Prod.fst hαn))
  · by_cases hlast : t + 1 = m
    · have hrev : arcAt s t = (v, u) := Prod.ext h.1 h.2
      exact no_reverse_arc s hαn ⟨t, hrev⟩
    · have ht1m : t + 1 < m := by omega
      exact hno (t + 1) (by omega) ht1m h.2

/-- **The direct edge is never a return route.**  Between two consecutive
traversals of the directed arc `alpha = (u,v)`, with `u` not revisited in
between, no step of the returning walk uses the undirected edge `{u,v}`: not in
the forward orientation (that would revisit `u`) and not in the backward
orientation (that is the forbidden reverse arc).

The returning walk runs from `v` (at time `n+1`) to `u` (at time `m`) and has
`m - n - 1` steps; `k` indexes those steps. -/
theorem return_walk_no_alpha_edge (s : State) {u v : Point} {n m : Nat}
    (hnm : n < m) (hαn : arcAt s n = (u, v)) (hαm : arcAt s m = (u, v))
    (hno : ∀ j, n < j → j < m → (run s j).pos ≠ u) :
    ∀ k, k < m - n - 1 →
      ¬ ((run s (n + 1 + k)).pos = u ∧ (run s (n + 1 + k + 1)).pos = v) ∧
      ¬ ((run s (n + 1 + k)).pos = v ∧ (run s (n + 1 + k + 1)).pos = u) := by
  intro k hk
  have htk : n + 1 + k < m := by omega
  constructor
  · exact no_alpha_edge_forward s hno (n + 1 + k) (by omega) htk
  · exact no_backward_step_between_alpha s hnm hαn hαm hno (n + 1 + k) (by omega) htk

/-- The same statement in `UPath` form: the returning walk is a `u`-avoiding
walk in `usedEdge s`. -/
theorem return_walk_is_upath (s : State) {u v : Point} {n m : Nat}
    (hnm : n < m) (_hαn : arcAt s n = (u, v)) (_hαm : arcAt s m = (u, v))
    (hno : ∀ j, n < j → j < m → (run s j).pos ≠ u) :
    UPath (usedEdge s) u ((run s (n + 1)).pos) ((run s m).pos) (m - (n + 1))
      (fun k => (run s (n + 1 + k)).pos) :=
  trajectory_upath s (a := n + 1) (b := m) (by omega)
    (fun j hj1 hj2 => hno j (by omega) hj2)

/-- The two endpoints of an arc are distinct. -/
theorem ne_of_arcAt (s : State) {n : Nat} {x y : Point} (h : arcAt s n = (x, y)) :
    x ≠ y := by
  intro hxy
  have h' : ((run s n).pos, (run s (n + 1)).pos) = (x, y) := h
  have h1 : (run s n).pos = x := congrArg Prod.fst h'
  have h2 : (run s (n + 1)).pos = y := congrArg Prod.snd h'
  have hstep := pos_succ_moveDir s n
  rw [h1, h2] at hstep
  exact move_ne_self x (moveDir s n) (hstep.symm.trans hxy.symm)

/-- Two distinct traversals of the same directed arc are at least two steps
apart, so every return segment has at least one step. -/
theorem consecutive_alpha_gap_two (s : State) {u v : Point} {n m : Nat}
    (hnm : n < m) (hαn : arcAt s n = (u, v)) (hαm : arcAt s m = (u, v)) :
    2 ≤ m - n := by
  by_cases h : m = n + 1
  · exfalso
    have hun : (run s m).pos = u := congrArg Prod.fst hαm
    have hvn : (run s (n + 1)).pos = v := congrArg Prod.snd hαn
    rw [h] at hun
    exact ne_of_arcAt s hαn (hvn.symm.trans hun).symm
  · omega

/-! ## 2b. Arrival-state rigidity at the target of `alpha` -/

/-- After traversing `alpha = (u,v)` the ant sits at `v` facing the same
direction every time: the direction of a step is determined by its two cells. -/
theorem alpha_arrival_dir_eq (s : State) {u v : Point} {n m : Nat}
    (hαn : arcAt s n = (u, v)) (hαm : arcAt s m = (u, v)) :
    (run s (n + 1)).dir = (run s (m + 1)).dir := by
  rw [dir_succ_moveDir s n, dir_succ_moveDir s m]
  exact move_inj u ((moveDir_eq_of_arc hαn).trans (moveDir_eq_of_arc hαm).symm)

/-- **Two return prefixes, not more.**  Two traversals of `alpha` that find the
same colour at `v` leave `v` towards the same cell, because the entry direction
at `v` is the same and `turn` is a function of the colour.  Hence the first
cell of a return segment is determined by the colour of `v` alone, i.e. there
are at most two possible return prefixes. -/
theorem return_first_step_eq_of_color_eq (s : State) {u v : Point} {n m : Nat}
    (hαn : arcAt s n = (u, v)) (hαm : arcAt s m = (u, v))
    (hc : (run s (n + 1)).board v = (run s (m + 1)).board v) :
    (run s (n + 2)).pos = (run s (m + 2)).pos := by
  have hdir : (run s (n + 1)).dir = (run s (m + 1)).dir := alpha_arrival_dir_eq s hαn hαm
  have hpv : (run s (n + 1)).pos = v := congrArg Prod.snd hαn
  have hpv' : (run s (m + 1)).pos = v := congrArg Prod.snd hαm
  have hmd : moveDir s (n + 1) = moveDir s (m + 1) := by
    have e1 : moveDir s (n + 1) =
        turn ((run s (n + 1)).board v) ((run s (n + 1)).dir) :=
      moveDir_at s (n + 1) hpv
    have e2 : moveDir s (m + 1) =
        turn ((run s (m + 1)).board v) ((run s (m + 1)).dir) :=
      moveDir_at s (m + 1) hpv'
    rw [e1, e2, hdir, hc]
  have s1 : (run s (n + 2)).pos = move v (moveDir s (m + 1)) :=
    (pos_succ_moveDir s (n + 1)).trans (by rw [hpv, hmd])
  have s2 : (run s (m + 2)).pos = move v (moveDir s (m + 1)) :=
    (pos_succ_moveDir s (m + 1)).trans (by rw [hpv'])
  exact s1.trans s2.symm

/-! ## 3. Corridor rigidity -/

/-- Two transits of the same corridor start in the same direction: the
direction of a step is determined by the two cells it joins. -/
theorem entry_dir_eq (s : State) {p z : Point} {a b : Nat}
    (ha0 : (run s a).pos = p) (ha1 : (run s (a + 1)).pos = z)
    (hb0 : (run s b).pos = p) (hb1 : (run s (b + 1)).pos = z) :
    moveDir s a = moveDir s b := by
  have h1 : move p (moveDir s a) = z := by
    have h := pos_succ_moveDir s a
    rw [ha0, ha1] at h
    exact h.symm
  have h2 : move p (moveDir s b) = z := by
    have h := pos_succ_moveDir s b
    rw [hb0, hb1] at h
    exact h.symm
  exact move_inj p (h1.trans h2.symm)

/-- Two transits of the same corridor end in the same direction. -/
theorem exit_dir_eq (s : State) {z w : Point} {a b : Nat}
    (ha1 : (run s (a + 1)).pos = z) (ha2 : (run s (a + 2)).pos = w)
    (hb1 : (run s (b + 1)).pos = z) (hb2 : (run s (b + 2)).pos = w) :
    moveDir s (a + 1) = moveDir s (b + 1) := by
  have h1 : move z (moveDir s (a + 1)) = w := by
    have h := pos_succ_moveDir s (a + 1)
    rw [ha1, ha2] at h
    exact h.symm
  have h2 : move z (moveDir s (b + 1)) = w := by
    have h := pos_succ_moveDir s (b + 1)
    rw [hb1, hb2] at h
    exact h.symm
  exact move_inj z (h1.trans h2.symm)

/-- **Corridor rigidity (unconditional).**  A fixed three-cell corridor
`p -> z -> q` cannot be traversed twice with different colours at the middle
cell `z`.

Both transits enter `z` along the unique direction `p -> z` and leave along the
unique direction `z -> q`; the turn is determined by the colour of `z`, and
`turn` is injective in the colour at a fixed entry direction. -/
theorem no_same_corridor_transit (s : State) {p z q : Point} {a b : Nat}
    (ha0 : (run s a).pos = p) (ha1 : (run s (a + 1)).pos = z)
    (ha2 : (run s (a + 2)).pos = q)
    (hb0 : (run s b).pos = p) (hb1 : (run s (b + 1)).pos = z)
    (hb2 : (run s (b + 2)).pos = q)
    (hcolor : (run s (a + 1)).board z ≠ (run s (b + 1)).board z) : False := by
  have hentry : moveDir s a = moveDir s b := entry_dir_eq s ha0 ha1 hb0 hb1
  have hexit : moveDir s (a + 1) = moveDir s (b + 1) := exit_dir_eq s ha1 ha2 hb1 hb2
  have hentry' : (run s (a + 1)).dir = (run s (b + 1)).dir := by
    rw [dir_succ_moveDir s a, dir_succ_moveDir s b]
    exact hentry
  have hturn : turn ((run s (a + 1)).board z) ((run s (a + 1)).dir) =
      turn ((run s (b + 1)).board z) ((run s (b + 1)).dir) := by
    have e1 : moveDir s (a + 1) =
        turn ((run s (a + 1)).board z) ((run s (a + 1)).dir) :=
      moveDir_at s (a + 1) ha1
    have e2 : moveDir s (b + 1) =
        turn ((run s (b + 1)).board z) ((run s (b + 1)).dir) :=
      moveDir_at s (b + 1) hb1
    rw [← e1, hexit, e2]
  rw [hentry'] at hturn
  exact hcolor (turn_color_inj hturn)

/-- Corridor rigidity plus "the middle cell was not revisited in between". -/
theorem no_same_corridor_transit_of_no_revisit (s : State) {p z q : Point} {a b : Nat}
    (hab : a < b)
    (ha0 : (run s a).pos = p) (ha1 : (run s (a + 1)).pos = z)
    (ha2 : (run s (a + 2)).pos = q)
    (hb0 : (run s b).pos = p) (hb1 : (run s (b + 1)).pos = z)
    (hb2 : (run s (b + 2)).pos = q)
    (hno : ∀ j, a + 1 < j → j < b + 1 → (run s j).pos ≠ z) : False := by
  have hcolor : (run s (a + 1)).board z ≠ (run s (b + 1)).board z :=
    (board_ne_of_no_revisit s (n := a + 1) (m := b + 1) (q := z) (by omega) ha1
      hno).symm
  exact no_same_corridor_transit s ha0 ha1 ha2 hb0 hb1 hb2 hcolor

/-! ## 4. Degree-two forcing -/

/-- At a cell entered from `p`, the ant never leaves back to `p`.  The time of
the entry is written `σ + 1`, so that all index arithmetic stays definitional. -/
theorem forced_exit_ne_entry_source (s : State) {p z : Point} {σ : Nat}
    (hprev : (run s σ).pos = p) (hz : (run s (σ + 1)).pos = z) :
    (run s (σ + 2)).pos ≠ p := by
  intro hnext
  have hin : move p (moveDir s σ) = z := by
    have h := pos_succ_moveDir s σ
    rw [hprev, hz] at h
    exact h.symm
  have hout : move z (moveDir s (σ + 1)) = p := by
    have h : (run s (σ + 2)).pos = move (run s (σ + 1)).pos (moveDir s (σ + 1)) :=
      pos_succ_moveDir s (σ + 1)
    rw [hz, hnext] at h
    exact h.symm
  have haxis : (moveDir s σ).horizontal = (moveDir s (σ + 1)).horizontal :=
    move_opposite_horizontal hin hout
  have hdir : (run s (σ + 1)).dir = moveDir s σ := dir_succ_moveDir s σ
  have hturn : (moveDir s (σ + 1)).horizontal ≠ (run s (σ + 1)).dir.horizontal :=
    turn_horizontal_ne ((run s (σ + 1)).board ((run s (σ + 1)).pos)) ((run s (σ + 1)).dir)
  rw [hdir] at hturn
  exact hturn haxis.symm

/-- If the only used-graph neighbours of `z` are `p` and `z'`, then an ant that
enters `z` from `p` must leave for `z'`. -/
theorem forced_exit_of_two_neighbours (s : State) {p z z' : Point} {σ : Nat}
    (hprev : (run s σ).pos = p) (hz : (run s (σ + 1)).pos = z)
    (hneigh : ∀ q, usedEdge s z q → q = p ∨ q = z') :
    (run s (σ + 2)).pos = z' := by
  have hedge : usedEdge s z ((run s (σ + 2)).pos) := by
    have h := trajectory_usedEdge s (σ + 1)
    rw [hz] at h
    exact h
  rcases hneigh _ hedge with h | h
  · exact absurd h (forced_exit_ne_entry_source s hprev hz)
  · exact h

/-- **A degree-two cell cannot be entered twice from the same neighbour**: if
it is entered from `p` at times `a` and `b`, then it must be revisited strictly
between those two entries. -/
theorem no_reenter_deg2_cell (s : State) {p z z' : Point} {a b : Nat}
    (hab : a < b)
    (ha0 : (run s a).pos = p) (ha1 : (run s (a + 1)).pos = z)
    (hb0 : (run s b).pos = p) (hb1 : (run s (b + 1)).pos = z)
    (hneigh : ∀ q, usedEdge s z q → q = p ∨ q = z')
    (hno : ∀ j, a + 1 < j → j < b + 1 → (run s j).pos ≠ z) : False := by
  have ha2 : (run s (a + 2)).pos = z' := forced_exit_of_two_neighbours s ha0 ha1 hneigh
  have hb2 : (run s (b + 2)).pos = z' := forced_exit_of_two_neighbours s hb0 hb1 hneigh
  exact no_same_corridor_transit_of_no_revisit s hab ha0 ha1 ha2 hb0 hb1 hb2 hno

/-- Contrapositive reading of `no_reenter_deg2_cell`: a degree-two cell entered
from a fixed neighbour a second time forces an intermediate revisit. -/
theorem deg2_entry_forces_revisit (s : State) {p z z' : Point} {a b : Nat}
    (hab : a < b)
    (ha0 : (run s a).pos = p) (ha1 : (run s (a + 1)).pos = z)
    (hb0 : (run s b).pos = p) (hb1 : (run s (b + 1)).pos = z)
    (hneigh : ∀ q, usedEdge s z q → q = p ∨ q = z') :
    ∃ j, a + 1 < j ∧ j < b + 1 ∧ (run s j).pos = z := by
  by_cases h : ∃ j, a + 1 < j ∧ j < b + 1 ∧ (run s j).pos = z
  · exact h
  · exact False.elim (no_reenter_deg2_cell s hab ha0 ha1 hb0 hb1 hneigh
      (fun j hj1 hj2 hzj => h ⟨j, hj1, hj2, hzj⟩))

/-! ## 5. Independent re-derivation of the `r = 1` bound -/

/-- **Round 64 revisited through corridor rigidity.**  If the used graph has a
unique simple cycle and that cycle uses `alpha`, then `alpha` is traversed at
most twice.  Same statement as `Round64.mult_le_two_of_cycle_through_alpha`,
proved through `no_same_corridor_transit` instead of
`Round62.dir_ne_of_no_revisit`; kept as an internal check that the new
corridor machinery is at least as strong as the Round-62 route. -/
theorem mult_le_two_via_corridor_rigidity (s : State) (N : Nat)
    (α : Point × Point) (hUnique : CycleThroughAlpha s α) :
    mult s N α ≤ 2 := by
  by_cases hle : mult s N α ≤ 2
  · exact hle
  · have h3 : 3 ≤ mult s N α := by omega
    obtain ⟨n, m, k, hnm, hmk, hkN, hnα, hmα, hkα, hno1, hno2⟩ :=
      exists_consecutive_triple_of_count_ge_three s N α h3
    have hpred := pred_eq_of_consecutive_alpha s α hUnique hnm hmk
      hnα hmα hkα hno1 hno2
    have hrev := no_revisit_between_consecutive_alpha s α hUnique hmk hmα hkα hno2
    have hu : (run s m).pos = α.1 := congrArg Prod.fst hmα
    have hno : ∀ j, m < j → j < k → (run s j).pos ≠ α.1 := by
      intro j hj1 hj2
      have hne := hrev j hj1 hj2
      rw [hu] at hne
      exact hne
    have hbne := board_ne_of_no_revisit s (n := m) (m := k) (q := α.1) hmk hu hno
    have hcolor : (run s (m - 1 + 1)).board α.1 ≠ (run s (k - 1 + 1)).board α.1 := by
      rw [show m - 1 + 1 = m by omega, show k - 1 + 1 = k by omega]
      exact hbne.symm
    have ha1 : (run s (m - 1 + 1)).pos = α.1 := by
      rw [show m - 1 + 1 = m by omega]
      exact hu
    have ha2 : (run s (m - 1 + 2)).pos = α.2 := by
      rw [show m - 1 + 2 = m + 1 by omega]
      exact congrArg Prod.snd hmα
    have hb0 : (run s (k - 1)).pos = (run s (m - 1)).pos := hpred.symm
    have hb1 : (run s (k - 1 + 1)).pos = α.1 := by
      rw [show k - 1 + 1 = k by omega]
      exact congrArg Prod.fst hkα
    have hb2 : (run s (k - 1 + 2)).pos = α.2 := by
      rw [show k - 1 + 2 = k + 1 by omega]
      exact congrArg Prod.snd hkα
    exact False.elim
      (no_same_corridor_transit s (a := m - 1) (b := k - 1) rfl ha1 ha2 hb0 hb1 hb2 hcolor)

/-! ## 6. Forced branch prefix of a return segment -/

/-- **The first two steps of a return segment are forced.**  If the first cell
`z` of the return segment has only the two used-graph neighbours `v` and `z'`,
then the ant must continue to `z'`.  This is the kernel form of "a theta
branch is followed deterministically once entered from `v`", i.e. the first
half of branch purity. -/
theorem return_prefix_forced (s : State) {u v z z' : Point} {n : Nat}
    (hαn : arcAt s n = (u, v))
    (h1 : (run s (n + 2)).pos = z)
    (hneigh : ∀ q, usedEdge s z q → q = v ∨ q = z') :
    (run s (n + 3)).pos = z' := by
  have hprev : (run s (n + 1)).pos = v := congrArg Prod.snd hαn
  have hz : (run s (n + 1 + 1)).pos = z := h1
  have h := forced_exit_of_two_neighbours s (σ := n + 1) hprev hz hneigh
  exact h

end LangtonsAnt.Round65
