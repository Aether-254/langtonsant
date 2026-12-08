import S45

/-!
# S46Struct — Round 130 (track B): the layer-table normal form `n_ℓ = u_{ℓ-1} + u_ℓ`

Round 125 (`S45`, §129 of `research/persist-B-diagonal-m3-2026-11-22.md`) proved the
turn/rank law and refuted the `TwoGate` route to `c = 2`.  Round 126's priority
(§129.6.1) is to kernelize the *layer-table* identities that the independent anatomy
script `s125_anatomy.py` observed on the kernel-certified standard 104-step highway:

    n_ℓ = u_{ℓ-1} + u_ℓ,     c = u_{T-1},     b = u_B,

where `n_ℓ` is the number of phases on layer `ℓ` (`S42.layerPhases` length), and `u_ℓ`
is the number of phases on layer `ℓ` that leave *upward* (`layerDelta = 1`, i.e. `N`/`E`).

The file proves, unconditionally in the `layer (wordDrift) = 0` anti-diagonal setting:

* `layerCount_eq_up_add_down` — every phase leaves up or down, so `n_ℓ = u_ℓ + d_ℓ`;
* `crossing_balance` — `u_ℓ = d_{ℓ+1}` (the number of up-steps across the cut
  `ℓ ↔ ℓ+1` equals the number of down-steps; a cyclic telescoping fact);
* `layerCount_telescope` — hence `n_ℓ = u_{ℓ-1} + u_ℓ`;
* `upDepartures_top_eq_zero` / `upDepartures_below_bot_eq_zero` — support bounds;
* `botPhases_length_eq_up_bot` — `b = u_B`;
* `topPhases_length_eq_up_below_top` — `c = u_{T-1}`.

Everything is pure kernel (no `sorry`, no `axiom`, no `native_decide`).  The only
numeric bookkeeping is `Int`/`Nat` linear arithmetic (`omega`), and all list sums are
`List.sum` over `List.range P`.  Axiom audits are at the end of the file.
-/

namespace LangtonsAnt
namespace S46Struct

open DiagonalMultipleLanes

/-! ## 1. Layer / up / down vocabulary -/

/-- Number of phases whose cell lies on layer `t`.  Definitionally the length of the
campaign's `S42.layerPhases`. -/
def layerCount (P : Nat) (w : Nat → Bool) (t : Int) : Nat :=
  ((List.range P).filter (fun i => decide (layer (wordPos w i) = t))).length

/-- `layerCount` is exactly `(S42.layerPhases P w t).length` (the campaign's `n_ℓ`). -/
theorem layerCount_eq_layerPhases_length (P : Nat) (w : Nat → Bool) (t : Int) :
    layerCount P w t = (S42.layerPhases P w t).length := rfl

/-- Number of phases on layer `t` leaving upward (`layerDelta = 1`, i.e. `N`/`E`). -/
def upDepartures (P : Nat) (w : Nat → Bool) (t : Int) : Nat :=
  ((List.range P).filter (fun i => decide (layer (wordPos w i) = t ∧ layerDelta (outDir w i) = 1))).length

/-- Number of phases on layer `t` leaving downward (`layerDelta = -1`, i.e. `S`/`W`). -/
def downDepartures (P : Nat) (w : Nat → Bool) (t : Int) : Nat :=
  ((List.range P).filter (fun i => decide (layer (wordPos w i) = t ∧ layerDelta (outDir w i) = -1))).length

/-! ## 2. Core-only list counting helpers -/

/-- `Bool.and` commutes, with implicit arguments (rw-friendly). -/
theorem bool_and_comm {x y : Bool} : (x && y) = (y && x) := Bool.and_comm x y

/-- If `p` and `q` are complementary (`p` never coexists with `q`, and every member
satisfies one of them), then the filter lengths sum to the list length. -/
theorem filter_length_add_two {α : Type} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x, p x = true → q x = false)
    (hcov : ∀ x ∈ l, p x = true ∨ q x = true) :
    (l.filter p).length + (l.filter q).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hcov x (by simp)
    have hxs : ∀ y ∈ xs, p y = true ∨ q y = true := fun y hy => hcov y (by simp [hy])
    have ih' := ih hxs
    by_cases hp : p x = true
    · have hqx : q x = false := hdisj x hp
      have hq : ¬ q x = true := Bool.ne_true_of_eq_false hqx
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg hq]
      simp only [List.length_cons]
      omega
    · have hqx : q x = true := by
        rcases hx with hx | hx
        · exfalso; exact hp hx
        · exact hx
      rw [List.filter_cons_of_neg hp, List.filter_cons_of_pos hqx]
      simp only [List.length_cons]
      omega

/-! ## 3. The local decomposition `n_ℓ = u_ℓ + d_ℓ` -/

/-- Every phase leaves up or down (`layerDelta` is `±1`), so the layer count is the
sum of up- and down-departure counts. -/
theorem layerCount_eq_up_add_down {P : Nat} {w : Nat → Bool} (t : Int) :
    layerCount P w t = upDepartures P w t + downDepartures P w t := by
  unfold layerCount upDepartures downDepartures
  have hcov : ∀ i ∈ ((List.range P).filter (fun j => decide (layer (wordPos w j) = t))),
      decide (layerDelta (outDir w i) = 1) = true ∨
      decide (layerDelta (outDir w i) = -1) = true := by
    intro i hi
    rcases layerDelta_unit (outDir w i) with hδ | hδ
    · left; simp [hδ]
    · right; simp [hδ]
  have hdisj : ∀ i, decide (layerDelta (outDir w i) = 1) = true →
      decide (layerDelta (outDir w i) = -1) = false := by
    intro i h1
    have hδ : layerDelta (outDir w i) = 1 := of_decide_eq_true h1
    rw [decide_eq_false_iff_not]
    intro hneg
    omega
  have hsplit := filter_length_add_two
    ((List.range P).filter (fun i => decide (layer (wordPos w i) = t)))
    (fun i => decide (layerDelta (outDir w i) = 1))
    (fun i => decide (layerDelta (outDir w i) = -1))
    hdisj hcov
  rw [← hsplit]
  rw [List.filter_filter, List.filter_filter]
  simp only [bool_and_comm]
  simp

/-! ## 4. Cyclic telescoping and the crossing balance `u_ℓ = d_{ℓ+1}` -/

/-- The plain telescope over `List.range n`. -/
theorem range_telescope_sum (n : Nat) (f : Nat → Int) :
    ((List.range n).map (fun i => f (i + 1) - f i)).sum = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [ih]
    omega

/-- The cyclic telescope: summing `f (nextPhase i) - f i` over one full period gives `0`. -/
theorem cyclic_edge_sum_zero (P : Nat) (f : Nat → Int) :
    ((List.range P).map (fun i => f (nextPhase P i) - f i)).sum = 0 := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have hmain : ((List.range P).map (fun i => f (nextPhase (P + 1) i) - f i)).sum =
        ((List.range P).map (fun i => f (i + 1) - f i)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      have hiP : i < P := List.mem_range.mp hi
      unfold nextPhase
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hmain, range_telescope_sum]
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    unfold nextPhase
    rw [Nat.mod_self]
    omega

/-- Indicator step for an upward step: `ind (L+1) - ind L` is `1` exactly at `L = t`. -/
theorem ind_step_up (t L : Int) :
    ((if t < L + 1 then (1 : Int) else 0) - (if t < L then (1 : Int) else 0))
    = (if L = t then (1 : Int) else 0) := by
  by_cases h : L = t
  · rw [h]
    have h1 : t < t + 1 := by omega
    have h2 : ¬ t < t := by omega
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left rfl]
    omega
  · by_cases h2 : t < L
    · have h3 : t < L + 1 := by omega
      rw [ite_eq_left h3, ite_eq_left h2, ite_eq_right h]
      omega
    · have h3 : ¬ t < L + 1 := by omega
      rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h]
      omega

/-- Indicator step for a downward step: `ind (L-1) - ind L` is `-1` exactly at `L = t + 1`. -/
theorem ind_step_down (t L : Int) :
    ((if t < L + -1 then (1 : Int) else 0) - (if t < L then (1 : Int) else 0))
    = - (if L = t + 1 then (1 : Int) else 0) := by
  by_cases h : L = t + 1
  · rw [h]
    have h1 : ¬ t < (t + 1) + -1 := by omega
    have h2 : t < t + 1 := by omega
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left rfl]
    omega
  · by_cases h2 : t < L
    · by_cases h3 : t < L + -1
      · rw [ite_eq_left h3, ite_eq_left h2, ite_eq_right h]
        omega
      · rw [ite_eq_right h3, ite_eq_left h2, ite_eq_right h]
        omega
    · have h3 : ¬ t < L + -1 := by omega
      rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h]
      omega

/-- `if decide p then a else b` is `if p then a else b`. -/
theorem ite_decide_eq_ite {a b : Int} {p : Prop} [Decidable p] :
    (if decide p then a else b) = (if p then a else b) := by
  by_cases hp : p
  · have hd : decide p = true := decide_eq_true hp
    rw [hd]
    simp [hp]
  · have hd : decide p = false := decide_eq_false hp
    rw [hd]
    simp [hp]

/-- Up-departure indicator with the `∧ (1 = 1)` / `∧ (1 = -1)` literals already resolved. -/
theorem up_indicator_simp (L t : Int) :
    ((if L = t ∧ (1 : Int) = 1 then (1 : Int) else 0)
      - (if L = t + 1 ∧ (1 : Int) = -1 then (1 : Int) else 0))
    = (if L = t then (1 : Int) else 0) := by
  have h11 : (1 : Int) = 1 := rfl
  have hn : ¬ (1 : Int) = -1 := by omega
  by_cases h : L = t
  · rw [ite_eq_left ⟨h, h11⟩, ite_eq_right (fun hc => hn hc.2), ite_eq_left h]
    omega
  · rw [ite_eq_right (fun hc => h hc.1), ite_eq_right (fun hc => hn hc.2), ite_eq_right h]
    omega

/-- Down-departure indicator with the `∧ (-1 = 1)` / `∧ (-1 = -1)` literals resolved. -/
theorem down_indicator_simp (L t : Int) :
    ((if L = t ∧ (-1 : Int) = 1 then (1 : Int) else 0)
      - (if L = t + 1 ∧ (-1 : Int) = -1 then (1 : Int) else 0))
    = - (if L = t + 1 then (1 : Int) else 0) := by
  have hnn : (-1 : Int) = -1 := rfl
  have hn : ¬ (-1 : Int) = 1 := by omega
  by_cases h : L = t + 1
  · rw [ite_eq_right (fun hc => hn hc.2), ite_eq_left ⟨h, hnn⟩, ite_eq_left h]
    omega
  · rw [ite_eq_right (fun hc => hn hc.2), ite_eq_right (fun hc => h hc.1), ite_eq_right h]
    omega

/-- A single phase contributes `+1` to the cut-crossing sum exactly when it leaves
layer `t` upward, and `-1` exactly when it leaves layer `t + 1` downward; otherwise `0`. -/
theorem ind_edge_eq {P : Nat} {w : Nat → Bool} {t : Int} {i : Nat}
    (hlv : layer (wordDrift P w) = 0) (hi : i < P) :
    ((if t < layer (wordPos w (nextPhase P i)) then (1 : Int) else 0)
      - (if t < layer (wordPos w i) then (1 : Int) else 0))
    = ((if decide (layer (wordPos w i) = t ∧ layerDelta (outDir w i) = 1) then (1 : Int) else 0)
      - (if decide (layer (wordPos w i) = t + 1 ∧ layerDelta (outDir w i) = -1) then (1 : Int) else 0)) := by
  rw [ite_decide_eq_ite, ite_decide_eq_ite]
  rcases layerDelta_unit (outDir w i) with hδ | hδ
  · rw [hδ]
    have hstep := TwoCellDiagonal.layer_wordPos_nextPhase_of_layer_zero hlv hi
    rw [hδ] at hstep
    rw [hstep]
    rw [ind_step_up t (layer (wordPos w i))]
    exact (up_indicator_simp (layer (wordPos w i)) t).symm
  · rw [hδ]
    have hstep := TwoCellDiagonal.layer_wordPos_nextPhase_of_layer_zero hlv hi
    rw [hδ] at hstep
    rw [hstep]
    rw [ind_step_down t (layer (wordPos w i))]
    exact (down_indicator_simp (layer (wordPos w i)) t).symm

/-- Length of a `filter`-cons in `Int`, expressed via the `if b then 1 else 0` indicator. -/
theorem cons_filter_length_eq {α : Type} (l : List α) (b : Bool) (a : α) :
    ((if b = true then a :: l else l).length : Int) = l.length + (if b then (1 : Int) else 0) := by
  cases b <;> simp

/-- The cut-crossing sum over a list of phases is the difference of the up-count at
layer `t` and the down-count at layer `t + 1` restricted to that list. -/
theorem edge_sum_eq_count_sub {P : Nat} {w : Nat → Bool} {t : Int}
    (hlv : layer (wordDrift P w) = 0) (l : List Nat) (hlt : ∀ i ∈ l, i < P) :
    (l.map (fun i =>
        (if t < layer (wordPos w (nextPhase P i)) then (1 : Int) else 0)
        - (if t < layer (wordPos w i) then (1 : Int) else 0))).sum
      = ((l.filter (fun i => decide (layer (wordPos w i) = t ∧ layerDelta (outDir w i) = 1))).length : Int)
        - ((l.filter (fun i => decide (layer (wordPos w i) = t + 1 ∧ layerDelta (outDir w i) = -1))).length : Int) := by
  induction l with
  | nil => simp
  | cons i xs ih =>
    have hiP : i < P := hlt i (by simp)
    have hxs : ∀ j ∈ xs, j < P := fun j hj => hlt j (by simp [hj])
    have hedge := ind_edge_eq (t := t) hlv hiP
    have ih' := ih hxs
    rw [List.map_cons, List.sum_cons]
    rw [List.filter_cons, List.filter_cons]
    rw [hedge, ih']
    rw [cons_filter_length_eq (xs.filter (fun i => decide (layer (wordPos w i) = t ∧ layerDelta (outDir w i) = 1)))
          (decide (layer (wordPos w i) = t ∧ layerDelta (outDir w i) = 1)) i]
    rw [cons_filter_length_eq (xs.filter (fun i => decide (layer (wordPos w i) = t + 1 ∧ layerDelta (outDir w i) = -1)))
          (decide (layer (wordPos w i) = t + 1 ∧ layerDelta (outDir w i) = -1)) i]
    omega

/-- **Crossing balance.**  Across the cut between layers `t` and `t + 1`, the number of
upward departures from `t` equals the number of downward departures from `t + 1`. -/
theorem crossing_balance {P : Nat} {w : Nat → Bool}
    (hlv : layer (wordDrift P w) = 0) (t : Int) :
    upDepartures P w t = downDepartures P w (t + 1) := by
  have hsum := cyclic_edge_sum_zero P (fun i => if t < layer (wordPos w i) then (1 : Int) else 0)
  have hedge := edge_sum_eq_count_sub (t := t) hlv (List.range P) (fun i hi => List.mem_range.mp hi)
  rw [hedge] at hsum
  unfold upDepartures downDepartures
  omega

/-! ## 5. The layer-table normal form `n_ℓ = u_{ℓ-1} + u_ℓ` -/

/-- **The layer-table law.**  `n_ℓ = u_{ℓ-1} + u_ℓ`: a layer's phase count is the number
of upward departures from the layer below plus the number from the layer itself. -/
theorem layerCount_telescope {P : Nat} {w : Nat → Bool}
    (hlv : layer (wordDrift P w) = 0) (t : Int) :
    layerCount P w t = upDepartures P w (t - 1) + upDepartures P w t := by
  have hcb := crossing_balance hlv (t - 1)
  rw [show t - 1 + 1 = t by omega] at hcb
  rw [layerCount_eq_up_add_down t]
  rw [← hcb]
  omega

/-! ## 6. Support bounds at the extreme layers -/

/-- No phase on the top layer leaves upward. -/
theorem upDepartures_top_eq_zero {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2)) :
    upDepartures P w (topLayer P w) = 0 := by
  unfold upDepartures
  rw [List.length_eq_zero_iff]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  have hmem := List.mem_filter.mp hi
  have hiP : i < P := List.mem_range.mp hmem.1
  have hcond : layer (wordPos w i) = topLayer P w ∧ layerDelta (outDir w i) = 1 :=
    of_decide_eq_true hmem.2
  have hout : outDir w i = .south :=
    (TwoCellDiagonal.topLayer_phase_rigid h hd hiP hcond.1).2.2.2.1
  have hδ : layerDelta (outDir w i) = -1 := by rw [hout]; rfl
  omega

/-- No phase lies below the bottom layer, so `u_{B-1} = 0`. -/
theorem upDepartures_below_bot_eq_zero {P : Nat} {w : Nat → Bool} :
    upDepartures P w (botLayer P w - 1) = 0 := by
  unfold upDepartures
  rw [List.length_eq_zero_iff]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  have hmem := List.mem_filter.mp hi
  have hiP : i < P := List.mem_range.mp hmem.1
  have hcond : layer (wordPos w i) = botLayer P w - 1 ∧ layerDelta (outDir w i) = 1 :=
    of_decide_eq_true hmem.2
  have hle := botLayer_le_layer (w := w) hiP
  omega

/-! ## 7. The campaign's `b = u_B` and `c = u_{T-1}` -/

/-- **`b = u_B`**: the bottom-layer phase count equals the number of upward departures
from the bottom layer. -/
theorem botPhases_length_eq_up_bot {P : Nat} {w : Nat → Bool}
    (_h : ConsistentWord P w) (hd : wordDrift P w = (2, -2)) :
    (S42.layerPhases P w (botLayer P w)).length = upDepartures P w (botLayer P w) := by
  have hlv : layer (wordDrift P w) = 0 := by rw [hd]; exact TwoCellDiagonal.layer_two_negTwo
  calc (S42.layerPhases P w (botLayer P w)).length
      = layerCount P w (botLayer P w) := (layerCount_eq_layerPhases_length P w (botLayer P w)).symm
    _ = upDepartures P w (botLayer P w - 1) + upDepartures P w (botLayer P w) :=
        layerCount_telescope hlv (botLayer P w)
    _ = upDepartures P w (botLayer P w) := by rw [upDepartures_below_bot_eq_zero]; omega

/-- **`c = u_{T-1}`**: the top-layer phase count equals the number of upward departures
from the layer just below the top. -/
theorem topPhases_length_eq_up_below_top {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2)) :
    (S42.layerPhases P w (topLayer P w)).length = upDepartures P w (topLayer P w - 1) := by
  have hlv : layer (wordDrift P w) = 0 := by rw [hd]; exact TwoCellDiagonal.layer_two_negTwo
  calc (S42.layerPhases P w (topLayer P w)).length
      = layerCount P w (topLayer P w) := (layerCount_eq_layerPhases_length P w (topLayer P w)).symm
    _ = upDepartures P w (topLayer P w - 1) + upDepartures P w (topLayer P w) :=
        layerCount_telescope hlv (topLayer P w)
    _ = upDepartures P w (topLayer P w - 1) := by rw [upDepartures_top_eq_zero h hd]; omega

end S46Struct
end LangtonsAnt

#print axioms LangtonsAnt.S46Struct.filter_length_add_two
#print axioms LangtonsAnt.S46Struct.layerCount_eq_up_add_down
#print axioms LangtonsAnt.S46Struct.range_telescope_sum
#print axioms LangtonsAnt.S46Struct.cyclic_edge_sum_zero
#print axioms LangtonsAnt.S46Struct.ind_step_up
#print axioms LangtonsAnt.S46Struct.ind_step_down
#print axioms LangtonsAnt.S46Struct.ite_decide_eq_ite
#print axioms LangtonsAnt.S46Struct.up_indicator_simp
#print axioms LangtonsAnt.S46Struct.down_indicator_simp
#print axioms LangtonsAnt.S46Struct.ind_edge_eq
#print axioms LangtonsAnt.S46Struct.cons_filter_length_eq
#print axioms LangtonsAnt.S46Struct.edge_sum_eq_count_sub
#print axioms LangtonsAnt.S46Struct.crossing_balance
#print axioms LangtonsAnt.S46Struct.layerCount_telescope
#print axioms LangtonsAnt.S46Struct.upDepartures_top_eq_zero
#print axioms LangtonsAnt.S46Struct.upDepartures_below_bot_eq_zero
#print axioms LangtonsAnt.S46Struct.botPhases_length_eq_up_bot
#print axioms LangtonsAnt.S46Struct.topPhases_length_eq_up_below_top
