import S47Sum

/-!
# S48Bridge — bridge `S47Sum` (`P = 2 * Σ u_ℓ`) to the layer-span and extremal-lane bounds

Round 131 (`S47Sum`) proved the summation closure `P = 2 * Σ_{ℓ ∈ [B, T-1]} u_ℓ`
and the two-distinct-interior-summand consequence `2 * (b + c) ≤ P`.  This file
finishes the pure-kernel layer-span bound and sharpens the lower bound on `P`:

* `layerCount_eq_layerPhases_length` — `S46Struct.layerCount` is *definitionally*
  `(layerPhases P w ℓ).length` (through `S42.layerPhases`, which is the
  repository's `layerPhases`);
* `exists_up_step` — the core discrete-IVT fact: a `±1`-stepping integer sequence
  starting at or below `L` and ending at or above `L + 1` crosses the cut
  `L ↦ L + 1` upward at some point;
* `upDepartures_pos_of_interior` — **connectivity**: every interior layer
  `botLayer ≤ ℓ < topLayer` has an upward departure (`u_ℓ ≥ 1`), proved by the
  discrete IVT along the cyclic trajectory (forward from a bottom phase to a top
  phase, or, on the wrap-around branch, a down-crossing converted to an
  up-crossing via `S46Struct.crossing_balance`);
* `two_mul_layerWidth_le_P` — hence `2 * (topLayer - botLayer) ≤ P` (pure-kernel
  layer-span bound);
* `two_mul_up_b_add_up_c_add_span_le_P` and `two_mul_b_add_c_add_span_le_P` —
  the sharpened lower bound: `2 * (b + c + (span - 2)) ≤ P`, combining the
  extremal-lane multiplicities `b = u_B`, `c = u_{T-1}` (`S46Struct`) with the
  per-interior-layer `u_ℓ ≥ 1` bound on the strict interior `[B+1, T-2]`.

Everything is pure kernel (no `sorry`, no `axiom`, no `native_decide`); the only
arithmetic is `Int`/`Nat` linear arithmetic via `omega`.  Axiom audits are at the
end of the file.
-/

namespace LangtonsAnt
namespace S48Bridge

open DiagonalMultipleLanes

/-! ## 1. The direct `layerCount ↔ layerPhases.length` bridge -/

/-- `S46Struct.layerCount P w ℓ` is exactly `(layerPhases P w ℓ).length` (the
repository's phase list for layer `ℓ`). -/
theorem layerCount_eq_layerPhases_length (P : Nat) (w : Nat → Bool) (ℓ : Int) :
    S46Struct.layerCount P w ℓ = (layerPhases P w ℓ).length := by
  rw [S46Struct.layerCount_eq_layerPhases_length, S43.layerPhases_eq_repo]

/-! ## 2. Discrete-IVT up-step lemma -/

/-- Core discrete IVT for a `±1`-stepping sequence `g` starting at index `0`:
if `g 0 ≤ L` and `L + 1 ≤ g d`, then some step `j < d` crosses `L ↦ L + 1` upward. -/
private theorem exists_up_step_core {g : Nat → Int}
    (hstep : ∀ n, g (n + 1) = g n + 1 ∨ g (n + 1) = g n - 1) :
    ∀ d : Nat, ∀ L : Int, g 0 ≤ L → L + 1 ≤ g d →
      ∃ j : Nat, j < d ∧ g j = L ∧ g (j + 1) = L + 1 := by
  intro d
  induction d with
  | zero =>
      intro L h0 hd
      omega
  | succ d ih =>
      intro L h0 hd
      rcases hstep d with h | h
      · -- g (d + 1) = g d + 1
        by_cases hL : g d = L
        · refine ⟨d, by omega, hL, ?_⟩
          rw [h, hL]
        · have hLp : L + 1 ≤ g d := by omega
          obtain ⟨j, hj, hjL, hjL1⟩ := ih L h0 hLp
          exact ⟨j, by omega, hjL, hjL1⟩
      · -- g (d + 1) = g d - 1
        have hLp : L + 1 ≤ g d := by omega
        obtain ⟨j, hj, hjL, hjL1⟩ := ih L h0 hLp
        exact ⟨j, by omega, hjL, hjL1⟩

/-- If `f` steps by `±1`, starts at or below `L` at index `a`, and reaches at or
above `L + 1` by index `a + d`, then some step `k ∈ [a, a+d)` crosses the cut
`L ↦ L + 1` upward. -/
theorem exists_up_step {f : Nat → Int}
    (hstep : ∀ k, f (k + 1) = f k + 1 ∨ f (k + 1) = f k - 1) :
    ∀ a d : Nat, ∀ L : Int, f a ≤ L → L + 1 ≤ f (a + d) →
      ∃ k : Nat, a ≤ k ∧ k < a + d ∧ f k = L ∧ f (k + 1) = L + 1 := by
  intro a d L hfa hfb
  let g : Nat → Int := fun n => f (a + n)
  have hstepg : ∀ n, g (n + 1) = g n + 1 ∨ g (n + 1) = g n - 1 := by
    intro n
    have hs := hstep (a + n)
    rcases hs with h | h
    · left
      change f (a + (n + 1)) = f (a + n) + 1
      exact h
    · right
      change f (a + (n + 1)) = f (a + n) - 1
      exact h
  have hg0 : g 0 ≤ L := by
    change f a ≤ L
    exact hfa
  have hgd : L + 1 ≤ g d := by
    change L + 1 ≤ f (a + d)
    exact hfb
  obtain ⟨j, hj, hjL, hjL1⟩ := exists_up_step_core hstepg d L hg0 hgd
  refine ⟨a + j, by omega, by omega, ?_, ?_⟩
  · exact hjL
  · exact hjL1

/-- Negating a `±1`-stepping sequence still steps by `±1` (with the two cases
exchanged). -/
theorem neg_step_of_step {f : Nat → Int}
    (hstep : ∀ k, f (k + 1) = f k + 1 ∨ f (k + 1) = f k - 1) :
    ∀ k, - f (k + 1) = - f k + 1 ∨ - f (k + 1) = - f k - 1 := by
  intro k
  rcases hstep k with h | h
  · right; omega
  · left; omega

/-- Layer steps along the plain (non-cyclic) phase sequence are `±1`. -/
theorem layer_step_pm (w : Nat → Bool) (k : Nat) :
    layer (wordPos w (k + 1)) = layer (wordPos w k) + 1 ∨
    layer (wordPos w (k + 1)) = layer (wordPos w k) - 1 := by
  rw [layer_wordPos_succ]
  rcases layerDelta_unit (outDir w k) with hδ | hδ <;> rw [hδ]
  · exact Or.inl rfl
  · exact Or.inr (by omega)

/-! ## 3. Positivity of the up-departure count on interior layers -/

/-- A list of positive naturals has length at most its sum. -/
theorem length_le_sum_of_pos {l : List Nat} (h : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have ha : 0 < a := h a (by simp)
    have hxs : ∀ x ∈ xs, 0 < x := fun x hx => h x (by simp [hx])
    rw [List.length_cons, List.sum_cons]
    have := ih hxs
    omega

/-- `(List.range n).length ≤ ((List.range n).map g).sum` whenever every `g k` is positive. -/
theorem length_le_sum_of_pos_map (n : Nat) (g : Nat → Nat)
    (h : ∀ k ∈ List.range n, 0 < g k) :
    (List.range n).length ≤ ((List.range n).map g).sum := by
  have h' : ∀ x ∈ (List.range n).map g, 0 < x := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact h k hk
  have hlen := length_le_sum_of_pos h'
  rw [List.length_map] at hlen
  exact hlen

/-- **Connectivity.**  For every interior layer `botLayer ≤ ℓ < topLayer` the
trajectory leaves layer `ℓ` upward at least once, so `0 < upDepartures P w ℓ`. -/
theorem upDepartures_pos_of_interior {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2))
    {ℓ : Int} (hlo : botLayer P w ≤ ℓ) (hhi : ℓ < topLayer P w) :
    0 < S46Struct.upDepartures P w ℓ := by
  have hlv : layer (wordDrift P w) = 0 := by rw [hd]; exact TwoCellDiagonal.layer_two_negTwo
  obtain ⟨iBot, hiBot, hbot⟩ := exists_botLayer_phase (w := w) h.period_pos
  obtain ⟨iTop, hiTop, htop⟩ := exists_topLayer_phase (w := w) h.period_pos
  by_cases hord : iBot ≤ iTop
  · -- forward from the bottom phase to the top phase: an up-crossing of `ℓ ↦ ℓ+1`
    have hup := exists_up_step (f := fun i => layer (wordPos w i)) (layer_step_pm w)
      iBot (iTop - iBot) ℓ
      (by rw [hbot]; exact hlo)
      (by rw [show iBot + (iTop - iBot) = iTop by omega, htop]; omega)
    obtain ⟨k, hka, hkb, hfk, hfk1⟩ := hup
    have hkP : k < P := by
      have hk_lt : k < iTop := by omega
      omega
    have hdlt : layerDelta (outDir w k) = 1 := by
      have hsucc := layer_wordPos_succ w k
      rw [hfk, hfk1] at hsucc
      omega
    unfold S46Struct.upDepartures
    have hm : k ∈ (List.range P).filter
        (fun j => decide (layer (wordPos w j) = ℓ ∧ layerDelta (outDir w j) = 1)) := by
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr hkP, by simp [hfk, hdlt]⟩
    exact List.length_pos_of_mem hm
  · -- wrap-around: forward from the top phase down to the bottom phase gives a
    -- down-crossing of `ℓ+1 ↦ ℓ`; `crossing_balance` converts it to `u_ℓ ≥ 1`.
    have hdown := exists_up_step (f := fun i => - layer (wordPos w i))
      (neg_step_of_step (f := fun i => layer (wordPos w i)) (layer_step_pm w)) iTop (iBot - iTop) (-(ℓ + 1))
      (by rw [htop]; omega)
      (by rw [show iTop + (iBot - iTop) = iBot by omega, hbot]; omega)
    obtain ⟨k, _hka, hkb, hfk, hfk1⟩ := hdown
    have hkP : k < P := by
      have hk_lt : k < iBot := by omega
      omega
    have hlk : layer (wordPos w k) = ℓ + 1 := by omega
    have hlk1 : layer (wordPos w (k + 1)) = ℓ := by omega
    have hdlt : layerDelta (outDir w k) = -1 := by
      have hsucc := layer_wordPos_succ w k
      rw [hlk, hlk1] at hsucc
      omega
    have hd_down : 0 < S46Struct.downDepartures P w (ℓ + 1) := by
      unfold S46Struct.downDepartures
      have hm : k ∈ (List.range P).filter
          (fun j => decide (layer (wordPos w j) = ℓ + 1 ∧ layerDelta (outDir w j) = -1)) := by
        rw [List.mem_filter]
        exact ⟨List.mem_range.mpr hkP, by simp [hlk, hdlt]⟩
      exact List.length_pos_of_mem hm
    rw [S46Struct.crossing_balance hlv ℓ]
    exact hd_down

/-! ## 4. The layer-span bound `2 * (topLayer - botLayer) ≤ P` -/

/-- Sum of interior up-departures is at least the number of interior layers. -/
theorem interior_upDepartures_sum_ge_width {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2)) :
    (Int.toNat (topLayer P w - botLayer P w) : Nat) ≤
      S47Sum.sumLayers (botLayer P w) (topLayer P w - 1) (S46Struct.upDepartures P w) := by
  have hbt : botLayer P w ≤ topLayer P w := botLayer_le_topLayer (w := w) h.period_pos
  have hpos_each : ∀ k ∈ List.range (Int.toNat (topLayer P w - botLayer P w)),
      0 < S46Struct.upDepartures P w (botLayer P w + (k : Int)) := by
    intro k hk
    have hk_n : k < Int.toNat (topLayer P w - botLayer P w) := List.mem_range.mp hk
    have hcast : ((Int.toNat (topLayer P w - botLayer P w) : Nat) : Int) =
        topLayer P w - botLayer P w := Int.toNat_of_nonneg (by omega)
    have hk_lt : (k : Int) < topLayer P w - botLayer P w := by omega
    apply upDepartures_pos_of_interior h hd
    · omega
    · omega
  have hlen_le := length_le_sum_of_pos_map (Int.toNat (topLayer P w - botLayer P w))
    (fun k => S46Struct.upDepartures P w (botLayer P w + (k : Int))) hpos_each
  rw [List.length_range] at hlen_le
  unfold S47Sum.sumLayers S47Sum.layerSumFrom
  rw [show Int.toNat (topLayer P w - 1 - botLayer P w + 1) =
      Int.toNat (topLayer P w - botLayer P w) by congr 1; omega]
  exact hlen_le

/-- **The pure-kernel layer-span bound.**  `2 * (topLayer - botLayer) ≤ P`. -/
theorem two_mul_layerWidth_le_P {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2)) :
    (2 : Int) * (topLayer P w - botLayer P w) ≤ (P : Int) := by
  have hbt : botLayer P w ≤ topLayer P w := botLayer_le_topLayer (w := w) h.period_pos
  have hsum := S47Sum.sum_layerCount_eq_twice_up h hd
  have hwidth := interior_upDepartures_sum_ge_width h hd
  have hcast : ((Int.toNat (topLayer P w - botLayer P w) : Nat) : Int) =
      topLayer P w - botLayer P w := Int.toNat_of_nonneg (by omega)
  have hwidthI : ((Int.toNat (topLayer P w - botLayer P w) : Nat) : Int) ≤
      (S47Sum.sumLayers (botLayer P w) (topLayer P w - 1) (S46Struct.upDepartures P w) : Int) := by
    exact_mod_cast hwidth
  have h2le : (2 : Int) * (topLayer P w - botLayer P w) ≤
      (2 : Int) * (S47Sum.sumLayers (botLayer P w) (topLayer P w - 1) (S46Struct.upDepartures P w) : Int) := by
    rw [← hcast]
    exact Int.mul_le_mul_of_nonneg_left hwidthI (by omega)
  have hsumI : (P : Int) = (2 : Int) *
      (S47Sum.sumLayers (botLayer P w) (topLayer P w - 1) (S46Struct.upDepartures P w) : Int) := by
    exact_mod_cast hsum
  calc
    (2 : Int) * (topLayer P w - botLayer P w)
        ≤ (2 : Int) * (S47Sum.sumLayers (botLayer P w) (topLayer P w - 1) (S46Struct.upDepartures P w) : Int) := h2le
    _ = (P : Int) := hsumI.symm

/-! ## 5. Sharpened lower bound: extremal lanes `b = u_B`, `c = u_{T-1}` -/

/-- Sum of the *strict* interior up-departures `[B+1, T-2]` is at least the number
of strict-interior layers `T - B - 2`. -/
theorem middle_upDepartures_sum_ge_width_sub_two {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2)) :
    (Int.toNat (topLayer P w - botLayer P w - 2) : Nat) ≤
      S47Sum.sumLayers (botLayer P w + 1) (topLayer P w - 2) (S46Struct.upDepartures P w) := by
  have hw : 2 ≤ layerWidth P w :=
    TwoCellDiagonal.layerWidth_ge_two_of_layer_zero h (by rw [hd]; exact TwoCellDiagonal.layer_two_negTwo)
  have hpos_each : ∀ k ∈ List.range (Int.toNat (topLayer P w - botLayer P w - 2)),
      0 < S46Struct.upDepartures P w ((botLayer P w + 1) + (k : Int)) := by
    intro k hk
    have hk_n : k < Int.toNat (topLayer P w - botLayer P w - 2) := List.mem_range.mp hk
    have hw' : 0 ≤ topLayer P w - botLayer P w - 2 := by
      unfold layerWidth at hw
      omega
    have hcast : ((Int.toNat (topLayer P w - botLayer P w - 2) : Nat) : Int) =
        topLayer P w - botLayer P w - 2 := Int.toNat_of_nonneg hw'
    have hk_lt : (k : Int) < topLayer P w - botLayer P w - 2 := by omega
    apply upDepartures_pos_of_interior h hd
    · omega
    · omega
  have hlen_le := length_le_sum_of_pos_map (Int.toNat (topLayer P w - botLayer P w - 2))
    (fun k => S46Struct.upDepartures P w ((botLayer P w + 1) + (k : Int))) hpos_each
  rw [List.length_range] at hlen_le
  unfold S47Sum.sumLayers S47Sum.layerSumFrom
  rw [show Int.toNat (topLayer P w - 2 - (botLayer P w + 1) + 1) =
      Int.toNat (topLayer P w - botLayer P w - 2) by congr 1; omega]
  exact hlen_le

/-- **Sharpened lower bound (up-departure form).**
`2 * (u_B + u_{T-1} + (span - 2)) ≤ P`. -/
theorem two_mul_up_b_add_up_c_add_span_le_P {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2)) :
    (2 : Int) * ((S46Struct.upDepartures P w (botLayer P w) : Int)
        + (S46Struct.upDepartures P w (topLayer P w - 1) : Int)
        + (topLayer P w - botLayer P w - 2)) ≤ (P : Int) := by
  have hw : 2 ≤ layerWidth P w :=
    TwoCellDiagonal.layerWidth_ge_two_of_layer_zero h (by rw [hd]; exact TwoCellDiagonal.layer_two_negTwo)
  have hsum := S47Sum.sum_layerCount_eq_twice_up h hd
  have hmid := middle_upDepartures_sum_ge_width_sub_two h hd
  have hdecomp : S47Sum.sumLayers (botLayer P w) (topLayer P w - 1) (S46Struct.upDepartures P w)
      = S46Struct.upDepartures P w (botLayer P w)
        + S46Struct.upDepartures P w (topLayer P w - 1)
        + S47Sum.sumLayers (botLayer P w + 1) (topLayer P w - 2) (S46Struct.upDepartures P w) := by
    have hb_le : botLayer P w ≤ topLayer P w - 1 := by
      unfold layerWidth at hw; omega
    have hb1_le : botLayer P w + 1 ≤ topLayer P w - 1 := by
      unfold layerWidth at hw; omega
    rw [S47Sum.sumLayers_cons (bot := botLayer P w) (top := topLayer P w - 1) hb_le (S46Struct.upDepartures P w)]
    rw [S47Sum.sumLayers_snoc (bot := botLayer P w + 1) (top := topLayer P w - 1) hb1_le (S46Struct.upDepartures P w)]
    rw [show (topLayer P w - 1) - 1 = topLayer P w - 2 by omega]
    omega
  have hnat : (S46Struct.upDepartures P w (botLayer P w))
        + (S46Struct.upDepartures P w (topLayer P w - 1))
        + (Int.toNat (topLayer P w - botLayer P w - 2))
      ≤ S47Sum.sumLayers (botLayer P w) (topLayer P w - 1) (S46Struct.upDepartures P w) := by
    rw [hdecomp]
    omega
  have hnat2 : 2 * (S46Struct.upDepartures P w (botLayer P w)
        + S46Struct.upDepartures P w (topLayer P w - 1)
        + Int.toNat (topLayer P w - botLayer P w - 2)) ≤ P := by
    have hle := Nat.mul_le_mul_left 2 hnat
    exact Nat.le_trans hle (Nat.le_of_eq hsum.symm)
  have hcast : ((Int.toNat (topLayer P w - botLayer P w - 2) : Nat) : Int) =
      topLayer P w - botLayer P w - 2 := by
    apply Int.toNat_of_nonneg
    unfold layerWidth at hw
    omega
  have heq : ((2 * (S46Struct.upDepartures P w (botLayer P w)
        + S46Struct.upDepartures P w (topLayer P w - 1)
        + Int.toNat (topLayer P w - botLayer P w - 2))) : Int)
      = (2 : Int) * ((S46Struct.upDepartures P w (botLayer P w) : Int)
        + (S46Struct.upDepartures P w (topLayer P w - 1) : Int)
        + (topLayer P w - botLayer P w - 2)) := by
    simp [hcast]
  have hnat2I : ((2 * (S46Struct.upDepartures P w (botLayer P w)
        + S46Struct.upDepartures P w (topLayer P w - 1)
        + Int.toNat (topLayer P w - botLayer P w - 2))) : Int) ≤ (P : Int) := by
    exact_mod_cast hnat2
  calc
    (2 : Int) * ((S46Struct.upDepartures P w (botLayer P w) : Int)
        + (S46Struct.upDepartures P w (topLayer P w - 1) : Int)
        + (topLayer P w - botLayer P w - 2))
        = ((2 * (S46Struct.upDepartures P w (botLayer P w)
            + S46Struct.upDepartures P w (topLayer P w - 1)
            + Int.toNat (topLayer P w - botLayer P w - 2))) : Int) := heq.symm
    _ ≤ (P : Int) := hnat2I

/-- **Sharpened lower bound (campaign form).**  With `b = (layerPhases … botLayer).length`
and `c = (layerPhases … topLayer).length` (`S46Struct`), `2 * (b + c + (span - 2)) ≤ P`. -/
theorem two_mul_b_add_c_add_span_le_P {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2)) :
    (2 : Int) * (((S42.layerPhases P w (botLayer P w)).length : Int)
        + (S42.layerPhases P w (topLayer P w)).length
        + (topLayer P w - botLayer P w - 2)) ≤ (P : Int) := by
  have h1 := two_mul_up_b_add_up_c_add_span_le_P h hd
  have hb := S46Struct.botPhases_length_eq_up_bot h hd
  have ht := S46Struct.topPhases_length_eq_up_below_top h hd
  rw [hb, ht]
  exact h1

end S48Bridge
end LangtonsAnt

#print axioms LangtonsAnt.S48Bridge.layerCount_eq_layerPhases_length
#print axioms LangtonsAnt.S48Bridge.exists_up_step
#print axioms LangtonsAnt.S48Bridge.upDepartures_pos_of_interior
#print axioms LangtonsAnt.S48Bridge.two_mul_layerWidth_le_P
#print axioms LangtonsAnt.S48Bridge.two_mul_up_b_add_up_c_add_span_le_P
#print axioms LangtonsAnt.S48Bridge.two_mul_b_add_c_add_span_le_P
