import S46Struct

/-!
# S47Sum — Round 131 (track B): layer-table summation closure `P = 2 * Σ u_ℓ`

Round 130 (`S46Struct`, §129.6.1 of `research/persist-B-diagonal-m3-2026-11-22.md`)
kernelized the layer-table normal form `n_ℓ = u_{ℓ-1} + u_ℓ`, the crossing balance
`u_ℓ = d_{ℓ+1}`, and the support bounds `u_{B-1} = 0`, `u_T = 0`.

This file proves the summation closure over the full layer interval `[botLayer, topLayer]`:

* `sum_layerCount_eq_P` — the layer counts sum to the period `P` (a double-counting /
  partition-of-unity fact: every phase has exactly one layer, and that layer lies in
  `[botLayer, topLayer]`);
* `sum_layerCount_eq_twice_up` — telescoping `n_ℓ = u_{ℓ-1} + u_ℓ` plus the two support
  bounds collapses the sum to `P = 2 * Σ_{ℓ ∈ [B, T-1]} u_ℓ`;
* `two_dvd_P` — hence `2 ∣ P`;
* `two_mul_b_add_c_le_P` — and, when `botLayer < topLayer - 1` (so `b = u_B` and
  `c = u_{T-1}` are two distinct interior summands), `2 * (b + c) ≤ P`.

Everything is pure kernel (no `sorry`, no `axiom`, no `native_decide`); the only
arithmetic is `Int`/`Nat` linear arithmetic via `omega`.  Axiom audits are at the end.
-/

namespace LangtonsAnt
namespace S47Sum

open DiagonalMultipleLanes
open S46Struct

/-! ## 1. Layer-interval lists and sums -/

/-- The list of layers `bot, bot+1, …, top` (inclusive); empty when `top < bot`. -/
def layersIncl (bot top : Int) : List Int :=
  (List.range (Int.toNat (top - bot + 1))).map (fun k : Nat => bot + (k : Int))

/-- `Σ_{k < n} f (bot + k)`, i.e. the sum of `f` over `n` consecutive layers from `bot`. -/
def layerSumFrom (n : Nat) (bot : Int) (f : Int → Nat) : Nat :=
  ((List.range n).map (fun k : Nat => f (bot + (k : Int)))).sum

/-- Sum of a `Nat`-valued layer function over `[bot, top]` (inclusive). -/
def sumLayers (bot top : Int) (f : Int → Nat) : Nat :=
  layerSumFrom (Int.toNat (top - bot + 1)) bot f

/-- `sumLayers` is the sum of `f` over the explicit layer list `layersIncl`. -/
theorem sumLayers_eq_map_layersIncl (bot top : Int) (f : Int → Nat) :
    sumLayers bot top f = ((layersIncl bot top).map f).sum := by
  unfold sumLayers layerSumFrom layersIncl
  rw [List.map_map]
  rfl

/-! ## 2. Generic list-counting helpers (no Mathlib) -/

/-- Pointwise sum of two `Nat` maps distributes over `List.sum`. -/
theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    ((l.map (fun a => f a + g a)).sum) = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    omega

/-- A sum of terms that are all `0` is `0`. -/
theorem sum_eq_zero_of_all_zero {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    have hxs : ∀ b ∈ xs, f b = 0 := fun b hb => h b (by simp [hb])
    rw [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih hxs]

/-- `if decide p then a else b` is `if p then a else b` (Nat version). -/
theorem ite_decide_eq_ite_nat {p : Prop} [Decidable p] {a b : Nat} :
    (if decide p then a else b) = (if p then a else b) := by
  by_cases hp : p
  · have hd : decide p = true := decide_eq_true hp
    rw [hd]
    simp [hp]
  · have hd : decide p = false := decide_eq_false hp
    rw [hd]
    simp [hp]

/-- Sum of the indicator `[x = k]` over a `Nodup` list containing `x` is `1`. -/
theorem sum_indicator_eq_one (keys : List Int) {x : Int} (hmem : x ∈ keys) (hnd : keys.Nodup) :
    ((keys.map (fun k => if x = k then (1 : Nat) else 0)).sum) = 1 := by
  induction keys with
  | nil => simp at hmem
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hnd
    by_cases hxy : x = y
    · rw [ite_eq_left hxy]
      have hxny : x ∉ ys := by rw [hxy]; exact hnd.1
      have hall : ∀ k ∈ ys, (if x = k then (1 : Nat) else 0) = 0 := by
        intro k hk
        exact ite_eq_right (fun hxk => hxny (by rw [hxk]; exact hk))
      rw [sum_eq_zero_of_all_zero ys (fun k => if x = k then (1 : Nat) else 0) hall]
    · rw [ite_eq_right hxy]
      have hmemy : x ∈ ys := by
        rw [List.mem_cons] at hmem
        rcases hmem with h | h
        · exfalso; exact hxy h
        · exact h
      rw [ih hmemy hnd.2]

/-- Length of a `filter`-cons, expressed via the `if b then 1 else 0` indicator. -/
theorem length_filter_cons {α : Type} (a : α) (xs : List α) (p : α → Bool) :
    ((a :: xs).filter p).length = (if p a then (1 : Nat) else 0) + (xs.filter p).length := by
  by_cases hp : p a = true
  · rw [List.filter_cons_of_pos hp, List.length_cons]
    rw [ite_eq_left hp]
    omega
  · rw [List.filter_cons_of_neg hp, ite_eq_right hp]
    omega

/-- Sum of bucket counts over a `Nodup` set of keys equals the list length, when every
element's key lies in the set.  (Double counting.) -/
theorem sum_count_eq_length {α : Type} (l : List α) (keys : List Int) (f : α → Int)
    (hcover : ∀ a ∈ l, f a ∈ keys) (hnd : keys.Nodup) :
    ((keys.map (fun k => (l.filter (fun a => decide (f a = k))).length)).sum) = l.length := by
  induction l with
  | nil =>
    rw [List.length_nil]
    apply sum_eq_zero_of_all_zero
    intro k hk
    rfl
  | cons a xs ih =>
    have hcover_xs : ∀ b ∈ xs, f b ∈ keys := fun b hb => hcover b (by simp [hb])
    have ih' := ih hcover_xs
    rw [List.length_cons]
    have h1 : ((keys.map (fun k => ((a :: xs).filter (fun b => decide (f b = k))).length)).sum)
        = ((keys.map (fun k => (if decide (f a = k) then (1 : Nat) else 0) + (xs.filter (fun b => decide (f b = k))).length)).sum) := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro k hk
      exact length_filter_cons a xs (fun b => decide (f b = k))
    rw [h1]
    rw [sum_map_add keys (fun k => if decide (f a = k) then (1 : Nat) else 0) (fun k => (xs.filter (fun b => decide (f b = k))).length)]
    rw [ih']
    have hdec : ((keys.map (fun k => if decide (f a = k) then (1 : Nat) else 0)).sum)
        = ((keys.map (fun k => if f a = k then (1 : Nat) else 0)).sum) := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro k hk
      exact ite_decide_eq_ite_nat (p := f a = k)
    rw [hdec]
    have hfa : f a ∈ keys := hcover a (by simp)
    rw [sum_indicator_eq_one keys hfa hnd]
    omega

/-- An element of a `Nat` list is `≤` the list sum (all summands are non-negative). -/
theorem le_sum_of_mem {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hxs
    · omega
    · have := ih hxs
      omega

/-! ## 3. Layer-interval list facts -/

/-- `Int.toNat (a + 1) = Int.toNat a + 1` when `0 ≤ a`. -/
theorem toNat_add_one_of_nonneg {a : Int} (h : 0 ≤ a) :
    Int.toNat (a + 1) = Int.toNat a + 1 := by
  have h1 : ((Int.toNat a : Nat) : Int) = a := Int.toNat_of_nonneg h
  have h2 : ((Int.toNat (a + 1) : Nat) : Int) = a + 1 := Int.toNat_of_nonneg (by omega)
  omega

/-- `layerSumFrom` head peel: `f bot` plus the shifted tail. -/
theorem layerSumFrom_succ (n : Nat) (bot : Int) (f : Int → Nat) :
    layerSumFrom (n + 1) bot f = f bot + layerSumFrom n (bot + 1) f := by
  unfold layerSumFrom
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.sum_cons, List.map_map]
  congr 1
  · simp
  · apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    change f (bot + (Nat.succ k : Int)) = f ((bot + 1) + (k : Int))
    congr 1
    omega

/-- `layerSumFrom` tail peel: `layerSumFrom n bot f` plus the final term `f (bot + n)`. -/
theorem layerSumFrom_succ_tail (n : Nat) (bot : Int) (f : Int → Nat) :
    layerSumFrom (n + 1) bot f = layerSumFrom n bot f + f (bot + (n : Int)) := by
  unfold layerSumFrom
  rw [List.range_succ]
  rw [List.map_append, List.sum_append]
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- `sumLayers` head peel: `f bot` plus the sum over `[bot+1, top]`. -/
theorem sumLayers_cons {bot top : Int} (h : bot ≤ top) (f : Int → Nat) :
    sumLayers bot top f = f bot + sumLayers (bot + 1) top f := by
  unfold sumLayers
  have hnat : Int.toNat (top - bot + 1) = Int.toNat (top - bot) + 1 :=
    toNat_add_one_of_nonneg (by omega)
  rw [hnat]
  rw [layerSumFrom_succ (Int.toNat (top - bot)) bot f]
  rw [show Int.toNat (top - (bot + 1) + 1) = Int.toNat (top - bot) by congr 1; omega]

/-- `sumLayers` tail peel: the sum over `[bot, top-1]` plus `f top`. -/
theorem sumLayers_snoc {bot top : Int} (h : bot ≤ top) (f : Int → Nat) :
    sumLayers bot top f = sumLayers bot (top - 1) f + f top := by
  unfold sumLayers
  have hnat : Int.toNat (top - bot + 1) = Int.toNat (top - bot) + 1 :=
    toNat_add_one_of_nonneg (by omega)
  rw [hnat]
  rw [layerSumFrom_succ_tail (Int.toNat (top - bot)) bot f]
  rw [show Int.toNat ((top - 1) - bot + 1) = Int.toNat (top - bot) by congr 1; omega]
  have hcast : ((Int.toNat (top - bot) : Nat) : Int) = top - bot := Int.toNat_of_nonneg (by omega)
  rw [show bot + (Int.toNat (top - bot) : Int) = top by rw [hcast]; omega]

/-- Shifting the layer function `f (ℓ - 1)` down by one shifts the interval by one. -/
theorem sumLayers_shift (bot top : Int) (f : Int → Nat) :
    sumLayers bot top (fun ℓ => f (ℓ - 1)) = sumLayers (bot - 1) (top - 1) f := by
  unfold sumLayers layerSumFrom
  rw [show Int.toNat ((top - 1) - (bot - 1) + 1) = Int.toNat (top - bot + 1) by congr 1; omega]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  change f ((bot + (k : Int)) - 1) = f ((bot - 1) + (k : Int))
  congr 1
  omega

/-- Dropping a zero term at the bottom end of the interval. -/
theorem sumLayers_drop_head {bot top : Int} (h : bot ≤ top) {f : Int → Nat}
    (h0 : f (bot - 1) = 0) :
    sumLayers (bot - 1) (top - 1) f = sumLayers bot (top - 1) f := by
  have hcons := sumLayers_cons (bot := bot - 1) (top := top - 1) (by omega) f
  rw [hcons, h0]
  rw [show (bot - 1) + 1 = bot by omega]
  omega

/-- Dropping a zero term at the top end of the interval. -/
theorem sumLayers_drop_tail {bot top : Int} (h : bot ≤ top) {f : Int → Nat}
    (h0 : f top = 0) :
    sumLayers bot top f = sumLayers bot (top - 1) f := by
  have hsnoc := sumLayers_snoc (bot := bot) (top := top) h f
  rw [hsnoc, h0]
  omega

/-- Pointwise addition splits a layer sum. -/
theorem sumLayers_add (bot top : Int) (f g : Int → Nat) :
    sumLayers bot top (fun ℓ => f ℓ + g ℓ) = sumLayers bot top f + sumLayers bot top g := by
  unfold sumLayers layerSumFrom
  exact sum_map_add (List.range (Int.toNat (top - bot + 1))) (fun k => f (bot + (k : Int))) (fun k => g (bot + (k : Int)))

/-- `layersIncl` is `Nodup` (consecutive distinct integers, injectively mapped). -/
theorem layersIncl_nodup (bot top : Int) : (layersIncl bot top).Nodup := by
  unfold layersIncl
  apply S42.nodup_map_of_inj
  · intro a ha b hb hab
    omega
  · exact List.nodup_range

/-- A layer between `bot` and `top` lies in `layersIncl bot top`. -/
theorem mem_layersIncl_of_between {bot top x : Int} (h : bot ≤ top)
    (hlo : bot ≤ x) (hhi : x ≤ top) : x ∈ layersIncl bot top := by
  unfold layersIncl
  apply List.mem_map.mpr
  refine ⟨Int.toNat (x - bot), ?_, ?_⟩
  · apply List.mem_range.mpr
    have hxb : 0 ≤ x - bot := by omega
    have htb : 0 ≤ top - bot + 1 := by omega
    have hcx : ((Int.toNat (x - bot) : Nat) : Int) = x - bot := Int.toNat_of_nonneg hxb
    have hct : ((Int.toNat (top - bot + 1) : Nat) : Int) = top - bot + 1 := Int.toNat_of_nonneg htb
    have hlt : x - bot < top - bot + 1 := by omega
    omega
  · have hxb : 0 ≤ x - bot := by omega
    have hcx : ((Int.toNat (x - bot) : Nat) : Int) = x - bot := Int.toNat_of_nonneg hxb
    omega

/-! ## 4. The summation closure -/

/-- **Layer counts sum to the period.**  Every phase has exactly one layer, and that
layer lies in `[botLayer, topLayer]`, so summing `layerCount` over the full interval
reproduces `P`. -/
theorem sum_layerCount_eq_P {P : Nat} {w : Nat → Bool} (h : ConsistentWord P w) :
    sumLayers (botLayer P w) (topLayer P w) (layerCount P w) = P := by
  have hbt : botLayer P w ≤ topLayer P w := botLayer_le_topLayer (w := w) h.period_pos
  have hcover : ∀ i ∈ List.range P, layer (wordPos w i) ∈ layersIncl (botLayer P w) (topLayer P w) := by
    intro i hi
    have hiP : i < P := List.mem_range.mp hi
    exact mem_layersIncl_of_between hbt (botLayer_le_layer (w := w) hiP) (layer_le_topLayer (w := w) hiP)
  have hnd : (layersIncl (botLayer P w) (topLayer P w)).Nodup :=
    layersIncl_nodup (botLayer P w) (topLayer P w)
  have hbucket := sum_count_eq_length (List.range P) (layersIncl (botLayer P w) (topLayer P w)) (fun i => layer (wordPos w i)) hcover hnd
  rw [sumLayers_eq_map_layersIncl (botLayer P w) (topLayer P w) (layerCount P w)]
  unfold layerCount
  rw [hbucket]
  simp

/-- **Summation closure.**  Telescoping `n_ℓ = u_{ℓ-1} + u_ℓ` over `[B, T]` plus the support
bounds `u_{B-1} = 0` and `u_T = 0` gives `P = 2 * Σ_{ℓ ∈ [B, T-1]} u_ℓ`. -/
theorem sum_layerCount_eq_twice_up {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2)) :
    P = 2 * sumLayers (botLayer P w) (topLayer P w - 1) (upDepartures P w) := by
  have hlv : layer (wordDrift P w) = 0 := by rw [hd]; exact TwoCellDiagonal.layer_two_negTwo
  have hbt : botLayer P w ≤ topLayer P w := botLayer_le_topLayer (w := w) h.period_pos
  have hsumP := sum_layerCount_eq_P h
  calc
    P = sumLayers (botLayer P w) (topLayer P w) (layerCount P w) := hsumP.symm
    _ = sumLayers (botLayer P w) (topLayer P w) (fun ℓ => upDepartures P w (ℓ - 1) + upDepartures P w ℓ) := by
        apply congrArg (sumLayers (botLayer P w) (topLayer P w))
        funext ℓ
        exact layerCount_telescope hlv ℓ
    _ = sumLayers (botLayer P w) (topLayer P w) (fun ℓ => upDepartures P w (ℓ - 1))
          + sumLayers (botLayer P w) (topLayer P w) (upDepartures P w) := by
        exact sumLayers_add (botLayer P w) (topLayer P w) (fun ℓ => upDepartures P w (ℓ - 1)) (upDepartures P w)
    _ = sumLayers (botLayer P w - 1) (topLayer P w - 1) (upDepartures P w)
          + sumLayers (botLayer P w) (topLayer P w) (upDepartures P w) := by
        rw [sumLayers_shift (botLayer P w) (topLayer P w) (upDepartures P w)]
    _ = sumLayers (botLayer P w) (topLayer P w - 1) (upDepartures P w)
          + sumLayers (botLayer P w) (topLayer P w - 1) (upDepartures P w) := by
        have hdrop1 := sumLayers_drop_head (bot := botLayer P w) (top := topLayer P w) hbt (upDepartures_below_bot_eq_zero (P := P) (w := w))
        have hdrop2 := sumLayers_drop_tail (bot := botLayer P w) (top := topLayer P w) hbt (upDepartures_top_eq_zero h hd)
        rw [hdrop1, hdrop2]
    _ = 2 * sumLayers (botLayer P w) (topLayer P w - 1) (upDepartures P w) := by omega

/-- The period is even: `2 ∣ P`. -/
theorem two_dvd_P {P : Nat} {w : Nat → Bool} (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2)) :
    2 ∣ P := by
  rw [sum_layerCount_eq_twice_up h hd]
  exact ⟨sumLayers (botLayer P w) (topLayer P w - 1) (upDepartures P w), rfl⟩

/-- When `botLayer < topLayer - 1` (so `b = u_B` and `c = u_{T-1}` are two distinct interior
summands of `Σ u_ℓ`), `2 * (b + c) ≤ P`. -/
theorem two_mul_b_add_c_le_P {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2))
    (hsep : botLayer P w < topLayer P w - 1) :
    2 * (upDepartures P w (botLayer P w) + upDepartures P w (topLayer P w - 1)) ≤ P := by
  have hbot_le : botLayer P w ≤ topLayer P w - 1 := by omega
  have hcons := sumLayers_cons (bot := botLayer P w) (top := topLayer P w - 1) hbot_le (upDepartures P w)
  have hmem : upDepartures P w (topLayer P w - 1) ∈ (layersIncl (botLayer P w + 1) (topLayer P w - 1)).map (upDepartures P w) := by
    have hkey : topLayer P w - 1 ∈ layersIncl (botLayer P w + 1) (topLayer P w - 1) := by
      apply mem_layersIncl_of_between
      · omega
      · omega
      · omega
    exact List.mem_map.mpr ⟨topLayer P w - 1, hkey, rfl⟩
  have hle : upDepartures P w (topLayer P w - 1) ≤ sumLayers (botLayer P w + 1) (topLayer P w - 1) (upDepartures P w) := by
    rw [sumLayers_eq_map_layersIncl (botLayer P w + 1) (topLayer P w - 1) (upDepartures P w)]
    exact le_sum_of_mem hmem
  have hsum : upDepartures P w (botLayer P w) + upDepartures P w (topLayer P w - 1) ≤ sumLayers (botLayer P w) (topLayer P w - 1) (upDepartures P w) := by
    rw [hcons]
    omega
  have h2 : 2 * (upDepartures P w (botLayer P w) + upDepartures P w (topLayer P w - 1)) ≤ 2 * sumLayers (botLayer P w) (topLayer P w - 1) (upDepartures P w) := by omega
  exact Nat.le_trans h2 (Nat.le_of_eq (sum_layerCount_eq_twice_up h hd).symm)

end S47Sum
end LangtonsAnt

#print axioms LangtonsAnt.S47Sum.sum_map_add
#print axioms LangtonsAnt.S47Sum.sum_eq_zero_of_all_zero
#print axioms LangtonsAnt.S47Sum.sum_indicator_eq_one
#print axioms LangtonsAnt.S47Sum.sum_count_eq_length
#print axioms LangtonsAnt.S47Sum.sumLayers_cons
#print axioms LangtonsAnt.S47Sum.sumLayers_snoc
#print axioms LangtonsAnt.S47Sum.sumLayers_shift
#print axioms LangtonsAnt.S47Sum.sumLayers_drop_head
#print axioms LangtonsAnt.S47Sum.sumLayers_drop_tail
#print axioms LangtonsAnt.S47Sum.sumLayers_add
#print axioms LangtonsAnt.S47Sum.layersIncl_nodup
#print axioms LangtonsAnt.S47Sum.mem_layersIncl_of_between
#print axioms LangtonsAnt.S47Sum.sum_layerCount_eq_P
#print axioms LangtonsAnt.S47Sum.sum_layerCount_eq_twice_up
#print axioms LangtonsAnt.S47Sum.two_dvd_P
#print axioms LangtonsAnt.S47Sum.two_mul_b_add_c_le_P
