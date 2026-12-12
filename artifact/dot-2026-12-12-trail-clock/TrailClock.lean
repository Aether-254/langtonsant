import PeriodicGrowthResidue

/-!
# An eight-step congruence for the signed trail

A heading potential telescopes the checkerboard-weighted turn sum
without pairing steps. Stable-rank cancellation then replaces the turn
sum by a sum over odd orbit classes.
-/

namespace LangtonsAnt

def trailCharge (P : Nat) (w : Nat → Bool) : Int :=
  ((oddClassReps P w).map (fun i => checkerSign (wordPos w i))).sum

namespace TrailClock

def bias : Direction → Int
  | .north => 0
  | .south => 4
  | _ => 3

theorem one_step (p : Point) (d : Direction) (b : Bool)
    (h : checkerSign p = if d.horizontal then -1 else 1) :
    (1 + turnSign b + checkerSign p * turnSign b +
      2*(weight (move p (turn b d)) - weight p) + bias (turn b d) - bias d) % 8 = 0 := by
  rw [h]
  cases d <;> cases b <;>
    simp [turnSign, Direction.horizontal, turn, Direction.left, Direction.right, bias, move, weight] <;>
    omega

theorem telescope (w : Nat → Bool) (n : Nat) :
    ((n:Int) + ((List.range n).map (fun i => turnSign (w i))).sum +
      ((List.range n).map (fun i => checkerSign (wordPos w i) * turnSign (w i))).sum +
      2*weight (wordPos w n) + bias (wordTrace w n).2) % 8 = 0 := by
  induction n with
  | zero => simp [wordPos, wordTrace, weight, bias]
  | succ n ih =>
    have hp : checkerSign (wordPos w n) =
        if (wordTrace w n).2.horizontal then -1 else 1 := by
      rw [wordTrace_axis]
      have := wordPos_sum_parity w n
      unfold checkerSign
      simp only [decide_eq_true_eq]
      split <;> split <;> omega
    have ht := one_step (wordPos w n) (wordTrace w n).2 (w n) hp
    have hx : wordPos w (n+1) = move (wordPos w n) (turn (w n) (wordTrace w n).2) := rfl
    have hd : (wordTrace w (n+1)).2 = turn (w n) (wordTrace w n).2 := rfl
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, hx, hd]
    omega

end TrailClock

theorem ConsistentWord.trail_clock_mod_eight {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) :
    ((P:Int) + wordGrowth P w + trailCharge P w + 2*weight (wordDrift P w)) % 8 = 0 := by
  have ht := TrailClock.telescope w P
  have hc := h.sum_weighted_turnSign (fun i => checkerSign (wordPos w i))
    (fun _ _ _ _ hs => h.checkerSign_sameClass hs)
  rw [← wordGrowthInt_eq_sum_turnSign, h.growth_eq_turn_balance, hc, h.1] at ht
  simpa only [TrailClock.bias, Int.add_zero, trailCharge, wordDrift] using ht

namespace TrailClock

/-- Signed counts in each fiber determine the global signed count. -/
theorem sum_zero_of_fibers {f key : Nat → Int} {xs : List Nat}
    (hf : ∀ y : Int,
      ((xs.filter (fun i => decide (key i = y))).map f).sum = 0) :
    (xs.map f).sum = 0 := by
  suffices ∀ keys : List Int, (∀ i ∈ xs, key i ∈ keys) → (xs.map f).sum = 0 from
    this (xs.map key) (fun i hi => List.mem_map.mpr ⟨i, hi, rfl⟩)
  intro keys
  induction keys generalizing xs with
  | nil =>
    intro h
    cases xs with
    | nil => simp
    | cons x xs => exact False.elim (List.not_mem_nil (h x (by simp)))
  | cons y ys ih =>
    intro h
    let rest := xs.filter (fun i => decide (key i ≠ y))
    have hr : ∀ i ∈ rest, key i ∈ ys := by
      intro i hi
      obtain ⟨hi', hn⟩ := List.mem_filter.mp hi
      exact (List.mem_cons.mp (h i hi')).resolve_left (of_decide_eq_true hn)
    have ht : ∀ z : Int,
        ((rest.filter (fun i => decide (key i = z))).map f).sum = 0 := by
      intro z
      unfold rest
      rw [List.filter_filter]
      by_cases he : z = y
      · subst z
        have hnone : xs.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
        simp [hnone]
      · have hs : (fun i => decide (key i = z) && decide (key i ≠ y)) =
            (fun i => decide (key i = z)) := by
          funext i
          by_cases hi : key i = z <;> simp [hi, he]
        rw [hs]
        exact hf z
    have hsum : ∀ l : List Nat, (l.map f).sum =
        ((l.filter (fun i => decide (key i = y))).map f).sum +
        ((l.filter (fun i => decide (key i ≠ y))).map f).sum := by
      intro l
      induction l with
      | nil => simp
      | cons i l hl =>
        by_cases he : key i = y <;> simp [he] at hl ⊢ <;> omega
    rw [hsum xs, hf, ih ht hr, Int.add_zero]

theorem length_le_of_injection {xs : List Nat} (hxs : xs.Nodup) (f : Nat → Nat)
    (hr : ∀ i ∈ xs, f i < 3)
    (hi : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) :
    xs.length ≤ 3 := by
  have hn : (xs.map f).Nodup := by
    clear hr
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hn, hl⟩ := List.nodup_cons.mp hxs
      refine List.nodup_cons.mpr ⟨?_, ih hl (fun i h j k => hi i (by simp [h]) j (by simp [k]))⟩
      intro hx
      obtain ⟨j, hj, he⟩ := List.mem_map.mp hx
      exact hn ((hi j (by simp [hj]) x (by simp) he) ▸ hj)
  have hsub : xs.map f ⊆ List.range 3 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (hr i hi)
  simpa only [List.length_map, List.length_range] using hn.length_le_of_subset hsub

def along (vert : Bool) (p : Point) : Int := if vert then p.2 else p.1

def cross (vert : Bool) (p : Point) : Int := if vert then p.1 else p.2

def index (vert : Bool) (k : Int) (p : Point) : Nat :=
  ((along vert p / 2) % k).toNat

theorem equal_index_same_class {vert : Bool} {v p q : Point} {k : Int}
    (hk : k = 1 ∨ k = 2 ∨ k = 3)
    (hv : along vert v = 2*k ∨ along vert v = -(2*k)) (hz : cross vert v = 0)
    (hc : cross vert p = cross vert q)
    (hs : checkerSign p = checkerSign q) (hi : index vert k p = index vert k q) :
    Drift.SameClass v p q := by
  have hpar : along vert p % 2 = along vert q % 2 := by
    unfold checkerSign at hs
    cases vert <;> simp only [along, cross, Bool.false_eq_true, ↓reduceIte] at hc ⊢ <;>
      split at hs <;> split at hs <;> omega
  have hmod : along vert p % (2*k) = along vert q % (2*k) := by
    unfold index at hi
    rcases hk with rfl | rfl | rfl <;> omega
  rcases hv with hv | hv
  · refine ⟨(along vert q - along vert p) / (2*k), ?_⟩
    apply Prod.ext <;> cases vert <;>
      simp only [along, cross, addPoint, scalePoint, Bool.false_eq_true, ↓reduceIte] at hz hv hc hmod ⊢ <;>
      simp only [hz, hv] <;> rcases hk with rfl | rfl | rfl <;> omega
  · refine ⟨-((along vert q - along vert p) / (2*k)), ?_⟩
    apply Prod.ext <;> cases vert <;>
      simp only [along, cross, addPoint, scalePoint, Bool.false_eq_true, ↓reduceIte] at hz hv hc hmod ⊢ <;>
      simp only [hz, hv] <;> rcases hk with rfl | rfl | rfl <;> omega

end TrailClock

namespace TrailClock

theorem signed_card (xs : List Nat) (p : Nat → Point) :
    (xs.map (fun i => checkerSign (p i))).sum =
      ((xs.filter (fun i => decide (checkerSign (p i) = 1))).length : Int) -
      ((xs.filter (fun i => decide (checkerSign (p i) = -1))).length : Int) := by
  induction xs with
  | nil => simp
  | cons i l ih =>
    rcases checkerSign_eq_one_or_neg_one (p i) with h | h <;> simp [h, ih] <;> omega

/-- For a 2k-cell axis, k ≤ 3, each transverse fiber contains at most
three odd classes of either parity. Thus its signed count, known to be
0 modulo four, vanishes over the integers. -/
theorem axial_zero {P : Nat} {w : Nat → Bool} (h : ConsistentWord P w)
    (vert : Bool) (k : Int) (hk : k = 1 ∨ k = 2 ∨ k = 3)
    (hv : along vert (wordDrift P w) = 2*k ∨ along vert (wordDrift P w) = -(2*k))
    (hz : cross vert (wordDrift P w) = 0) : trailCharge P w = 0 := by
  let key := fun i => cross vert (wordPos w i)
  apply sum_zero_of_fibers (key := key)
  intro y
  let row := (oddClassReps P w).filter (fun i => decide (key i = y))
  have hmod : (row.map (fun i => checkerSign (wordPos w i))).sum % 4 = 0 := by
    cases vert
    · exact h.exact_row_sum_mod_four hz y
    · exact h.exact_col_sum_mod_four hz y
  have hcard (sign : Int) :
      (row.filter (fun i => decide (checkerSign (wordPos w i) = sign))).length ≤ 3 := by
    apply length_le_of_injection (((oddClassReps_nodup P w).filter _).filter _)
      (fun i => index vert k (wordPos w i))
    · intro i _
      unfold index
      rcases hk with rfl | rfl | rfl <;> omega
    · intro i hi j hj he
      obtain ⟨hiR, hiS⟩ := List.mem_filter.mp hi
      obtain ⟨hjR, hjS⟩ := List.mem_filter.mp hj
      obtain ⟨hiO, hiY⟩ := List.mem_filter.mp hiR
      obtain ⟨hjO, hjY⟩ := List.mem_filter.mp hjR
      have hs := equal_index_same_class hk hv hz
        ((of_decide_eq_true hiY).trans (of_decide_eq_true hjY).symm)
        ((of_decide_eq_true hiS).trans (of_decide_eq_true hjS).symm) he
      by_cases hn : i = j
      · exact hn
      · exact False.elim (rankZeroReps_not_sameClass h.2.1
          (mem_rankZeroReps.mpr ⟨(mem_oddClassReps.mp hiO).1, (mem_oddClassReps.mp hiO).2.1⟩)
          (mem_rankZeroReps.mpr ⟨(mem_oddClassReps.mp hjO).1, (mem_oddClassReps.mp hjO).2.1⟩)
          hn hs)
  change (row.map (fun i => checkerSign (wordPos w i))).sum = 0
  rw [signed_card] at hmod ⊢
  have hp := hcard 1
  have hn := hcard (-1)
  omega

end TrailClock

/-- Signed trail cancellation extends the two-cell row balance to
four- and six-cell axial translations, without a period restriction. -/
theorem ConsistentWord.short_axial_charge {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w)
    (ha : (wordDrift P w).1 = 0 ∨ (wordDrift P w).2 = 0)
    (hl : driftL1 (wordDrift P w) ≤ 6) : trailCharge P w = 0 := by
  have ne := h.2.1
  have he := h.drift_sum_even
  unfold driftL1 at hl
  have hs : ∃ vert : Bool, TrailClock.cross vert (wordDrift P w) = 0 := by
    rcases ha with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨vert, hz⟩ := hs
  have hv : (wordDrift P w).1 ≠ 0 ∨ (wordDrift P w).2 ≠ 0 := by
    by_cases hx : (wordDrift P w).1 = 0
    · exact .inr (fun hy => ne (Prod.ext hx hy))
    · exact .inl hx
  let k := ((TrailClock.along vert (wordDrift P w)).natAbs : Int) / 2
  apply TrailClock.axial_zero h vert k _ _ hz <;>
    cases vert <;> simp only [k, TrailClock.cross, TrailClock.along, Bool.false_eq_true, ↓reduceIte] at hz ⊢ <;>
    omega

theorem ConsistentWord.short_axial_clock {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w)
    (ha : (wordDrift P w).1 = 0 ∨ (wordDrift P w).2 = 0)
    (hl : driftL1 (wordDrift P w) ≤ 6) :
    ((P:Int) + wordGrowth P w + 2*weight (wordDrift P w)) % 8 = 0 := by
  have hc := h.trail_clock_mod_eight
  rw [h.short_axial_charge ha hl, Int.add_zero] at hc
  exact hc

/-- Number of odd translation classes on a specified checkerboard color. -/
def trailCount (P : Nat) (w : Nat → Bool) (sign : Int) : Nat :=
  ((oddClassReps P w).filter (fun i => decide (checkerSign (wordPos w i) = sign))).length

theorem trailCount_sum (P : Nat) (w : Nat → Bool) :
    trailCount P w 1 + trailCount P w (-1) = wordGrowth P w := by
  unfold trailCount wordGrowth
  generalize oddClassReps P w = xs
  induction xs with
  | nil => rfl
  | cons i l ih =>
    rcases checkerSign_eq_one_or_neg_one (wordPos w i) with h | h <;> simp [h] <;> omega

theorem trailCount_diff (P : Nat) (w : Nat → Bool) :
    (trailCount P w 1 : Int) - trailCount P w (-1) = trailCharge P w :=
  (TrailClock.signed_card (oddClassReps P w) (wordPos w)).symm

/-- Each checkerboard count is determined modulo four by the period
and drift alone. No restriction on the drift direction is needed. -/
theorem ConsistentWord.trail_count_mod_four {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) :
    ((trailCount P w 1 : Int) + (P:Int)/2 + weight (wordDrift P w)) % 4 = 0 ∧
    ((trailCount P w (-1) : Int) - (P:Int)/2 - weight (wordDrift P w)) % 4 = 0 := by
  have h8 := h.trail_clock_mod_eight
  have h4 := h.growth_mod_four
  have hs := trailCount_sum P w
  have hd := trailCount_diff P w
  constructor <;> omega

end LangtonsAnt

