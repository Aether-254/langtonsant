import SlideSpace

/-!
# Sliding averages from separated exceptions

A low-support window is charged to its starting-time quotient by
the minimum separation. Distinct exceptions cannot share a quotient.
Each remaining window contributes at least one extra site.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Slide
open Mouth.Pocket.Ten (rangeSize)
noncomputable section

def lows (m : Nat) (s : State) (n : Nat) :=
  (List.range n).filter (fun i => decide (rangeSize (run s i) (cap (m+1))≤m+1))

def load (s : State) (L n : Nat) :=
  ((List.range n).map (fun i => rangeSize (run s i) L)).sum

variable {s : State} {m n i : Nat}

theorem low_mem : i∈lows m s n ↔ i<n ∧ Tight m s i := by
  simp only [lows,List.mem_filter,List.mem_range,decide_eq_true_eq,Tight]

theorem quotient_nodup (hc : Verified) (hm : m+1≤18) (s : State) (n : Nat) :
    ((lows m s n).map (fun i => i/gap m)).Nodup := by
  apply List.pairwise_map.mpr
  have hn : (lows m s n).Nodup := List.nodup_range.filter _
  exact List.Pairwise.imp_of_mem
    (fun hi hj he => different hc hm (low_mem.mp hi).2 (low_mem.mp hj).2 he) hn

theorem quota (hc : Verified) (hm : m+1≤18) (s : State) (n : Nat) :
    (lows m s n).length≤(n+gap m-1)/gap m := by
  have hg := positive hm
  have ht : (lows m s n).map (fun i => i/gap m) ⊆ List.range ((n+gap m-1)/gap m) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have he := (low_mem.mp hi).1
    have hx := Nat.div_mul_le_self i (gap m)
    apply List.mem_range.mpr
    apply (Nat.le_div_iff_mul_le hg).mpr
    rw [Nat.succ_mul]
    omega
  have := (quotient_nodup hc hm s n).length_le_of_subset ht
  rwa [List.length_map,List.length_range] at this

theorem payment (hc : Verified) (hm : m+1≤18) (s : State) (n : Nat) :
    (m+2)*n ≤ load s (cap (m+1)) n + (lows m s n).length := by
  induction n with
  | zero => simp [load,lows]
  | succ n ih =>
    have ht := cost hc (m:=m) (by omega) (strict (Nat.lt_succ_self m) hm 7) (run s n)
    change m+1≤rangeSize (run s n) (cap (m+1)) at ht
    rw [Nat.mul_succ]
    unfold load lows at ih ⊢
    rw [List.range_succ,List.map_append,List.filter_append,List.sum_append,List.length_append]
    simp only [List.map_singleton,List.sum_singleton]
    rw [List.filter_cons]
    split <;> simp only [List.filter_nil,List.length_cons,List.length_nil] <;>
      simp only [decide_eq_true_eq] at * <;> omega

theorem mean (hc : Verified) (hm : m+1≤18) (s : State) (n : Nat) :
    (m+2)*n ≤ load s (cap (m+1)) n + (n+gap m-1)/gap m :=
  Nat.le_trans (payment hc hm s n) (Nat.add_le_add_left (quota hc hm s n) _)

end
end LangtonsAnt.RangePower.Root.TraceBook.Slide
