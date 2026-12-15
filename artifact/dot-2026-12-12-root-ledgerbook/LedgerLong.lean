import LedgerInk
import BandEscape

/-!
# Arbitrary list capacities

This part only requires the previously proved support-duration
estimate. A block that must expose m+g different positions costs
at least g even on a moving list of capacity m. In particular
there is a positive uniform lower frequency at every fixed
capacity, with no assumption on the starting board.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Ledger
open Mouth.Pocket.Ten (rangeSize)
open Cone.Bands (horizon)
open Picket.Time (Covers seen_cover)
noncomputable section

variable {s : State} {A : Plan} {m n g L : Nat}

theorem packs (h : ∀ t B, Fits B m L → g≤charge t B L)
    (s : State) (ha : Fits A m n) {k : Nat} (hk : k*L≤n) :
    k*g≤charge s A n := by
  induction k generalizing s A n with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    have he : Fits A m (L+(n-L)) := by rwa [Nat.add_sub_of_le (by omega : L≤n)]
    have ht := ih (run s L) (fits_right he) (by omega)
    have hu := h s A (fits_left he)
    have hv := split_cost s A L (n-L)
    rw [Nat.add_sub_of_le (by omega : L≤n)] at hv
    rw [Nat.succ_mul]
    omega

theorem transfer (h : ∀ t, m+g≤rangeSize t L) (s : State) (ha : Fits A m n) :
    n/L*g≤charge s A n := by
  apply packs _ s ha (Nat.div_mul_le_self _ _)
  intro t B hb
  have hh := h t
  by_cases hp : 0<L
  · have ht := span t B L
    have hu := hb 0 hp
    omega
  · rw [show L=0 by omega] at hh
    change m+g≤0 at hh
    omega

theorem band (u : Nat) (s : State) :
    u+1≤rangeSize s (horizon u+1) := by
  apply Nat.lt_of_not_ge
  intro he
  let B := sites s (horizon u+1) ++ List.replicate (u-rangeSize s (horizon u+1)) (0,0)
  have hl : B.length=u := by
    unfold B
    rw [List.length_append,List.length_replicate]
    change rangeSize s (horizon u+1)+(u-rangeSize s (horizon u+1))=u
    omega
  have hc : Covers s (horizon u+1) B :=
    fun i hi => List.mem_append.mpr (.inl (seen_cover _ _ i hi))
  have ht := Cone.Bands.duration hc
  rw [hl] at ht
  omega

theorem all_fees (s : State) (ha : Fits A m n) (g : Nat) :
    n/(horizon (m+g)+1)*(g+1)≤charge s A n :=
  transfer (m:=m) (g:=g+1) (fun t => band (m+g) t) s ha

theorem uniform (s : State) (ha : Fits A m n) :
    n/(horizon m+1)≤charge s A n := by
  simpa only [Nat.add_zero,Nat.zero_add,Nat.mul_one] using all_fees s ha 0

theorem all_misses (ha : Fits A m n) (hd : Demand s A n) :
    n/(horizon m+1)≤failures s A n := by
  simpa only [charge,no_fee hd,Nat.add_zero] using uniform s ha

end
end LangtonsAnt.RangePower.Root.TraceBook.Ledger
