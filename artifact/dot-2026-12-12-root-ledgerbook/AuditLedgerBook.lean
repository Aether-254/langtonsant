import LedgerBook

namespace LangtonsAnt.RangePower.Root.TraceBook.Ledger

example : DemandPrice 9 3 16 62 :=
  (demand_iff (m:=9) (q:=3) (a:=16) (K:=62) (by decide) (by decide)).mpr
    (by decide)

example : ¬Tiny 9 3 16 61 := by
  rw [finite_iff (by decide) (by decide)]
  decide

example {A : Plan} {n : Nat} (s : State) (ha : Fits A 20 n)
    (hd : Demand s A n) : n/1813 ≤ failures s A n := by
  have h := all_misses ha hd
  rwa [show Cone.Bands.horizon 20=1812 by decide] at h

#print axioms collect_zero
#print axioms collect_step
#print axioms collect_mem
#print axioms extra_mem
#print axioms included
#print axioms cover
#print axioms span
#print axioms no_fee
#print axioms free_iff
#print axioms fits_left
#print axioms fits_right
#print axioms bill_shift
#print axioms extra_shift
#print axioms failure_step
#print axioms paid_step
#print axioms failure_add
#print axioms paid_split
#print axioms split_cost
#print axioms stationary
#print axioms stationary_cost
#print axioms short
#print axioms full_fee
#print axioms moving_of_price
#print axioms demand_price
#print axioms tiny
#print axioms needed
#print axioms sharp
#print axioms paint_sum
#print axioms colored_step
#print axioms colored_sum
#print axioms budget_sum
#print axioms unchanged
#print axioms color_entry
#print axioms initial
#print axioms clock
#print axioms maximal_cost
#print axioms packs
#print axioms transfer
#print axioms band
#print axioms all_fees
#print axioms uniform
#print axioms all_misses
#print axioms prefetch_iff
#print axioms demand_iff
#print axioms finite_iff
#print axioms eleven
#print axioms eighteen
#print axioms color_price
#print axioms colors_eighteen

end LangtonsAnt.RangePower.Root.TraceBook.Ledger
