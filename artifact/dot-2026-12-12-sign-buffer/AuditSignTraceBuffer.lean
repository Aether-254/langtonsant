import SignTraceBuffer

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer

open Profiles

example (s : State) (a n : Nat) :
    readLocal (localTape (reel s) a n) n = size s a n := local_sites s a n

example (s : State) {L n m i : Nat} (hc : need n≤L) (hm : m≤n) (hi : i+m≤L) :
    get (fromTape (pack (reel s) L ((n-1)/4)) L m) i = size s i m :=
  table_sites s hc hm hi

example (F : Film) {n k : Nat} (a : Nat) (h : (n-1)/4=k) (hk : 2≤k) :
    fields (localTape F a n) = 6*k*k := by
  rw [local_count _ _ h,ite_eq_right (by omega : k≠1)]

example (xs : Array (Array Bool)) (L m : Nat) :
    (fromTape xs L m).size = L+1-m := table_size xs L m

#print axioms size_tab
#print axioms get_tab
#print axioms get_push
#print axioms get_last
#print axioms pass_size
#print axioms pass_get
#print axioms complement
#print axioms pick_ok
#print axioms render_size
#print axioms render_ok
#print axioms stage_size
#print axioms output_size
#print axioms same_input
#print axioms stage_ok
#print axioms output_ok
#print axioms output_answer
#print axioms slots
#print axioms col_size
#print axioms row_at
#print axioms covered
#print axioms fields_push
#print axioms count_fields
#print axioms horizon_short
#print axioms horizon_first
#print axioms horizon_linear
#print axioms tape_count
#print axioms row_entries
#print axioms table_size
#print axioms table_eq
#print axioms table_sites
#print axioms local_count
#print axioms reader_eq
#print axioms local_sites

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer
