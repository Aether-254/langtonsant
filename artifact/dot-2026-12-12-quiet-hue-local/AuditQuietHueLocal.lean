import QuietHueLocal

namespace LangtonsAnt.BlackCountBound.Sluice.HueLocal

open HueMarks (cost)

example (s : State) (a n i : Nat) (hi : i≤n) :
    inside s a n i+rebate s a n=cost s (a+i) :=
  partition hi

example (n d : Nat) : Codec n (2^(2*d-1)) (fun s a => width s a n≤d) :=
  distinct n d

example (n t : Nat) :
    Codec n (2^(t-1-t/20)) (fun s a => slots s a n≤t ∧ bill s a n≤t/4) :=
  quarter n t

example (d t k : Nat) : size 0 d t k=1 := zero d t k

example (n t k : Nat) (hn : 0<n) : size n 0 t k=0 :=
  no_queries hn (Or.inl rfl)

#print axioms unchanged
#print axioms constant
#print axioms same_length
#print axioms intersection
#print axioms partition
#print axioms refund
#print axioms marked
#print axioms kept
#print axioms valid
#print axioms span_eq
#print axioms jumps
#print axioms parts
#print axioms weight_eq
#print axioms positive
#print axioms limits
#print axioms empty
#print axioms tally
#print axioms aligned
#print axioms mates
#print axioms ledger
#print axioms bounds
#print axioms accepted
#print axioms budget
#print axioms anchor
#print axioms reclaimed
#print axioms local_size
#print axioms decode
#print axioms local_charge
#print axioms selected
#print axioms included
#print axioms eligible
#print axioms exact_fit
#print axioms packed
#print axioms price
#print axioms zero
#print axioms discard
#print axioms mass
#print axioms ceiling
#print axioms on_peak
#print axioms any_mask
#print axioms span_price
#print axioms slot_price
#print axioms no_queries
#print axioms drop
#print axioms distinct_bits
#print axioms saving
#print axioms reduced_bits
#print axioms combined
#print axioms codec
#print axioms all_caps
#print axioms distinct
#print axioms reduced
#print axioms rebated
#print axioms quarter
#print axioms empty_bracket
#print axioms ranges

end LangtonsAnt.BlackCountBound.Sluice.HueLocal
