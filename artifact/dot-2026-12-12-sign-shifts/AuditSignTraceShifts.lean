import SignTraceShifts

namespace LangtonsAnt.SignTrace.Shifts

example {f : FiniteState} {r : Signature.Profile} (hr : Signature.Certified f r)
    (t : Nat) (ht : t<r.u) :
    (relative f r t).u=(relative f r t).L ∧
      (relative f r t).a<(relative f r t).u ↔
      load f r t=[] ∧ predecessor f r∈(f.run t).black := by
  change r.u-t=_ ∧ _<r.u-t ↔ _
  rw [(transient hr ht).1]
  exact ⟨fun hh => hh.2,fun hh => ⟨((equal_iff hr ht).mpr hh).symm,hh⟩⟩

example {f : FiniteState} {r : Signature.Profile} (hr : Signature.Certified f r)
    (t k : Nat) (ht : r.u≤t) :
    (relative f r (t+r.p*k)).a=(relative f r t).a := by
  rw [repeated hr ht]

#print axioms law
#print axioms motion
#print axioms concatenate
#print axioms growth
#print axioms reset
#print axioms fixed
#print axioms compose
#print axioms visits_iff
#print axioms member
#print axioms empty
#print axioms bound
#print axioms empty_iff
#print axioms equal_iff
#print axioms transient
#print axioms translated
#print axioms exact
#print axioms earlier_iff
#print axioms same_iff
#print axioms cancel_iff
#print axioms agreement
#print axioms slide
#print axioms reuse
#print axioms contacts
#print axioms normal
#print axioms periodic
#print axioms valid_index
#print axioms repeated
#print axioms reduce
#print axioms size
#print axioms row
#print axioms lookup_iff
#print axioms same_time
#print axioms earliest
#print axioms toggle_filter
#print axioms load_step
#print axioms flips
#print axioms persists
#print axioms tick_eq
#print axioms compare_eq
#print axioms emit_eq
#print axioms row_eq
#print axioms earlier_row
#print axioms same_row
#print axioms run_iff
#print axioms strict_fold
#print axioms fold
#print axioms accessible
#print axioms answers

end LangtonsAnt.SignTrace.Shifts
