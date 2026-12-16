import SignTraceDormant

namespace LangtonsAnt.SignTrace.Dormant

example {s : State} {u a L p : Nat} {v : Point}
    (hc : Onset.Clocks s s.board u a L p v) : ¬(u=a ∧ a=L) := by
  have := restricted hc
  omega

example {T : Nat} : Affine blank T 104 12 ↔ 9977≤T := by
  rw [blank_law]
  constructor
  · intro hh; omega
  intro ht
  exact Or.inr ⟨ht,1,by decide,rfl,by decide⟩

#print axioms prefix_link
#print axioms query_iff
#print axioms matched
#print axioms tape
#print axioms blank_iff
#print axioms position
#print axioms motion
#print axioms signal_eq
#print axioms clocks
#print axioms step
#print axioms preset_iff
#print axioms profile
#print axioms none_iff
#print axioms extract_preset
#print axioms affine_iff
#print axioms blank_law
#print axioms blank_result
#print axioms zero
#print axioms restricted
#print axioms immediate
#print axioms positive_contact
#print axioms blank_witness
#print axioms seed_witness

end LangtonsAnt.SignTrace.Dormant
