import SignTraceSignature

namespace LangtonsAnt.SignTrace.Signature

example (f : FiniteState) (U P : Nat) (w : Point)
    (hp : 0<P) (h : HighwayFrom f.toState U P w) :
    ∃ r, extract f U P w=some r ∧ Certified f r := by
  have hc := certified h hp
  exact ⟨_,extract_iff.mpr ⟨hp,h,hc⟩,hc⟩

example {f : FiniteState} {U P : Nat} {w : Point} {r : Profile}
    (hr : extract f U P w=some r) :
    (r.L=r.u → 0<r.u → r.a<r.u) ∧
    (∀ T Q d, stepAt r T Q=some d ↔ Affine f.toState T Q d) := by
  have hc := (extract_iff.mp hr).2.2
  exact ⟨fun he hp => (Onset.comparison hc.clock).2.2 (by omega) he,
    fun _ _ _ => stepAt_iff hc⟩

example : stepAt ⟨5,3,5,104,(-2,-2),12⟩ 3 208=some 24 := by decide
example : shiftAt ⟨5,3,5,104,(-2,-2),12⟩ 3 208=none := by decide
example : mark 5 (-3,1) 7 (6,1) (0,3)=18 := by decide
example : mark 5 (-3,1) 7 (6,1) (0,2)=0 := by decide
example : mark 4 (0,-2) 3 (6,1) (6,-5)=16 := by decide

#print axioms sweep_le
#print axioms highest_le
#print axioms next
#print axioms early_le
#print axioms count_ray
#print axioms at_ray
#print axioms mark_le
#print axioms late_le
#print axioms cutoff_le
#print axioms missed
#print axioms before
#print axioms exact_last
#print axioms cutoff_eq
#print axioms pair_step
#print axioms raw
#print axioms scan_le
#print axioms scan_eq
#print axioms leastFrom_eq
#print axioms periodic_check
#print axioms at_start
#print axioms accepts_iff
#print axioms parameters
#print axioms period_eq
#print axioms raw_balance
#print axioms unshift
#print axioms rise_eq
#print axioms attained
#print axioms starts
#print axioms drift
#print axioms build_eq
#print axioms certified
#print axioms unique
#print axioms extract_iff
#print axioms rejected
#print axioms exists_output
#print axioms last_iff
#print axioms absent_iff
#print axioms status
#print axioms translation
#print axioms affine
#print axioms mapped
#print axioms shiftAt_iff
#print axioms stepAt_iff
#print axioms answers

end LangtonsAnt.SignTrace.Signature
