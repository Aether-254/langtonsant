import SignTraceRigid

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid

example {s : State} (h : Fixed s 104 4)
    (m : ∀ B, ∃ t, B≤t ∧ ∀ i, i<208 → readColor s (t+i)=certifiedColor i) :
    EventuallyStandard s := by
  refine square_criterion.mpr ⟨h,?_⟩
  intro B
  obtain ⟨t,ht,hm⟩ := m B
  exact ⟨t,ht,fun i hi => (hm i hi).trans (highwaySeed_exact_reads i).symm⟩

example {s z : State} (h : Stable s 104) (c : Cluster s z) (he : EventuallyStandard z) :
    EventuallyStandard s := lift h c he

#print axioms finish_run
#print axioms four
#print axioms eight
#print axioms return_eight
#print axioms eight_toggles
#print axioms hook
#print axioms equiv
#print axioms infer
#print axioms rule_step
#print axioms Seeded.locations
#print axioms Seeded.revisit
#print axioms necessary
#print axioms propagate
#print axioms from_strip
#print axioms common
#print axioms scalar
#print axioms probe_window
#print axioms fixed_scalar
#print axioms launch
#print axioms follow
#print axioms accepted
#print axioms period_seed
#print axioms guide_if
#print axioms checked
#print axioms seed_read
#print axioms align
#print axioms canonical
#print axioms settle
#print axioms cut
#print axioms marker_iff
#print axioms standard_limit
#print axioms guide
#print axioms at_marker
#print axioms square_criterion
#print axioms scalar_criterion
#print axioms cluster_criterion
#print axioms lift

end LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid
