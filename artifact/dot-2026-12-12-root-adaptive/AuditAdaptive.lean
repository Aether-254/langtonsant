import AdaptiveCheck

namespace LangtonsAnt.RangePower.Root.Adaptive

example (m a b K : Nat) (hb : 0<b) :
    check m a b K=true ↔ Valid m a b K := check_iff hb

example (m a b : Nat) (hb : 0<b) :
    Uniform m a b ↔ ∃ K, check m a b K=true := uniform_iff hb

#print axioms Meets.cut
#print axioms Meets.prefix
#print axioms Meets.first
#print axioms Meets.reach
#print axioms Meets.limit
#print axioms Meets.forward
#print axioms Meets.backward
#print axioms Meets.point
#print axioms extract
#print axioms extremes
#print axioms perm_rank
#print axioms edges
#print axioms rank_le
#print axioms expense_bound
#print axioms sum
#print axioms cap_bound
#print axioms Meets.bound
#print axioms miss
#print axioms empty
#print axioms split
#print axioms Local.cut
#print axioms surgery
#print axioms improve
#print axioms step_le
#print axioms short_iff
#print axioms Valid.strong
#print axioms Valid.strict
#print axioms affine_iff
#print axioms pick_iff
#print axioms hits_crop
#print axioms alarm_iff
#print axioms advance
#print axioms explore_iff
#print axioms relocate_inj
#print axioms relocate_mem
#print axioms relocate_inside
#print axioms bad_iff
#print axioms check_iff
#print axioms uniform_iff
#print axioms replay
#print axioms witness_iff
#print axioms finite_iff
#print axioms validDec

end LangtonsAnt.RangePower.Root.Adaptive
