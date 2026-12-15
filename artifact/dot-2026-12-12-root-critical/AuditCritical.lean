import CriticalUniform

namespace LangtonsAnt.RangePower.Root.Adaptive

example {m a b : Nat} (hb : 0<b) : Uniform m a b ↔
    ∀ t, Canonical t → ∀ A, A.length≤m → A.Nodup → Mild A t a b := mild_iff hb

example {m a b : Nat} {s : State} (hb : 0<b) : Along s m a b ↔
    ∀ t, Canonical t → Echo s t → ∀ A, A.length≤m → A.Nodup → Deficit A t a b :=
  echo_deficit_iff hb

#print axioms compact_marks
#print axioms replay_patch
#print axioms compact_tall
#print axioms relaxed
#print axioms Bounded.strict
#print axioms along_iff
#print axioms tiled
#print axioms delayed
#print axioms relocate_restore
#print axioms restore_inside
#print axioms Tall.home
#print axioms Echo.transfer
#print axioms no_along
#print axioms no_uniform
#print axioms Echo.margin
#print axioms Tall.start
#print axioms Tall.mass
#print axioms Tall.size
#print axioms Full.essential
#print axioms Tall.swing
#print axioms Full.swings
#print axioms Full.late
#print axioms critical
#print axioms critical_check
#print axioms critical_echo
#print axioms mild_iff
#print axioms deficit_iff
#print axioms echo_mild_iff
#print axioms echo_deficit_iff
#print axioms first_budget
#print axioms first_check

end LangtonsAnt.RangePower.Root.Adaptive
