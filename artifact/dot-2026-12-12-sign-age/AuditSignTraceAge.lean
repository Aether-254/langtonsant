import SignTraceAge

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Age

open Bilateral.Active

example {s : State} (hf : FiniteSupport s.board) (h : Stable s 104)
    (hu : ∀ z, Cluster s z → ¬Supply z) :
    ∃ D, 0<D ∧ FrequentOld s 104 D :=
  fixed (Supply.of_finite hf) h (by omega) hu

example {s : State} {P D : Nat} (h : FrequentOld s P D)
    (z : State) (hz : Cluster s z) (k : Nat) : Hunt.Seen k z (k*D) :=
  ((h.dense hz).found k).seen

#print axioms join
#print axioms push_back
#print axioms usable
#print axioms blocks
#print axioms fixed
#print axioms ends_at
#print axioms fresh
#print axioms in_block
#print axioms FrequentOld.dense
#print axioms Dense.found
#print axioms Dense.infinite
#print axioms FrequentOld.infinite
#print axioms finite_probe
#print axioms rate_iff
#print axioms FrequentOld.rate
#print axioms Rate.infinite
#print axioms anchor_iff
#print axioms dense_iff
#print axioms linear_iff
#print axioms bundle
#print axioms finite_source

end LangtonsAnt.SignTrace.Grid.Local.Limit.Age
