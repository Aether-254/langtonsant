import SignTraceLimit

namespace LangtonsAnt.SignTrace.Grid.Local.Limit

open Bilateral.Active.Compact

example (s : State) (P : Nat) :
    Stable s P ↔ ∀ z, Cluster s z → Equal z z 0 (0+P) := all

example {s : State} {k : Nat} (c : Patch s k) (h : Stable s 104) :
    Equal c.core c.core 0 104 ∧ (∃ U v, HighwayFrom c.core U 104 v) :=
  ⟨core_metric c h,core_period c h⟩

example {s : State} {k : Nat} (c : Patch s k) (h : Stable s 104) (Q : Nat) :
    Stable s Q ↔ ∃ U v, HighwayFrom c.core U Q v :=
  patch_spectrum h (by decide) c Q

example {s z : State} (h : Stable s 104) (hz : Cluster s z) :
    ∀ u, Cluster s u → ∃ a, a<104 ∧ Equal u z 0 a :=
  fun _ hu => orbit h (by decide) hz hu

#print axioms Along.cluster
#print axioms Along.shift
#print axioms normalized
#print axioms observe
#print axioms Along.transfer
#print axioms Along.translation
#print axioms selected
#print axioms core_metric
#print axioms core_period
#print axioms smaller
#print axioms next_bit
#print axioms retained
#print axioms reads_at
#print axioms realizes
#print axioms extract
#print axioms failed
#print axioms test
#print axioms all
#print axioms row_only
#print axioms label
#print axioms each
#print axioms Phase.hit
#print axioms Phase.rotate
#print axioms Phase.same
#print axioms delta
#print axioms Phase.compare
#print axioms orbit
#print axioms Phase.track
#print axioms tracking
#print axioms spectrum
#print axioms physical_spectrum
#print axioms patch_spectrum
#print axioms tail

end LangtonsAnt.SignTrace.Grid.Local.Limit
