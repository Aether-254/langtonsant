import SignTraceLace

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace

open Bilateral.Active Age

example {s : State} {P D : Nat} (h : FrequentOld s P D) (T A H G B k : Nat) (hk : 0<k) :
    ∃ n xs ys, B≤n ∧ Mesh s P T A H G n ((2*k-1+H)*D) k xs ys :=
  cofinal_grids h T A H G B k hk

example {s : State} (hf : FiniteSupport s.board) (h : Stable s 104)
    (hu : ∀ z, Cluster s z → ¬Supply z) : ∃ D, 0<D ∧ Grids s 104 D :=
  interlace (Supply.of_finite hf) h (by omega) hu

#print axioms unique_end
#print axioms Cord.starts
#print axioms Cord.sites
#print axioms Cord.ink
#print axioms Row.starts
#print axioms Row.sites
#print axioms Row.take
#print axioms Row.select
#print axioms Cord.wider
#print axioms rows
#print axioms attain
#print axioms threshold
#print axioms parts
#print axioms mid_size
#print axioms few
#print axioms many
#print axioms build
#print axioms Mesh.common
#print axioms Mesh.cross
#print axioms Mesh.distinct
#print axioms Mesh.protected
#print axioms Mesh.cluster
#print axioms Mesh.block
#print axioms cofinal_grids
#print axioms interlace
#print axioms conditional

end LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace
