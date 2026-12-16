import SextantSound

namespace LangtonsAnt.Oblique.Flow.Sextant
open Roof

/-- Keep the seven reductions separate. Whole-packet reduction of the
densest cases can exceed the per-process kernel memory budget. -/
theorem join_ports {k q : Nat} {T : Bank}
    (cap : fits k (T q) (spread k 6 53) 0 = true)
    (p0 : launch k T q 0 = true) (p1 : launch k T q 1 = true)
    (p2 : launch k T q 2 = true) (p3 : launch k T q 3 = true)
    (p4 : launch k T q 4 = true) (p5 : launch k T q 5 = true)
    (p6 : launch k T q 6 = true) : test k T q = true := by
  unfold test
  split
  · rfl
  rw [Bool.and_eq_true,List.all_eq_true]
  refine ⟨cap,fun j hj => ?_⟩
  rw [List.mem_range] at hj
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

#print axioms join_ports
#print axioms closed_of_block
#print axioms Closed.book
end LangtonsAnt.Oblique.Flow.Sextant
