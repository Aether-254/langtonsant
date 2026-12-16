import SignTraceDelta

namespace LangtonsAnt.SignTrace.Delta

example {s : State} (hf : FiniteSupport s.board) :
    (∀ t, ∃ D, EndAt s t D) ↔ ∀ q, ¬Recurrent (fun i => (run s i).pos) q :=
  (finite_iff hf).trans nonrecurrent

example {s : State} {t D E : Nat} (h : EndAt s t D) (g : EndAt s (t+1) E)
    (hi : D<E) :
    readColor s t=false ∧ (run s (E-1)).pos=(run s t).pos ∧ (E-(t+1))%4=0 := by
  have hh := residue h g (Nat.ne_of_lt hi)
  rw [Nat.max_eq_right (Nat.le_of_lt hi)] at hh
  exact ⟨(rise h g hi).1,(rise h g hi).2.2.1,hh⟩

#print axioms bound
#print axioms unique
#print axioms exists_iff
#print axioms origin
#print axioms align
#print axioms flip_at
#print axioms difference_iff
#print axioms unique_final
#print axioms stops
#print axioms rise
#print axioms drop
#print axioms nonflat
#print axioms up_iff
#print axioms down_iff
#print axioms flat_iff
#print axioms residue
#print axioms separated
#print axioms empty_step
#print axioms single
#print axioms nonrecurrent
#print axioms next_iff
#print axioms pair_iff
#print axioms spread
#print axioms transience
#print axioms eventual
#print axioms outside
#print axioms all_iff
#print axioms finite_iff
#print axioms eventual_miss
#print axioms white
#print axioms uniform
#print axioms snapshot
#print axioms across
#print axioms fails
#print axioms cycle
#print axioms floor
#print axioms rises
#print axioms drops
#print axioms flat
#print axioms black
#print axioms fall
#print axioms jump

end LangtonsAnt.SignTrace.Delta
