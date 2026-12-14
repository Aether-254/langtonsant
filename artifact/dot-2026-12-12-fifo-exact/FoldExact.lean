import FoldUnroll

/-!
# Exact finite criterion for a specified positive-east drift

The witness construction does not need the arithmetic filters. They
only ensure completeness of a finite enumeration. An accepted list
need not be the actual launch history of the constructed seed: the
seed begins at the *last* launch, and earlier resets are used only to
construct its board. The period need not be least.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {v : Point} {P : Nat} {ys : List Int}

theorem test_positive (ht : test v P ys=true) : 0<v.1 ∧ 0<P := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  refine ⟨ht.1.1,?_⟩
  by_cases hz : P=0
  · simp only [hz,Nat.zero_div,walker,Bool.false_eq_true,and_false] at ht
  omega

theorem possible_of_test (ht : test v P ys=true) : possible v P=true :=
  (test_highway ht).fold_possible (seed_finite P ys) (test_positive ht).1

/-- Even if the original successful input is long or uses unbounded
heights, some accepted input meets the finite quota and palette. -/
theorem possible_iff_test : possible v P=true ↔ ∃ ys, test v P ys=true := by
  constructor
  · intro hp
    obtain ⟨ys,_,ht⟩ := possible_iff.mp hp
    exact ⟨ys,ht⟩
  · rintro ⟨_,ht⟩
    exact possible_of_test ht

theorem possible_seed (hp : possible v P=true) :
    ∃ ys, accepts v P ys=true ∧ FiniteSupport (seed P ys).board ∧
      (seed P ys).pos.1=0 ∧ (seed P ys).dir=.east ∧
      EasternTile (seed P ys) 0 P v ∧ HighwayFrom (seed P ys) 0 P v := by
  obtain ⟨ys,ha,ht⟩ := possible_iff.mp hp
  exact ⟨ys,by rw [accepts,ha,ht];rfl,seed_finite P ys,(seed_pose P ys).1,
    (seed_pose P ys).2,test_tile ht,test_highway ht⟩

/-- Exact decision criterion; synthesized highway starts at time zero. -/
theorem possible_iff_highway (hm : 0<v.1) : possible v P=true ↔
    ∃ s : State, FiniteSupport s.board ∧ HighwayFrom s 0 P v := by
  constructor
  · intro hp
    obtain ⟨ys,ht⟩ := possible_iff_test.mp hp
    exact ⟨seed P ys,seed_finite P ys,test_highway ht⟩
  · rintro ⟨_,hf,hh⟩
    exact hh.fold_possible hf hm

/-- Allowing a preperiod does not change the criterion. -/
theorem possible_iff_tail (hm : 0<v.1) : possible v P=true ↔
    ∃ (s : State) (T : Nat), FiniteSupport s.board ∧ HighwayFrom s T P v := by
  constructor
  · intro hp
    obtain ⟨s,hf,hh⟩ := (possible_iff_highway hm).mp hp
    exact ⟨s,0,hf,hh⟩
  · rintro ⟨_,_,hf,hh⟩
    exact hh.fold_possible hf hm

#print axioms possible_of_test
#print axioms possible_iff_test
#print axioms possible_seed
#print axioms possible_iff_highway
#print axioms possible_iff_tail

end LangtonsAnt.FreshPieces.Fold
