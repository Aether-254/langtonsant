import MooringConcentrate

/-!
# Both arithmetic extremes at a prescribed cut count

The two optimizations coincide exactly when at most one stretch
can be nontrivial. A split with two long stretches witnesses
strict separation in every other feasible case.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

variable {ds : List Nat} {r m : Nat}

theorem units (n : Nat) :
    (List.replicate n 1).sum=n ∧ big (List.replicate n 1)=0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,List.sum_cons,big,ite_eq_right (by decide),ih.1,ih.2]
    omega

theorem big_bound (q : Split r m ds) :
    big ds≤m ∧ big ds+m≤r := by
  obtain ⟨rfl,rfl,p⟩ := q
  induction ds with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons k ds ih =>
    rw [List.forall_mem_cons] at p
    have h := ih p.2
    rw [big,List.length_cons,List.sum_cons]
    split <;> omega

theorem maximum_fee (a : Allowed r m) :
    (∃ ds, Split r m ds ∧ (ds.map fee).sum=peak r m) ∧
    ∀ ds, Split r m ds → (ds.map fee).sum≤peak r m := by
  constructor
  · rcases a with ⟨rfl,rfl⟩ | ⟨h,v⟩
    · exact ⟨[],by simp [Split],rfl⟩
    let ds := (r-m+1)::List.replicate (m-1) 1
    have q : Split r m ds := by
      unfold Split ds
      rw [List.sum_cons,List.length_cons,(units _).1,List.length_replicate]
      refine ⟨by omega,by omega,?_⟩
      simp
    refine ⟨ds,q,q.dearest.mpr ?_⟩
    rw [show ds=(r-m+1)::List.replicate (m-1) 1 by rfl,big,(units _).2]
    split <;> decide
  intro ds q
  have e := q.price
  omega

theorem two_large (h : 2≤m) (g : m+2≤r) :
    ∃ ds, Split r m ds ∧ 2≤big ds := by
  refine ⟨(r-m)::2::List.replicate (m-2) 1,?_,?_⟩
  · unfold Split
    rw [List.sum_cons,List.sum_cons,List.length_cons,List.length_cons,
      (units _).1,List.length_replicate]
    refine ⟨by omega,by omega,?_⟩
    simp;omega
  rw [big,ite_eq_left (by omega),big,ite_eq_left (by decide)]
  omega

theorem coincide (a : Allowed r m) :
    tariff r m=peak r m ↔ m≤1 ∨ r≤m+1 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    obtain ⟨ds,q,y⟩ := two_large (show 2≤m by omega) (show m+2≤r by omega)
    have b := (minimum a).2 ds q
    have c := (maximum_fee a).2 ds q
    have u := q.dearest.mp (by omega)
    omega
  intro h
  obtain ⟨ds,q,e⟩ := (minimum a).1
  have z := big_bound q
  exact e.symm.trans (q.dearest.mpr (by omega))

#print axioms units
#print axioms big_bound
#print axioms maximum_fee
#print axioms two_large
#print axioms coincide
end LangtonsAnt.Foreland.Mooring
