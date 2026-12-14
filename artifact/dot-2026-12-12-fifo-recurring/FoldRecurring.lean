import FoldBalance

/-!
# Every successful input is a recurrent chronological signature

This is stronger than existence of a translating seed. The supplied
heights, including the implicit first zero, recur on the synthesized
seed itself at each sufficiently far cut k*m. Their common vertical
translation is exactly k*d. Nothing identifies the resets used to
construct the board with an actual prehistory of the seed.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {v : Point} {P n k : Nat} {l : List Int} {Y : Int}

theorem test_shift (ht : test v P l=true) (hy : 0≤Y) (n : Nat) :
    prior P l (Y+v.1) ++ visits (seed P l) (Y+v.1) (P+n) =
      (prior P l Y ++ visits (seed P l) Y n).map (·+v.2) := by
  have hh := test_highway ht
  have he (j : Nat) (_ : j<n) :
      (run (run (seed P l) P) j).pos=addPoint (run (seed P l) j).pos v ∧
      (run (run (seed P l) P) j).dir=(run (seed P l) j).dir := by
    rw [←run_add,Nat.add_comm P j]
    exact hh j (Nat.zero_le _)
  rw [visits_add,←List.append_assoc,test_balance ht hy,visits_shift _ _ v Y he,
    List.map_append]

theorem test_visits (ht : test v P l=true) (k n : Nat) :
    prior P l ((k:Int)*v.1) ++ visits (seed P l) ((k:Int)*v.1) (P*k+(n+1)) =
      (0::l).map (fun y => y+(k:Int)*v.2) := by
  obtain ⟨hm,hp⟩ := test_positive ht
  induction k with
  | zero =>
    obtain ⟨hx,hd⟩ := seed_pose P l
    have hw (j : Nat) (_ : j<n+1) : 0≤(run (seed P l) j).pos.1 :=
      ((test_tile ht).lift hp (Int.le_of_lt hm) j).1
    simp only [Int.natCast_zero,Int.zero_mul,Nat.mul_zero,Nat.zero_add,Int.add_zero,
      List.map_id']
    rw [visits_zero hd hx (by omega) hw]
    exact past_zero hp _ _ _
  | succ k ih =>
    have hy : 0≤(k:Int)*v.1 :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt hm)
    rw [Int.natCast_succ,Int.add_mul,Int.add_mul,Int.one_mul,Int.one_mul,
      Nat.mul_succ,show P*k+P+(n+1)=P+(P*k+(n+1)) by omega,
      test_shift ht hy,ih,List.map_map]
    apply List.map_congr_left
    intro y _
    simp only [Function.comp_def,Int.add_assoc]

/-- For every successful list, not only the shortest one, and for every
horizon from the k-th period onward. This is a list identity, not just
membership, a cardinality bound, or equality up to cyclic permutation. -/
theorem test_recurs (ht : test v P l=true) (hk : (P:Int)≤(k:Int)*v.1)
    (hn : P*k≤n) :
    (eastEntries ((k:Int)*v.1) (seed P l) n).map (row (seed P l)) =
      (0::l).map (fun y => y+(k:Int)*v.2) := by
  have hp := (test_positive ht).2
  have hx := (seed_pose P l).1
  have he := test_visits ht k (n-P*k)
  rw [show P*k+(n-P*k+1)=n+1 by omega,prior,past_off hk,List.nil_append,
    visits_entries,stamp_off (by omega),List.nil_append] at he
  exact he

/-- The exact first arrival and normalized suffix are physically
observed in the future on that cut. -/
theorem test_signature (ht : test v P l=true) (hk : (P:Int)≤(k:Int)*v.1)
    (hn : P*k≤n) :
    ∃ a is, eastEntries ((k:Int)*v.1) (seed P l) n=a::is ∧
      row (seed P l) a=(k:Int)*v.2 ∧
      is.map (fun i => row (seed P l) i-row (seed P l) a)=l := by
  have he := test_recurs ht hk hn
  rw [List.map_cons,Int.zero_add] at he
  cases h : eastEntries ((k:Int)*v.1) (seed P l) n with
  | nil => rw [h,List.map_nil] at he;contradiction
  | cons a is =>
    rw [h,List.map_cons] at he
    obtain ⟨ha,hi⟩ := List.cons.inj he
    refine ⟨a,is,rfl,ha,?_⟩
    have hu := congrArg (List.map (fun y => y-(k:Int)*v.2)) hi
    simp only [List.map_map,Function.comp_def,Int.add_sub_cancel,List.map_id'] at hu
    rwa [ha]

#print axioms test_shift
#print axioms test_visits
#print axioms test_recurs
#print axioms test_signature

end LangtonsAnt.FreshPieces.Fold
