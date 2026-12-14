import FoldRaceAlign

/-!
# The exact threshold for successful lists

On a productive trajectory, acceptance by *any* FIFO translation test
starts at precisely the first entry into the cycle, independently
of the candidate displacement or time. This refers to the per-list
test, not necessarily the earliest physical shift on a given ant.
The first positive lap there gives the primitive translation.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {v : Point} {l : List Int} {B n i j k c P : Nat}

theorem Productive.return_iff (h : Productive B l) :
    (∃ v P, test v P l=true) ↔ ∃ n, 0<n ∧ climb B l n=l := by
  constructor
  · rintro ⟨v,P,ht⟩
    have hm := (test_positive ht).1
    have hc := (test_cutoff ht).mpr ((test_productive_iff ht).mp h)
    exact ⟨_,by omega,(circuit_iff.mp hc).2.2.1⟩
  rintro ⟨n,hn,hc⟩
  have hh : circuit B l n=some (((n:Int),winding B l n),elapsed B l n) :=
    circuit_iff.mpr ⟨hn,fun i _ => h i,hc,rfl,rfl⟩
  exact ⟨_,_,circuit_sound hh⟩

theorem repeat_forward (he : climb B l i=climb B l (i+k)) (hj : i≤j) :
    climb B l j=climb B l (j+k) := by
  have hh := congrArg (fun a => climb B a (j-i)) he
  rwa [←climb_add,←climb_add,show i+(j-i)=j by omega,
    show i+k+(j-i)=j+k by omega] at hh

theorem repeat_back (hn : 0<n) (ha : climb B (climb B l j) n=climb B l j)
    (he : climb B l i=climb B l (i+k)) : climb B l j=climb B l (j+k) := by
  have hi : i≤n*i := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right i hn
  have hh := repeat_forward he (show i≤j+n*i by omega)
  rw [climb_add B l j,climb_turns ha,climb_add B l (j+n*i),
    climb_add B l j,climb_turns ha,←climb_add] at hh
  exact hh

theorem Productive.first_lap (h : Productive B l) (hn : 0<n) (hc : climb B l n=l)
    (hmin : ∀ i, 0<i → i<n → climb B l i≠l) :
    lookup B l n=some (((n:Int),winding B l n),elapsed B l n) := by
  have hh : Code.find B l n=some (((n:Int),winding B l n),elapsed B l n) := by
    rw [Code.find_eq]
    exact circuit_iff.mpr ⟨hn,fun i _ => h i,hc,rfl,rfl⟩
  cases he : lookup B l n with
  | none =>
    have hu := lookup_none.mp he n (Nat.le_refl _)
    rw [hu] at hh
    contradiction
  | some x =>
    obtain ⟨v,P⟩ := x
    obtain ⟨i,hi,hg,_⟩ := lookup_first he
    have hm := hg
    rw [Code.find_eq] at hm
    obtain ⟨hp,_,ha,_⟩ := circuit_iff.mp hm
    have ht : i=n := Nat.le_antisymm hi (Nat.le_of_not_gt (fun h' => hmin _ hp h' ha))
    rw [ht,hh] at hg
    exact hg.symm

namespace Code

theorem lead_exact (h : chase B l c=.met k) (j : Nat) :
    lead B l k≤j ↔ ∃ v P, test v P (climb B l j)=true := by
  obtain ⟨hp,hk,_,he,_⟩ := chase_met h
  obtain ⟨_,hc,hmin⟩ := lead_spec he
  rw [←climb_add] at hc
  rw [(hp.residual j).return_iff]
  constructor
  · intro hj
    exact ⟨k,hk,by rw [←climb_add];exact (repeat_forward hc.symm hj).symm⟩
  rintro ⟨n,hn,ha⟩
  exact Nat.le_of_not_gt (fun hj => hmin j hj (repeat_back hn ha hc.symm))

theorem lap_exact (h : chase B l c=.met k) :
    let m := climb B l (lead B l k)
    let n := lap B m k
    0<n ∧ n≤k ∧ lookup B m n=some (((n:Int),winding B m n),elapsed B m n) := by
  obtain ⟨hp,hk,_,he,_⟩ := chase_met h
  obtain ⟨_,hc,_⟩ := lead_spec he
  obtain ⟨hn,hb,hh,hmin⟩ := lap_spec hk hc
  exact ⟨hn,hb,(hp.residual _).first_lap hn hh hmin⟩

#print axioms Productive.return_iff
#print axioms repeat_back
#print axioms Productive.first_lap
#print axioms lead_exact
#print axioms lap_exact

end Code
end LangtonsAnt.FreshPieces.Fold
