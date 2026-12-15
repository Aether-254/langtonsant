import ScribePrefix

/-!
# A late binary choice costs at most one initial mark

Both realizations are fixed finite initial boards. The choice is
between leaving one fresh site white and making it black initially;
nothing changes the board online. The split can be delayed past any
prescribed observation time.
-/
namespace LangtonsAnt.Pigment.Scribe
open Ledger Fuse
set_option maxHeartbeats 0
variable {a : Forecast} {s : State} {f g : FiniteState} {n k : Nat}

theorem alternative (d : f.black.Nodup) (n : Nat) :
    ∃ g : FiniteState, g.black.Nodup ∧ g.black.length=f.black.length+1 ∧
      ∃ k≥n, Match f g k ∧ readColor g.toState k≠readColor f.toState k := by
  have vacuous : Pinned (fun _ => False) := fun _ => ⟨0,fun _ _ z => z.elim⟩
  obtain ⟨_,_,g,t,b,w,e,_⟩ := Ledger.insert vacuous d n
  obtain ⟨k,u,j⟩ := exists_first_nat (fun i => readColor g.toState i≠readColor f.toState i) (by
    apply Classical.byContradiction
    exact fun h => e (fun i => Classical.byContradiction (fun ne => h ⟨i,ne⟩)))
  have l : n≤k := by
    by_cases z : k<n
    · exact (u (w.reads k z)).elim
    omega
  exact ⟨g,b,by rw [t,List.length_cons],k,l,
    ⟨w.pos,w.dir,fun i h => Classical.byContradiction (j i h)⟩,u⟩

theorem missed (w : a s k≠readColor s k) : loss a s (k+1)=loss a s k+1 := by
  rw [loss,ite_eq_right w]

theorem branch (causal : Causal a) (d : f.black.Nodup) (n : Nat) :
    ∃ g : FiniteState, g.black.Nodup ∧ g.black.length≤f.black.length+1 ∧ Match f g n ∧
      ∃ k>n, loss a f.toState n+1 ≤ loss a g.toState k := by
  obtain ⟨g,b,l,k,u,w,z⟩ := alternative d n
  have monot := mono a f.toState u
  by_cases ok : a f.toState k=readColor f.toState k
  · have err : a g.toState k≠readColor g.toState k := by
      rw [causal _ _ _ w.pos w.dir w.reads,ok]
      exact Ne.symm z
    refine ⟨g,b,Nat.le_of_eq l,⟨w.pos,w.dir,shorten w.reads u⟩,k+1,by omega,?_⟩
    rw [missed err,causal.same w.pos w.dir w.reads]
    omega
  exact ⟨f,d,by omega,⟨rfl,rfl,fun _ _ => rfl⟩,k+1,by omega,by rw [missed ok];omega⟩

theorem fill (d : f.black.Nodup) (n : Nat) {C : Nat} (u : f.black.length≤C) :
    ∃ g : FiniteState, g.black.Nodup ∧ g.black.length=C ∧ Match f g n := by
  obtain ⟨k,rfl⟩ := Nat.le.dest u
  clear u
  induction k with
  | zero => exact ⟨f,d,rfl,⟨rfl,rfl,fun _ _ => rfl⟩⟩
  | succ k ih =>
    obtain ⟨g,b,r,w⟩ := ih
    obtain ⟨z,h,m,t,l,e,_⟩ := alternative b n
    exact ⟨z,h,by omega,w.trans ⟨e.pos,e.dir,shorten e.reads l⟩⟩

#print axioms alternative
#print axioms branch
#print axioms fill
end LangtonsAnt.Pigment.Scribe
