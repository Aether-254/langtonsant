import BeaconDemand

/-!
# Phase ambiguity at every finite cut of the blank stream

Twenty-six different phase labels can remain possible on exact
count C≥25, even with the pose, support line and drift fixed. No
claim that other phases are impossible is made here.
-/
namespace LangtonsAnt.Pigment.Beacon
open Ledger Guide
set_option maxHeartbeats 0
variable {C c i : Nat}

theorem empty (C : Nat) : EqualReads (sample [] C).toState blank := by
  have z : (Tiles.initial []).toState=blank := by
    simp [Tiles.initial,Tiles.pad,Tiles.cells,FiniteState.toState,blank]
  rw [←z]
  exact invisible _ _

theorem prolong (K C c : Nat) :
    ∃ xs, xs.count true=c ∧ tape (sample xs C).toState K=tape blank K := by
  induction c with
  | zero => exact ⟨[],rfl,tape_eq.mpr (fun j _ => empty C j)⟩
  | succ c ih =>
    obtain ⟨xs,m,a⟩ := ih
    exact ⟨Relay.delayAfter xs K,(Relay.cost _ _).trans (congrArg Nat.succ m),
      (tape_eq.mpr (quiet xs K C)).trans a⟩

theorem possible (h : c≤C) (K : Nat) :
    ∃ f, Input C f ∧ tape f.toState K=tape blank K ∧ Phase f.toState (slot c) := by
  obtain ⟨xs,b,e⟩ := prolong K C c
  exact ⟨sample xs C,input (by omega),e,by rw [←b];exact sample_phase _ _⟩

theorem twenty_six (h : 25≤C) (r : i<104) (d : i%4=0) (K : Nat) :
    ∃ f, Input C f ∧ tape f.toState K=tape blank K ∧ Phase f.toState i := by
  let c := (15*(i/4)+18)%26
  have a : c≤C := by unfold c;omega
  have u : slot c=i := by unfold slot c;omega
  rw [←u]
  exact possible a K

theorem indecisive (h : 0<C) :
    ∃ f, Input C f ∧ EqualReads f.toState blank ∧ Bit f.toState true ∧
       ∀ K, ∃ g, Input C g ∧ tape g.toState K=tape f.toState K ∧ Bit g.toState false := by
  refine ⟨sample [] C,input (Nat.zero_le _),empty C,sample_tag [] C,?_⟩
  intro K
  obtain ⟨g,d,e,a⟩ := possible (c:=1) h K
  exact ⟨g,d,e.trans (tape_eq.mpr (fun j _ => (empty C j).symm)),⟨_,a,rfl⟩⟩

#print axioms possible
#print axioms twenty_six
#print axioms indecisive
end LangtonsAnt.Pigment.Beacon
