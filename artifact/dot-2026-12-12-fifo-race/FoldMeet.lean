import FoldChamber

/-!
# A meeting bound for two speeds

Use the short-list reservoir deadline without ever retaining all
the visited lists. Once a productive trajectory has a repeat at
indices i<j, the walkers at speeds one and two meet by time j.
Conversely a meeting after a fully live fast trace certifies
the infinite suffix, including when the initial list is transient.
-/

namespace LangtonsAnt.FreshPieces.Fold

def Passing (B : Nat) (l : List Int) (k : Nat) :=
  ∀ i, i<k → live B (climb B l i)=true

def Meet (B : Nat) (l : List Int) (k : Nat) :=
  climb B l k=climb B l (2*k)

variable {B i j k : Nat} {l : List Int}

theorem Passing.more (h : Passing B l k)
    (hu : live B (climb B l k)=true) : Passing B l (k+1) := by
  intro i hi
  by_cases he : i=k
  · rwa [he]
  exact h i (by omega)

theorem Passing.meet (h : Passing B l (2*k)) (hk : 0<k) (he : Meet B l k) :
    Productive B l := productive_of_repeat h (show k<2*k by omega) he

theorem repeat_meet (hi : i<j) (he : climb B l i=climb B l j) :
    ∃ k, i<k ∧ k≤j ∧ Meet B l k := by
  let p := j-i
  have hp : 0<p := by unfold p;omega
  have hc : climb B (climb B l i) p=climb B l i := by
    rw [←climb_add,show i+p=j by unfold p;omega,he]
  let q := i/p+1
  let k := p*q
  have hk : k=p*(i/p)+p := Nat.mul_succ _ _
  have h₀ := Nat.div_add_mod i p
  have h₁ := Nat.mod_lt i hp
  have h₂ : p=j-i := rfl
  refine ⟨k,by omega,by omega,?_⟩
  have hh : climb B l (i+k)=climb B l i := by
    rw [climb_add]
    exact climb_turns hc q
  unfold Meet
  have hu := congrArg (fun a => climb B a (k-i)) hh
  rw [←climb_add,←climb_add,show i+k+(k-i)=2*k by omega,
    show i+(k-i)=k by omega] at hu
  exact hu.symm

theorem Passing.rendezvous (h : Passing B l (2*deadline B)) :
    ∃ k, 0<k ∧ k≤deadline B ∧ Meet B l k := by
  have hd : 0<deadline B := by rw [deadline];omega
  have hh : Prefix B l (deadline B) := fun i hi => h _ (by omega)
  obtain ⟨i,j,_,hi,hj,he⟩ := hh.collision
  obtain ⟨k,hk,hk',hm⟩ := repeat_meet hi he
  exact ⟨k,by omega,by omega,hm⟩

theorem meet_circuit (h : Productive B l) (hk : 0<k) (he : Meet B l k) :
    circuit B (climb B l k) k=some
      (((k:Int),winding B (climb B l k) k),elapsed B (climb B l k) k) := by
  have hh := segment_circuit (fun n _ => h n) (show k<2*k by omega) he
  rwa [show 2*k-k=k by omega] at hh

#print axioms Passing.meet
#print axioms repeat_meet
#print axioms Passing.rendezvous
#print axioms meet_circuit

end LangtonsAnt.FreshPieces.Fold
