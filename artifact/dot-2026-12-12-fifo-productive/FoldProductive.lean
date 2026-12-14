import FoldDeadline

/-!
# Finite test for infinite productivity

An unbounded stream of local successes is equivalent to one finite
prefix, with no period, displacement, or bound on the input list.
This property is stronger than survival of the initial terminal
trajectory. It may hold at a transient, before reaching a circuit.
-/

namespace LangtonsAnt.FreshPieces.Fold

def Productive (B : Nat) (l : List Int) :=
  ∀ j, live B (climb B l j)=true

variable {B n i j : Nat} {l : List Int}

theorem Productive.prefix (h : Productive B l) (n : Nat) : Prefix B l n :=
  fun i _ => h i

theorem Productive.residual (h : Productive B l) (i : Nat) :
    Productive B (climb B l i) := by
  intro j
  rw [←climb_add]
  exact h _

theorem Productive.ready (h : Productive B l) : Settled B l :=
  (live_iff.mp (h 0)).1

theorem segment_circuit (h : ∀ k, k<j → live B (climb B l k)=true)
    (hi : i<j) (he : climb B l i=climb B l j) :
    circuit B (climb B l i) (j-i)=some
      ((((j-i:Nat):Int),winding B (climb B l i) (j-i)),elapsed B (climb B l i) (j-i)) := by
  apply circuit_iff.mpr
  refine ⟨by omega,?_,?_,rfl,rfl⟩
  · intro k hk
    rw [←climb_add]
    exact h _ (by omega)
  rw [←climb_add,show i+(j-i)=j by omega,he]

theorem productive_of_repeat (h : ∀ k, k<j → live B (climb B l k)=true)
    (hi : i<j) (he : climb B l i=climb B l j) : Productive B l := by
  have hc := segment_circuit h hi he
  intro k
  by_cases hk : k<i
  · exact h _ (by omega)
  have hg := circuit_live hc (k-i)
  rwa [←climb_add,show i+(k-i)=k by omega] at hg

theorem productive_iff : Productive B l ↔ Prefix B l (deadline B) := by
  refine ⟨fun h => h.prefix _,?_⟩
  intro h
  obtain ⟨_,_,_,hi,hj,he⟩ := h.collision
  exact productive_of_repeat (fun k hk => h k (by omega)) hi he

theorem Productive.survives (h : Productive B l) : Survives B l := by
  obtain ⟨i,j,_,hi,_,he⟩ := (h.prefix (deadline B)).collision
  have hc := segment_circuit (fun k _ => h k) hi he
  have hg : Survives B (climb B l i) := (circuit_survives hc (Nat.zero_le _)).2
  exact (live_chain (h.prefix i)).survives hg

theorem Productive.cycle (h : Productive B l) :
    ∃ i p v P, depth B≤i ∧ 0<p ∧ i+p≤deadline B ∧
      Code.find B (climb B l i) p=some (v,P) := by
  obtain ⟨i,j,hd,hi,hj,he⟩ := (h.prefix (deadline B)).collision
  have hc := segment_circuit (fun k _ => h k) hi he
  rw [←Code.find_eq] at hc
  exact ⟨i,j-i,_,_,hd,by omega,by omega,hc⟩

#print axioms segment_circuit
#print axioms productive_of_repeat
#print axioms productive_iff
#print axioms Productive.survives
#print axioms Productive.cycle

end LangtonsAnt.FreshPieces.Fold
