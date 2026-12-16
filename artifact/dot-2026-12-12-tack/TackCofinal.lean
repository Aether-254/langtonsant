import TackTrain

/-!
# From arbitrarily high cheap blocks to arbitrary-distance edits

This step quantifies over record blocks upwards without bound. In
the converse obstruction one fixed threshold works for every finite
block and every rotation. A block of debt zero only needs Y to be
nondecreasing; X may move backward by any amount.
-/
namespace LangtonsAnt.Pigment.Tack
open Inlet Palette
set_option maxHeartbeats 800000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point}
  {t u d : Nat}

def Frequent (s : State) :=
  ∀ K : Nat, ∃ r t o u p d, (K:Int)<Bight.level r o ∧
    Train s r t o u p d ∧ X r o+4*(d:Int)+2≤X r p

theorem Frequent.witnesses (a : Frequent f.toState) : Inlet.Frequent f.toState := by
  intro K
  obtain ⟨r,t,o,u,p,d,b,h,x⟩ := a (K+2*radius f+3)
  obtain ⟨j,q,l,_,z,w⟩ := h.opening (by omega) x
  exact ⟨j,r,q,by omega,z,w⟩

theorem Frequent.direct (a : Frequent f.toState) : Quay.Direct f 2 :=
  a.witnesses.direct

def Upper (s : State) (K : Nat) :=
  ∀ r t o u p d, (K:Int)<Bight.level r o → Train s r t o u p d →
    energy s u r p≤energy s t r o+4*(d:Int) ∧ X r p≤X r o+4*(d:Int)+1

theorem failure (a : ¬Quay.Direct f 2) : ∃ K, Upper f.toState K := by
  obtain ⟨k,w⟩ := exclusion a
  refine ⟨k+2*radius f+3,?_⟩
  intro r t o u p d b h
  rcases h.dichotomy (by omega) with ⟨j,q,x,_,z,i,l,v⟩|e
  · have y := w j r q (by omega) z i (by omega) v
    omega
  have g := energy_bounds f.toState t r o
  have m := energy_bounds f.toState u r p
  exact ⟨e,by omega⟩

theorem Upper.zero {K : Nat} (a : Upper s K) (b : (K:Int)<Bight.level r o)
    (h : Train s r t o u p 0) :
    energy s u r p≤energy s t r o ∧ X r p≤X r o+1 := by
  have v := a r t o u p 0 b h
  omega

#print axioms Frequent.witnesses
#print axioms Frequent.direct
#print axioms failure
#print axioms Upper.zero
end LangtonsAnt.Pigment.Tack
