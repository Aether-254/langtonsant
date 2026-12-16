import BrailHits

/-!
# Exact upper supports paired with displacements

The label x is the local pivot's horizontal coordinate.
Only three shifts survive, with no witnesses asserted. Each
case satisfies SILL vacancy and gives all higher q's zero.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem shelf (z : Span f r t (n+3) o p) (l : n+3=t+26) :
    ∃ x : Int, (x=0 ∨ x= -2 ∨ x= -4) ∧ p=place r o (x+1,1-x) ∧
      ∀ y, 0<upperHits (normalize r p f.toState) n y ↔ y=1 ∨ y=x+1 := by
  obtain ⟨x,w⟩ := dock z l
  exact ⟨x,range w,Davit.exit z l w,hits z l (bow z l w)⟩

theorem footprint (z : Span f r t u o p) (l : u=t+26) :
    Ready f.toState u r p ∧ (∀ y, 3≤y → profile f.toState u r p y=0) ∧
      Sill.Vacant f.toState u r p := by
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  obtain ⟨x,b,_,h⟩ := shelf z l
  have clean (y : Int) (v : 2≤y) : upperHits (normalize r p f.toState) n y=0 := by
    have g := h y;omega
  refine ⟨outgoing z l,?_,?_⟩
  · intro y v
    rw [normalized]
    exact (e.hole (by omega : y≠2)).mpr ⟨clean y (by omega),clean (y-1) (by omega)⟩
  rw [←space_iff]
  have g := h 0
  exact ⟨by omega,clean 3 (by decide),fun j u => clean j (by omega)⟩

theorem cofinal (h : ∀ K : Nat, ∃ r t u o p, (K:Int)<Bight.level r o ∧
    Span f r t u o p ∧ u=t+26) : Quay.Direct f 2 := by
  apply Sill.Frequent.direct
  intro K
  obtain ⟨r,t,u,o,p,b,z,l⟩ := h K
  have y := z.rise
  exact ⟨u,r,p,by omega,z.last,.inr (footprint z l).2.2⟩

#print axioms shelf
#print axioms footprint
#print axioms cofinal
end LangtonsAnt.Pigment.Brail
