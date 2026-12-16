import DavitDock

/-!
# First possible access to the next Q₂

Before the starting alignment only its own vertical predecessor
on level H−1 can have been visited.
-/
namespace LangtonsAnt.Pigment.Davit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem prior (z : Span f r t u o p) (m : p=place r o (x+1,1-x))
    (d : i<t) (h : (run (normalize r p f.toState) i).pos=Q 2) :
    i=t-1 ∧ x=0 := by
  have y := z.first.site.arrival (by have v := z.first.high;omega)
  have a := project m h
  by_cases u : i+1<t
  · have k := y.one u
    rw [a] at k
    simp only [addPoint,weight,Q] at k
    omega
  obtain ⟨j,v,rh⟩ := z.first.site.last
  have v₁ := (here ..).mp rh
  rw [show i=j by omega,v₁] at a
  simp only [addPoint,Q,Prod.mk.injEq] at a
  omega

theorem clocks (l : n+3=t+26) (b : i<n+3) (c : i%4=n%4) (d : ¬i<t) :
    i=t+3 ∨ i=t+7 ∨ i=t+11 ∨ i=t+15 ∨ i=t+19 ∨ i=t+23 := by
  omega

#print axioms prior
#print axioms clocks
end LangtonsAnt.Pigment.Davit
