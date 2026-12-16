import DavitFirst

/-!
# The target's Q₂ can occur in only four slots

All visits are congruent to the visit at index 23 modulo four.
The only possible pre-start visit is one update before the source
record, and this requires x=0. The source's own index 3 repeats
that site, index 7 is too low, and indices 11 and 15 too far west.
-/
namespace LangtonsAnt.Pigment.Davit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem slot (z : Span f r t (n+3) o p) (l : n+3=t+26)
    (w : Dock (viewed f.toState t r o) x) (e : Fresh (normalize r p f.toState) n)
    (b : i<n+3) (h : (run (normalize r p f.toState) i).pos=Q 2) :
    ((i=t-1 ∨ i=t+3) ∧ x=0) ∨ ((i=t+11 ∨ i=t+15) ∧ x≠0) ∨ i=t+19 ∨ i=t+23 := by
  have g : (run (normalize r p f.toState) n).pos=Q 2 := e.back_three.1
  have c := Mast.equal (h.trans g.symm)
  have m := exit z l w
  by_cases d : i<t
  · have v := prior z m d h
    exact .inl ⟨.inl v.1,v.2⟩
  rcases clocks l b c d with y|y|y|y|y|y
  · have v := localize m h y
    rw [w.lamps.turns.2.2.1.atP] at v
    simp only [addPoint,Q,Prod.mk.injEq] at v
    exact .inl ⟨.inr y,by omega⟩
  · have v := w.toLaunch.seven
    rw [localize m h y] at v
    simp only [addPoint,Q,weight] at v
    exact False.elim (by omega)
  · have v := w.toLaunch.eleven
    rw [localize m h y] at v
    simp only [addPoint,Q] at v
    exact .inr (.inl ⟨.inl y,by omega⟩)
  · have v := w.toLaunch.fifteen
    rw [localize m h y] at v
    simp only [addPoint,Q] at v
    exact .inr (.inl ⟨.inr y,by omega⟩)
  · exact .inr (.inr (.inl y))
  exact .inr (.inr (.inr y))

#print axioms slot
end LangtonsAnt.Pigment.Davit
