import BrailShort
import BrailAlong

/-!
# All upper sites before the closing pivot

The two labels may coincide: an origin pivot gives the
singleton {1}. Earlier contacts are classified without any
assumption on a subsequent record.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem only (z : Span f r t (n+3) o p) (l : n+3=t+26)
    (a : Bow (viewed f.toState t r o) x) (b : i<n+1)
    (h : (run (normalize r p f.toState) i).pos=A y) : y=1 ∨ y=x+1 := by
  have g := beginning z h
  have m := Davit.exit z l a.toDock
  have w : (run (viewed f.toState t r o) (i-t)).pos=(x+1-y,y-x-1) := by
    rw [localize m h (by omega : i=t+(i-t))]
    apply Prod.ext <;> simp only [addPoint,A] <;> omega
  by_cases b₁ : i-t≤16
  · have f₁ := z.first.site.arrival (by have u := z.first.high;omega)
    have k : (viewed f.toState t r o).board (-3,3)=false :=
      Yard.white f₁ (by decide)
    have c := short a k b₁ (by rw [w];unfold weight;omega)
    rw [w] at c
    simp only at c;omega
  rcases beyond a (by omega) (by omega) w (strong z l b h) with d|⟨j,rfl⟩
  · exact .inl d
  rw [j] at w
  exact False.elim (reject z l a (by rw [w];apply Prod.ext <;> simp only <;> omega))

theorem hits (z : Span f r t (n+3) o p) (l : n+3=t+26)
    (a : Bow (viewed f.toState t r o) x) (y : Int) :
    0<upperHits (normalize r p f.toState) n y ↔ y=1 ∨ y=x+1 := by
  constructor
  · intro h
    obtain ⟨i,b,g⟩ := positive.mp h
    exact only z l a b g
  rintro (rfl|rfl)
  · obtain ⟨j,m,e⟩ := fresh z.last z.high.high
    have w : j=n := by omega
    subst j;rw [upperHits,e.fixed];decide
  refine positive.mpr ⟨t,by omega,?_⟩
  rw [←here,z.first.site.endAt,Davit.exit z l a.toDock]
  have c : (0,0)=addPoint (x+1,1-x) (A (x+1)) := by
    apply Prod.ext <;> simp only [addPoint,A] <;> omega
  exact (Inlet.zero r o).symm.trans (chain r o c)

#print axioms only
#print axioms hits
end LangtonsAnt.Pigment.Brail
