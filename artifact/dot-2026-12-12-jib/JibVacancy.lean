import JibHits

/-!
# The exact SILL distinction and common launch receipt

Almost identical successor data hold in both cases. The
presence of A₀, rather than just the duration, decides SILL.
-/
namespace LangtonsAnt.Pigment.Jib
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem hits (z : Span f r t (n+3) o p) (l : n+3=t+24) (x : Int) :
    0<upperHits (normalize r p f.toState) n x ↔
      x=1 ∨ (x=0 ∧ profile f.toState t r o 2=3) ∨
        (x= -2 ∧ profile f.toState t r o 2=2) := by
  obtain ⟨m,b,e⟩ := fresh z.last z.high.high
  have y : m=n := by omega
  subst m
  rcases fork z l with ⟨a,g⟩|⟨a,_,g⟩ <;> rw [g.hits z l e] <;> omega

theorem vacancy (z : Span f r t u o p) (l : u=t+24) :
    Sill.Vacant f.toState u r p ↔ profile f.toState t r o 2=2 := by
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  rw [←space_iff,Space]
  have c := hits z l 0
  have d := hits z l 3
  constructor
  · intro h
    have v := h.1
    rcases fork z l with ⟨a,_⟩|⟨a,_⟩ <;> omega
  intro h
  refine ⟨by omega,by omega,?_⟩
  intro j b
  have w := hits z l j
  omega

theorem footprint (z : Span f r t u o p) (l : u=t+24) :
    Ready f.toState u r p ∧ (∀ x, 3≤x → profile f.toState u r p x=0) := by
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  rw [Ready,normalized]
  have c (x : Int) (b : 2≤x) : upperHits (normalize r p f.toState) n x=0 := by
    have y := hits z l x;omega
  refine ⟨e.three.mpr (c 2 (by decide)),?_⟩
  intro i b
  exact (e.hole (by omega : i≠2)).mpr ⟨c i (by omega),c (i-1) (by omega)⟩

theorem all (z : Span f r t u o p) (l : u≤t+24) :
    Ready f.toState u r p ∧ (∀ x, 3≤x → profile f.toState u r p x=0) := by
  by_cases h : u=t+24
  · exact footprint z h
  exact ⟨(Mast.frontier z (by omega)).1,(Mast.frontier z (by omega)).2.1⟩

#print axioms hits
#print axioms vacancy
#print axioms footprint
#print axioms all
end LangtonsAnt.Pigment.Jib
