import GaffRelay
import BoomPair

/-!
# Conditional transfer at the upper closing pivot

The late contact at 38 sets the next q₂ to two. Only after
this count is known do we assert the four extra launch bits
in WAKE's Lamps record.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem quiet (w : Span f r u v p q) (d : v=u+42) : Quiet (viewed f.toState u r p) :=
  fun _ l => Boom.underLevel w (by omega)

theorem high (w : Span f r u v p q) (d : v=u+42) (a : Moor (viewed f.toState u r p)) :
    q=place r p (-1,3) ∧ profile f.toState v r q 2=2 := by
  have x := (Spar.anchor (j:=40) w (by omega)).2
  have b : place r (place r p (-1,3)) (-1,-1)=place r q (-1,-1) :=
    (chain r p (p:=(-2,2)) (v:=(-1,3)) (q:=(-1,-1)) rfl).symm.trans
      ((step_back a.endAt.atP).symm.trans x)
  have c : q=place r p (-1,3) := by
    simp only [place,addPoint,Prod.mk.injEq] at b
    apply Prod.ext <;> simp only [place,addPoint] <;> omega
  refine ⟨c,?_⟩
  obtain ⟨n,rfl,e⟩ := fresh w.last w.high.high
  rw [normalized]
  apply e.two.mpr
  refine ⟨u+38,by omega,(Inlet.here ..).mp ?_⟩
  rw [step_back a.d.atP,c]
  exact chain _ _ rfl

theorem upper (z : Span f r t u o p) (l : u=t+10) (w : Span f r u v p q)
    (d : v=u+42) (h : Pin (viewed f.toState u r p) 40 (-2,2) .east) :
    q=place r p (-1,3) ∧ profile f.toState v r q 2=2 ∧ Eight (viewed f.toState v r q) := by
  have a := panel z l
  have r₅ := rows z l
  have k := a.moor r₅ (a.bend r₅ (quiet w d) h)
  obtain ⟨c,b⟩ := high w d k
  exact ⟨c,b,transfer z l d c k⟩

#print axioms quiet
#print axioms high
#print axioms upper
end LangtonsAnt.Pigment.Gaff
