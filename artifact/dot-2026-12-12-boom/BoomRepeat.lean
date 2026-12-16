import BoomBack
import SparMiddle

/-!
# A four-update loop cannot repeat a prescribed east approach

An east arrival from a north predecessor consumes its white.
If the arrival site is white as well, the immediate descent
cannot bring the next predecessor in from the required south
four updates later.
-/
namespace LangtonsAnt.Pigment.Boom
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem noFour (a : Pin s (i+2) (x,y) .east)
    (w : (run s (i+2)).board (x,y)=false)
    (l : (run s i).pos≠(x-1,y+1)) (z : Pin s (i+6) (x,y) .east) : False := by
  obtain ⟨b,d⟩ := rise a l
  have p : Pin s (i+1) (x-1,y) .north := ⟨Spar.prior a,d⟩
  have v : (run s (i+5)).board (x-1,y)=true := by
    refine (Spar.carry (k:=i+2) (by omega) (Spar.prior z) ?_).trans (p.toggle b)
    intro j h m;omega
  have h := (Spar.upper (i:=i+4) z v).1
  have g : Pin s (i+3) (x,y-1) .south := a.next w
  have m := Tern.climb (run s (i+3)) 1
  rw [←run_add,show i+3+1=i+4 by rfl,h,g.atP,g.face,show tax .south=0 by rfl] at m
  have q : 0≤tax (run s (i+4)).dir := by unfold tax;split <;> omega
  simp only at m
  omega

theorem forbid (z : Pin s (i+6) (x,y) .east)
    (b : (run s (i+6)).board (x,y)=true)
    (a : k≤i+2) (c : i<k+2) (w : (run s k).board (x,y)=false)
    (t : tax (run s (i+2)).dir=1) (r : (run s (i+1)).pos≠(x+1,y))
    (l : (run s i).pos≠(x-1,y+1)) : False := by
  by_cases h : (run s (i+2)).pos=(x,y)
  · have y₁ : (run s (i+2)).board (x,y)=false := by
      refine (Spar.carry a h ?_).trans w
      intro j d e;omega
    exact noFour (horizontal h t r) y₁ l z
  have v : (run s (i+6)).board (x,y)=false := by
    refine (Spar.carry (k:=k) (by omega) z.atP ?_).trans w
    intro j d e m
    have x₁ := Mast.equal (m.trans z.atP.symm)
    exact h (by rw [←show j=i+2 by omega];exact m)
  exact Bool.noConfusion (v.symm.trans b)

#print axioms noFour
#print axioms forbid
end LangtonsAnt.Pigment.Boom
