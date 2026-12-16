import BrailPeak
import BrailSpur

/-!
# No late ridge before an origin pivot

The 14-step alternative would have touched height zero too
soon. The true lower approach must therefore reverse to a west
entry four updates later, duplicating the northern departure.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem late (a : Bow s 0) (b : s.board (-3,3)=false)
    (h : (run s 16).pos=(-2,2)) : False := by
  have g := spur a h
  have x : (run s 15).board (-3,2)=false := by
    apply Bool.eq_false_iff.mpr
    intro y
    have z : (run s 14).pos=(-3,3) := (Spar.upper (i:=14) g.visit y).1
    exact peak a.toDock b (by rw [z];rfl)
  obtain ⟨p,d⟩ := Spar.lower (i:=14) g.visit x
  have y : (run s 14).pos=(-3,1) := p
  have u : Pin s 14 (-3,1) .east :=
    ⟨y,Mast.from_left (move_into s 13) (by
      rw [show 13+1=14 by rfl,y]
      have w := g.away;simp only;omega)⟩
  exact a.clash u d g.here (.inr ⟨rfl,rfl⟩)

#print axioms late
end LangtonsAnt.Pigment.Brail
