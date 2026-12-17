import GaffBay
import DavitDrift
import ReeveChord

/-!
# The first elevated contact forces the old black corner

The west predecessor of the elevated cell is too remote
to come from the white branch. The black branch excludes
an intervening touch at index 25.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem Panel.dark20 (a : Panel s) (x : Pin s 28 (-4,2) .east) :
    (run s 20).board (-4,0)=true := by
  cases g : (run s 20).board (-4,0) with
  | true => rfl
  | false =>
    have b := Davit.drift (run s 24) 3
    rw [←run_add,show 24+3=27 by rfl,Reeve.far a.frame g,Spar.prior (i:=27) x] at b
    have h := Boom.bit (run s 24).dir
    have y := Boom.bit (run s 27).dir
    simp only at b;omega


#print axioms Panel.dark20
end LangtonsAnt.Pigment.Gaff
