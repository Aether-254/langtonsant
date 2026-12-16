import JibBend

/-!
# The long bend would need to close through two whites

On the q₂=3, q₃=2 sweep the first possible repeated
pivot at index 24 is the origin. A saturated return from
the western corner cannot negotiate the two white cells.
-/
namespace LangtonsAnt.Pigment.Davit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem tight (a : Pin s 16 (-4,0) .west) (l : 16≤i) (m : i≤21) :
    (run s i).pos.1≤ -2 := by
  have v := Wake.travel (run s 16) (i-16)
  rw [←run_add,show 16+(i-16)=i by omega,a.atP,a.face,show tax .west=1 by rfl] at v
  have h : tax (run s i).dir≤1 := by unfold tax;split <;> omega
  simp only at v;omega

theorem whites (a : Pin s 16 (-4,0) .west)
    (b : (run s 16).board (-1,0)=false)
    (c : (run s 16).board (-1,-1)=false)
    (h : Pin s 24 (0,0) .east) : False := by
  have p : (run s 23).pos=(-1,0) := Spar.prior (i:=23) h
  have v : (run s 23).board (-1,0)=false := by
    refine (Spar.carry (k:=16) (by decide) p ?_).trans b
    intro j l m x
    have w := tight a l (by omega)
    rw [x] at w;exact absurd w (by decide)
  have q : (run s 22).pos=(-1,-1) := (Spar.lower (i:=22) h v).1
  have w : (run s 22).board (-1,-1)=false := by
    refine (Spar.carry (k:=16) (by decide) q ?_).trans c
    intro j l m x
    have w := tight a l (by omega)
    rw [x] at w;exact absurd w (by decide)
  have t := tight (i:=21) a (by decide) (by decide)
  exact Spar.noWhite (i:=21) h (by omega) v w

#print axioms tight
#print axioms whites
end LangtonsAnt.Pigment.Davit
