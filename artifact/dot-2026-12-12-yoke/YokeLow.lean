import YokeBend

/-!
# The upper perch cannot be reached at step 28

At 23 the approach site (−3,2) is too high. The return clock
therefore preserves its black color until the postulated step 27.
That color would require arriving from above, which is too high
at step 26 as well.
-/
namespace LangtonsAnt.Pigment.Yoke
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem Drops.limit (d : Drops s) (l : 23≤i) :
    2*(run s i).pos.2+23≤i := by
  have h : 0≤tax (run s i).dir := by unfold tax;split <;> omega
  rcases d with p|p
  · have v := Tern.climb (run s 21) (i-21)
    rw [←run_add,show 21+(i-21)=i by omega,p.atP,p.face,show tax .south=0 by rfl] at v
    simp only at v;omega
  have v := Tern.climb (run s 23) (i-23)
  rw [←run_add,show 23+(i-23)=i by omega,p.atP,p.face,show tax .south=0 by rfl] at v
  simp only at v;omega

theorem outer (a : Spar.Chart s) (d : Drops s) (x : Pin s 28 (-2,2) .east) : False := by
  have p : (run s 27).pos=(-3,2) := Spar.prior (i:=27) x
  have w : (run s 27).board (-3,2)=true := by
    refine (Spar.carry (k:=20) (by decide) p ?_).trans a.c
    intro i l m h
    have e := Mast.equal (h.trans p.symm)
    have v := d.limit (i:=i) (by omega)
    rw [h] at v;simp only at v;omega
  have y : (run s 26).pos=(-3,3) := (Spar.upper (i:=26) x w).1
  have v := d.limit (i:=26) (by decide)
  rw [y] at v
  exact absurd v (by decide)

#print axioms Drops.limit
#print axioms outer
end LangtonsAnt.Pigment.Yoke
