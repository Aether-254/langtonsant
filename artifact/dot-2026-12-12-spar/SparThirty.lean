import SparReceipt

/-!
# Every gap below 24 forces at least 30 next

The only pivot compatible with a gap of 28 is the central
perch. Its white approach is impossible: the previous sweep
left the site black and no intervening update can consume it.
-/
namespace LangtonsAnt.Pigment.Spar
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem thirty (z : Span f r t u o p) (l : u<t+24) (w : Span f r u v p q) :
    u+30≤v := by
  have e := Mast.next z l w
  have r₁ := Mast.parity w
  apply Nat.le_of_not_gt
  intro c
  let s := viewed f.toState u r p
  have a := receipt z l
  have b : v=u+26+2 := by omega
  have x : Pin s 26 (-1,1) .east :=
    (anchor w b).1.center a.trace (by decide) (by decide)
  have y : (run s 25).board (-2,1)=false :=
    middle (i:=24) w b (by decide) a.early x.atP
  have h : (run s 25).pos=(-2,1) := prior (i:=25) x
  have g : (run s 25).board (-2,1)=(run s 20).board (-2,1) := by
    apply carry (by decide) h
    intro i d m k
    have v := Wake.travel (run s 20) (i-20)
    have f : tax (run s i).dir≤1 := by unfold tax;split <;> omega
    have z₁ : Pin s 20 (-4,0) .west := a.start
    rw [←run_add,show 20+(i-20)=i by omega,k,z₁.atP,z₁.face,show tax .west=1 by rfl] at v
    simp only at v
    omega
  exact Bool.noConfusion (y.symm.trans (g.trans a.center))

#print axioms thirty
end LangtonsAnt.Pigment.Spar
