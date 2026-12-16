import BrailBow

/-!
# A deadline for any upper contact west of the pivot

Working back from the certified lower position at 22,
the y-speed bound allows at most sixteen earlier updates.
The record's parity removes the fractional slack.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem clock (a : Launch s) (w : weight (run s i).pos=0) : i%2=0 := by
  have h := Wake.chess s i
  have m : s.pos=(0,0) := a.lamps.zero.atP
  rw [w,m,show weight (0,0)=0 by rfl] at h
  omega

theorem Bow.deadline (a : Bow s x) (b : i<24) (w : weight (run s i).pos=0)
    (h : (run s i).pos.1≤x-2) : i≤16 ∧ 2*x+i≤2*(run s i).pos.1+20 := by
  by_cases m : i=23
  · rw [m,Spar.prior (i:=23) a.pin] at w
    unfold weight at w;omega
  have k := Mast.fall (run s i) (22-i)
  rw [←run_add,show i+(22-i)=22 by omega,a.low] at k
  have c := clock a.toLaunch w
  have u : 0≤tax (run s 22).dir := by unfold tax;split <;> omega
  have v : tax (run s i).dir≤1 := by unfold tax;split <;> omega
  simp only at k
  unfold weight at w;omega


#print axioms clock
#print axioms Bow.deadline
end LangtonsAnt.Pigment.Brail
