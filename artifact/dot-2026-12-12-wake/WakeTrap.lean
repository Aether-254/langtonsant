import WakeFast

/-!
# Reuse of a specific, already occupied pivot

If u≤t+21, the required earlier pivot visit has local index below
14. A bound on all possible coordinates of such visits can therefore
preclude a specific later return, even if the trajectory has touched
height H in the meantime.
-/
namespace LangtonsAnt.Pigment.Wake
open Inlet Sluice Tack
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r : Direction} {o p q : Point}
  {j k t u : Nat}

def Floor (s : State) (x : Int) :=
  ∀ i<14, 0≤weight (run s i).pos → x≤(run s i).pos.1

theorem Below.floor (z : Four s) (d : Below s 14) : Floor s 0 := by
  intro i x h
  by_cases c : i=0
  · rw [c,z.zero.atP];decide
  have b := d i (by omega) x
  omega

theorem trap (z : Span f r t u o p) (x : Pin (viewed f.toState t r o) k q .west)
    (b : Yard.Delay (viewed f.toState t r o) (k+2)) {m : Int}
    (d : Floor (viewed f.toState t r o) m) (c : 2*q.1+20≤2*m+k) :
    t+22≤u := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨i,v,w,y,h⟩ := credit z
  have g := Yard.wait_for z b
  have e := Inlet.offset r o f.toState i
  have a : (run (normalize r o f.toState) i).pos=(run (normalize r o f.toState) (u-2)).pos :=
    Buoy.place_inj ((Inlet.position r o f.toState i).symm.trans
      (h.trans (Inlet.position r o f.toState (u-2))))
  have lo := d (i-t) (by omega)
  rw [viewed,←run_add,show t+(i-t)=i by omega] at lo
  have m₁ := lo (by omega)
  rw [a] at m₁
  have high := travel (run (viewed f.toState t r o) k) (u-2-(t+k))
  rw [x.atP,x.face,show tax .west=1 by rfl,viewed,←run_add,←run_add,
    show t+(k+(u-2-(t+k)))=u-2 by omega] at high
  have m₂ : tax (run (normalize r o f.toState) (u-2)).dir≤1 := by
    unfold tax;split <;> omega
  omega

#print axioms Below.floor
#print axioms trap
end LangtonsAnt.Pigment.Wake
