import DavitRemote

/-!
# The horizontal westward budget

A pivot's credit at index 16 lies too far east to support the
three-column detour required at index 19. No assumptions on
the colors of intervening cells are necessary.
-/
namespace LangtonsAnt.Pigment.Davit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem drift (s : State) (j : Nat) :
    -2*(run s j).pos.1-tax (run s j).dir≤ -2*s.pos.1-tax s.dir+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←move_into s j,←turn_into s j]
    cases d : (run s j).dir <;> rw [d] at ih <;> cases readColor s j <;>
      simp only [move,turn,Direction.right,Direction.left,tax,Direction.horizontal,
        Bool.false_eq_true,↓reduceIte] at ih ⊢ <;> omega

theorem cost (m : (run s 19).pos=(x-3,-x))
    (h : (run s 16).pos=(x,-x)) : False := by
  have b := drift (run s 16) 3
  rw [←run_add,show 16+3=19 by rfl,h,m] at b
  have w : tax (run s 19).dir≤1 := by unfold tax;split <;> omega
  have c : 0≤tax (run s 16).dir := by unfold tax;split <;> omega
  simp only at b;omega

#print axioms drift
#print axioms cost
end LangtonsAnt.Pigment.Davit
