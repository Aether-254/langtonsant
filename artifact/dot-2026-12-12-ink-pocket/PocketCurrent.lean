import SlabUniform

/-!
# Integrating side leakage

The current on a vertical edge is propagated to the far edge of the
pocket. The error along a side is a sum of visit counts on a single
neighboring column, not its length times a maximum.
-/

namespace LangtonsAnt.Mouth.Pocket
open DiagonalStrip (visitTimes)
open AxialCurrent (port port_axes port_adjacent row_step)
noncomputable section

variable {X Y : Int} {s : State} {n W H K L : Nat}

def current (s : State) (x y : Int) (n : Nat) :=
  port (rotateState .east s) (y,-x) .west n

private theorem turn (s : State) (x y : Int) (n : Nat) :
    (visitTimes (rotateState .east s) (y,-x) n).length =
      (visitTimes s (x,y) n).length := by
  unfold visitTimes
  congr 2
  funext i
  rw [rotate_run]
  simp [rotateState,rotatePoint,Prod.ext_iff,And.comm]

theorem current_le (s : State) (x y : Int) (n : Nat) :
    current s x y n ≤ (visitTimes s (x,y) n).length := by
  have h := (port_axes (rotateState .east s) (y,-x) n).1
  rw [turn] at h
  unfold current
  omega

theorem incidence (s : State) (x y : Int) (n : Nat) :
    (visitTimes s (x,y) n).length ≤ current s x y n + current s x (y+1) n + 2 := by
  have h := (port_axes (rotateState .east s) (y,-x) n).1
  rw [turn] at h
  have he := port_adjacent (rotateState .east s) (y,-x) .east n
  simp only [move,AxialCurrent.opp] at he
  unfold current
  omega

theorem one (s : State) (x y : Int) (n : Nat) :
    current s x y n ≤ current s x (y+1) n +
      2 * (visitTimes s (x-1,y) n).length + 7 := by
  have h := row_step (rotateState .east s) (y,-x) n
  rw [show move (y,-x) .north = (y,-(x-1)) by simp [move]; omega,turn] at h
  exact h

theorem integrated (s : State) (x y : Int) (n r : Nat) :
    current s x y n ≤ current s x (y+r) n +
      2*tally (column (x-1) y r) s n + 7*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have := one s x (y+r) n
    rw [Local.column_succ,show y+↑(r+1)=y+r+1 by omega]
    omega

theorem side_edge (hK : spill X Y W H s n ≤ K) {x y : Int}
    (hx : x<X+L+1) (hy : Y≤y) (ht : y≤Y+H) :
    current s x y n ≤ 3*K+2*tally (shelf X Y L H) s n+7*H := by
  let r := (Y+H-y).toNat
  have hr : y+r=Y+H ∧ r≤H := by dsimp [r]; omega
  have hu := integrated s x y n r
  rw [hr.1] at hu
  have he := current_le s x (Y+H) n
  have hh := miss_visits (X:=X) (Y:=Y) (W:=W) (H:=H)
    (p:=(x,Y+H)) (by simp only [miss]; omega) s n
  have hq : tally (column (x-1) y r) s n ≤
      spill X Y W H s n + tally (shelf X Y L H) s n :=
    tally_le (by intro p; unfold column miss shelf; omega) s n
  omega

theorem point (hK : spill X Y W H s n ≤ K) {x y : Int}
    (hx : x<X+L+1) (hy : Y≤y) (ht : y<Y+H) :
    (visitTimes s (x,y) n).length ≤
      6*K+14*H+2 + 4*tally (shelf X Y L H) s n := by
  have := side_edge hK hx hy (by omega)
  have := side_edge hK hx (y:=y+1) (by omega) (by omega)
  have := incidence s x y n
  omega

theorem line (hK : spill X Y W H s n ≤ K) (L : Nat) {r : Nat} (hr : r≤H) :
    tally (column (X+L) Y r) s n ≤ r*(6*K+14*H+2 + 4*tally (shelf X Y L H) s n) := by
  induction r with
  | zero =>
    rw [tally_empty (f:=column (X+L) Y 0) (by intro p; unfold column; omega)]
    omega
  | succ r ih =>
    have := ih (by omega)
    have := point hK (L:=L) (x:=X+L) (y:=Y+r) (by omega) (by omega) (by omega)
    rw [Local.column_succ,Nat.succ_mul]
    omega

theorem series (hK : spill X Y W H s n ≤ K) (L : Nat) :
    4*tally (shelf X Y L H) s n + (6*K+14*H+2) ≤
      (6*K+14*H+2)*(4*H+1)^L := by
  let B := 6*K+14*H+2
  induction L with
  | zero =>
    rw [tally_empty (f:=shelf X Y 0 H) (by intro p; unfold shelf; omega)]
    simp
  | succ L ih =>
    have hc := line hK L (Nat.le_refl _)
    have hs := tally_le (f:=shelf X Y (L+1) H) (g:=shelf X Y L H)
      (h:=column (X+L) Y H) (by intro p; unfold shelf column; omega) s n
    rw [Nat.add_comm (6*K+14*H+2)] at hc
    have hm := Nat.mul_le_mul_left H ih
    rw [Nat.pow_succ,←Nat.mul_assoc B, Nat.mul_comm (B*(4*H+1)^L),
      Nat.add_mul,Nat.one_mul,Nat.mul_assoc 4 H]
    unfold B
    omega

end
end LangtonsAnt.Mouth.Pocket
