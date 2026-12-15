import BasinWingAxes

/-!
# The net-displacement endpoint correction also works per projection

If the two marked times are the original endpoints, only one wing
is needed. The starting position pays one actual query for positive
distance, independent of the projected dark charges.
-/
namespace LangtonsAnt.Basin.Wing
open Tier Spray

variable {s : State} {N R a b : Nat} {L D : List Point} {xs ys : List Int}

theorem Charge.net (h : Charge R) (hL : Covers s N L) (hD : Shade s N D) :
    total ((run s N).pos.1-s.pos.1).toNat R≤L.length+(7+R*9)*D.length := by
  by_cases he : (run s N).pos.1≤s.pos.1
  · simp [show ((run s N).pos.1-s.pos.1).toNat=0 by omega,total]
  have hn : 0<N := by
    by_cases hn : N=0
    · rw [hn,run_zero] at he;omega
    · omega
  have h₁ : 1≤bill L s.pos.1 := by
    apply at_least _ [s.pos.2] (by simp)
    intro y hy; rw [List.mem_singleton.mp hy]
    exact hL 0 hn
  have h₂ := partition_four L (Z:=(run s N).pos.1) (show s.pos.1-1<s.pos.1 by omega)
  have h₃ := Nat.mul_le_mul_left (7+R*9) (show (right D s.pos.1).length≤D.length from
    List.length_filter_le _ _)
  have h₄ := h hL hD
  unfold wing at h₄
  unfold total
  omega

theorem Charge.net_columns (h : Charge R) (hL : Covers s N L) (hD : Columns s N xs) :
    total ((run s N).pos.1-s.pos.1).natAbs R≤L.length+(7+R*9)*xs.length := by
  let D := xs.map fun x => (x,(0:Int))
  have hd : Shade s N D :=
    fun k hk hc => ⟨_,List.mem_map.mpr ⟨_,hD k hk hc,rfl⟩,rfl⟩
  have he : xs.length=D.length := by simp [D]
  rw [he]
  by_cases hm : s.pos.1≤(run s N).pos.1
  · rw [show ((run s N).pos.1-s.pos.1).natAbs=((run s N).pos.1-s.pos.1).toNat by omega]
    exact h.net hL hd
  have hh := h.net (turn_cover hL) (turn_drawn hd)
  rw [rotate_run,turnList,turnList,List.length_map,List.length_map] at hh
  simp only [rotateState,rotatePoint] at hh
  rw [show ((run s N).pos.1-s.pos.1).natAbs=(-(run s N).pos.1 - -s.pos.1).toNat by omega]
  exact hh

theorem Charge.net_rows (h : Charge R) (hL : Covers s N L) (hD : Rows s N ys) :
    total ((run s N).pos.2-s.pos.2).natAbs R≤L.length+(7+R*9)*ys.length := by
  have hd : Columns (rotateState .east s) N ys := by
    intro k hk hc
    rw [rotate_run] at hc ⊢
    simp only [rotateState,rotatePoint_inverse] at hc
    exact hD k hk hc
  have hh := h.net_columns (orient_cover .east hL) hd
  rw [rotate_run,List.length_map] at hh
  exact hh

end LangtonsAnt.Basin.Wing
