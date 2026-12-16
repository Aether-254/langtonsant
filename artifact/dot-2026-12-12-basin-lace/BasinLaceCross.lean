import BasinLaceFront

/-!
# Splitting at the start without recharging a projected dark site

For a pair straddling the start, the inner ledgers are disjoint.
The earlier marked column and the central column contribute at least
two additional queries apiece. The penalty is 2·33−4, not 2·33.
-/
namespace LangtonsAnt.Basin.Lace
open Wing Spray

variable {s : State} {N i j : Nat} {L D : List Point} {xs ys : List Int}

theorem Checked.straddle (h : Checked) (o : Oct.Checked) (hL : Covers s N L) (hD : Shade s N D)
    (hi : i<j) (hj : j≤N) (hw : (run s i).pos.1<s.pos.1) (he : s.pos.1<(run s j).pos.1) :
    side (s.pos.1-(run s i).pos.1).toNat+side ((run s j).pos.1-s.pos.1).toNat+4
      ≤ L.length+31*D.length := by
  have h₁ := h.western o hL hD (by omega : i≤N)
  have h₂ := h.eastern o hL hD hj
  have h₃ := (endpoint_pair hi hj (Int.ne_of_lt hw) (by omega)).charge hL (Nat.le_refl _)
  have h₄ := center_pair hi hj hw he hL
  have h₅ := partition_four L (Z:=(run s j).pos.1) hw
  have h₆ := Nat.mul_le_mul_left 31 (separate D s.pos.1)
  rw [Nat.mul_add] at h₆
  omega

theorem Checked.along (h : Checked) (o : Oct.Checked) (hL : Covers s N L) (hD : Shade s N D)
    (hi : i≤j) (hj : j≤N) :
    8*((run s j).pos.1-(run s i).pos.1).toNat≤L.length+31*D.length+62 := by
  by_cases he : (run s j).pos.1≤s.pos.1
  · have h₁ := h.western o hL hD (by omega : i≤N)
    have h₂ := side_price (s.pos.1-(run s i).pos.1).toNat
    have h₃ : (inner L (run s i).pos.1 s.pos.1).length≤L.length :=
      List.length_filter_le _ _
    have h₄ := Nat.mul_le_mul_left 31 (show (left D s.pos.1).length≤D.length from
      List.length_filter_le _ _)
    have h₅ := Nat.mul_le_mul_left 8 (show ((run s j).pos.1-(run s i).pos.1).toNat≤
      (s.pos.1-(run s i).pos.1).toNat by omega)
    omega
  by_cases hw : s.pos.1≤(run s i).pos.1
  · have h₁ := h.eastern o hL hD hj
    have h₂ := side_price ((run s j).pos.1-s.pos.1).toNat
    have h₃ : (inner L s.pos.1 (run s j).pos.1).length≤L.length :=
      List.length_filter_le _ _
    have h₄ := Nat.mul_le_mul_left 31 (show (right D s.pos.1).length≤D.length from
      List.length_filter_le _ _)
    have h₅ := Nat.mul_le_mul_left 8 (show ((run s j).pos.1-(run s i).pos.1).toNat≤
      ((run s j).pos.1-s.pos.1).toNat by omega)
    omega
  have h₁ := h.straddle o hL hD (show i<j by
    by_cases hh : i=j
    · rw [hh] at hw;omega
    · omega) hj (by omega) (by omega)
  have h₂ := side_price (s.pos.1-(run s i).pos.1).toNat
  have h₃ := side_price ((run s j).pos.1-s.pos.1).toNat
  rw [show ((run s j).pos.1-(run s i).pos.1).toNat=(s.pos.1-(run s i).pos.1).toNat+
    ((run s j).pos.1-s.pos.1).toNat by omega,Nat.mul_add]
  omega


theorem Checked.net (h : Checked) (o : Oct.Checked) (hL : Covers s N L) (hD : Shade s N D) :
    total ((run s N).pos.1-s.pos.1).toNat≤L.length+31*D.length := by
  by_cases he : (run s N).pos.1≤s.pos.1
  · simp [show ((run s N).pos.1-s.pos.1).toNat=0 by omega,total,side,work]
  have hn : 0<N := by
    by_cases hn : N=0
    · rw [hn,run_zero] at he;omega
    · omega
  have h₁ : 1≤bill L s.pos.1 := by
    apply at_least _ [s.pos.2] (by simp)
    intro y hy; rw [List.mem_singleton.mp hy]
    exact hL 0 hn
  have h₂ := partition_four L (Z:=(run s N).pos.1) (show s.pos.1-1<s.pos.1 by omega)
  have h₃ := Nat.mul_le_mul_left 31 (show (right D s.pos.1).length≤D.length from
    List.length_filter_le _ _)
  have h₄ := h.excursion o hL hD
  unfold side work at h₄
  unfold total side work
  omega

theorem Checked.net_columns (h : Checked) (o : Oct.Checked) (hL : Covers s N L) (hD : Columns s N xs) :
    total ((run s N).pos.1-s.pos.1).natAbs≤L.length+31*xs.length := by
  let D := xs.map fun x => (x,(0:Int))
  have hd : Shade s N D :=
    fun k hk hc => ⟨_,List.mem_map.mpr ⟨_,hD k hk hc,rfl⟩,rfl⟩
  have he : xs.length=D.length := by simp [D]
  rw [he]
  by_cases hm : s.pos.1≤(run s N).pos.1
  · rw [show ((run s N).pos.1-s.pos.1).natAbs=((run s N).pos.1-s.pos.1).toNat by omega]
    exact h.net o hL hd
  have hh := h.net o (turn_cover hL) (turn_drawn hd)
  rw [rotate_run,turnList,turnList,List.length_map,List.length_map] at hh
  simp only [rotateState,rotatePoint] at hh
  rw [show ((run s N).pos.1-s.pos.1).natAbs=(-(run s N).pos.1 - -s.pos.1).toNat by omega]
  exact hh

theorem Checked.net_rows (h : Checked) (o : Oct.Checked) (hL : Covers s N L) (hD : Rows s N ys) :
    total ((run s N).pos.2-s.pos.2).natAbs≤L.length+31*ys.length := by
  have hd : Columns (rotateState .east s) N ys := by
    intro k hk hc
    rw [rotate_run] at hc ⊢
    simp only [rotateState,rotatePoint_inverse] at hc
    exact hD k hk hc
  have hh := h.net_columns o (orient_cover .east hL) hd
  rw [rotate_run,List.length_map] at hh
  exact hh


end LangtonsAnt.Basin.Lace
