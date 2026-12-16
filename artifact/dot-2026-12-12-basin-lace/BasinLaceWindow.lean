import BasinLaceCross

/-!
# All windows on arbitrary backgrounds

Poses i and j may be recorded in either order and may include the
terminal pose. The volume and initial-black projection count queries
at times 0 through N−1 only, on the axis selected by i and j.
-/
namespace LangtonsAnt.Basin.Lace
open Wing Spray Ripple.Fibre

variable {s : State} {N i j : Nat} {L D : List Point} {xs ys : List Int}

theorem Checked.horizontal (h : Checked) (o : Oct.Checked) (hL : Covers s N L) (hD : Shade s N D)
    (hi : i≤j) (hj : j≤N) :
    8*((run s j).pos.1-(run s i).pos.1).natAbs≤L.length+31*D.length+62 := by
  by_cases hm : (run s i).pos.1≤(run s j).pos.1
  · rw [show ((run s j).pos.1-(run s i).pos.1).natAbs=
      ((run s j).pos.1-(run s i).pos.1).toNat by omega]
    exact h.along o hL hD hi hj
  have hh := h.along o (turn_cover hL) (turn_drawn hD) hi hj
  rw [rotate_run,rotate_run,turnList,turnList,List.length_map,List.length_map] at hh
  simp only [rotateState,rotatePoint] at hh
  rw [show ((run s j).pos.1-(run s i).pos.1).natAbs=
    (-(run s j).pos.1 - -(run s i).pos.1).toNat by omega]
  exact hh

theorem Checked.columns (h : Checked) (o : Oct.Checked) (hL : Covers s N L) (hD : Columns s N xs)
    (hi : i≤N) (hj : j≤N) :
    8*((run s j).pos.1-(run s i).pos.1).natAbs≤L.length+31*xs.length+62 := by
  let D := xs.map fun x => (x,(0:Int))
  have hd : Shade s N D :=
    fun k hk hc => ⟨_,List.mem_map.mpr ⟨_,hD k hk hc,rfl⟩,rfl⟩
  have he : xs.length=D.length := by simp [D]
  rw [he]
  rcases Nat.le_total i j with hm|hm
  · exact h.horizontal o hL hd hm hj
  rw [show ((run s j).pos.1-(run s i).pos.1).natAbs=
    ((run s i).pos.1-(run s j).pos.1).natAbs by omega]
  exact h.horizontal o hL hd hm hi

theorem Checked.rows (h : Checked) (o : Oct.Checked) (hL : Covers s N L) (hD : Rows s N ys)
    (hi : i≤N) (hj : j≤N) :
    8*((run s j).pos.2-(run s i).pos.2).natAbs≤L.length+31*ys.length+62 := by
  have hd : Columns (rotateState .east s) N ys := by
    intro k hk hc
    rw [rotate_run] at hc ⊢
    simp only [rotateState,rotatePoint_inverse] at hc
    exact hD k hk hc
  have hh := h.columns o (orient_cover .east hL) hd hi hj
  rw [rotate_run,rotate_run,List.length_map] at hh
  exact hh

theorem Checked.diameter (h : Checked) (o : Oct.Checked) (hi : i≤N) (hj : j≤N) (s : State) :
    8*apart s i j≤volume s N+31*projected s N i j+62 := by
  rw [←reach_volume]
  unfold apart peak projected
  dsimp only [subPoint]
  split
  · rename_i hx
    rw [Nat.max_eq_left hx]
    exact h.columns o (all_points s N) (dark_columns s N) hi hj
  · rw [Nat.max_eq_right (by omega)]
    exact h.rows o (all_points s N) (dark_rows s N) hi hj

theorem Checked.travel (h : Checked) (o : Oct.Checked) (s : State) (N : Nat) :
    total (Spray.travel s N)≤volume s N+31*projected s N 0 N := by
  rw [←reach_volume]
  unfold Spray.travel peak projected
  dsimp only [subPoint,run_zero]
  split
  · rename_i hx
    rw [Nat.max_eq_left hx]
    exact h.net_columns o (all_points s N) (dark_columns s N)
  · rw [Nat.max_eq_right (by omega)]
    exact h.net_rows o (all_points s N) (dark_rows s N)

theorem Checked.sweep (h : Checked) (o : Oct.Checked) (s : State) (u : Nat) (hi : i≤N) (hj : j≤N) :
    8*peak (subPoint (run s (u+j)).pos (run s (u+i)).pos)≤
      volume (run s u) N+31*initiallyBlack (run s u) N+62 := by
  rw [run_add,run_add]
  have hh := h.diameter o hi hj (run s u)
  have hm := projected_le (run s u) N i j
  unfold apart at hh
  omega

theorem Checked.displacement (h : Checked) (o : Oct.Checked) (s : State) (N : Nat) :
    8*Spray.travel s N≤volume s N+31*projected s N 0 N+32 := by
  have hh := h.travel o s N
  have := total_price (Spray.travel s N)
  omega

theorem Checked.finite (h : Checked) (o : Oct.Checked) (s : State) (hf : FiniteSupport s.board) :
    ∃ M, ∀ (N i j : Nat), i≤N → j≤N → 8*apart s i j≤volume s N+M := by
  obtain ⟨M,hm⟩ := finite_cost s hf
  refine ⟨31*M+62,?_⟩
  intro N i j hi hj
  have hh := h.diameter o hi hj s
  have := projected_le s N i j
  have := hm N
  omega

end LangtonsAnt.Basin.Lace
