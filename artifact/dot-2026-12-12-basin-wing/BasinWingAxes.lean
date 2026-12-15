import BasinWingOrient

/-!
# Magnitudes on each selected axis

An initial black query can be charged to the representative of its
column. Rotation by a half turn preserves the column equivalence;
a quarter turn exchanges the two projections.
-/
namespace LangtonsAnt.Basin.Wing
open Tier Spray

def Columns (s : State) (N : Nat) (xs : List Int) :=
  ∀ i, i<N → s.board (run s i).pos=true → (run s i).pos.1∈xs

def Rows (s : State) (N : Nat) (ys : List Int) :=
  ∀ i, i<N → s.board (run s i).pos=true → (run s i).pos.2∈ys

variable {s : State} {N i j R a b : Nat} {L D : List Point} {xs ys : List Int}

theorem Charge.horizontal (h : Charge R) (hb : 4≤b)
    (price : ∀ d, a*d≤wing d R+b) (hL : Covers s N L) (hD : Shade s N D)
    (hi : i≤j) (hj : j≤N) :
    a*((run s j).pos.1-(run s i).pos.1).natAbs≤L.length+(7+R*9)*D.length+(2*b-4) := by
  by_cases hm : (run s i).pos.1≤(run s j).pos.1
  · rw [show ((run s j).pos.1-(run s i).pos.1).natAbs=
      ((run s j).pos.1-(run s i).pos.1).toNat by omega]
    exact h.along hb price hL hD hi hj
  have hh := h.along hb price (turn_cover hL) (turn_drawn hD) hi hj
  rw [rotate_run,rotate_run,turnList,turnList,List.length_map,List.length_map] at hh
  simp only [rotateState,rotatePoint] at hh
  rw [show ((run s j).pos.1-(run s i).pos.1).natAbs=
    (-(run s j).pos.1 - -(run s i).pos.1).toNat by omega]
  exact hh

theorem Charge.columns (h : Charge R) (hb : 4≤b)
    (price : ∀ d, a*d≤wing d R+b) (hL : Covers s N L) (hD : Columns s N xs)
    (hi : i≤N) (hj : j≤N) :
    a*((run s j).pos.1-(run s i).pos.1).natAbs≤L.length+(7+R*9)*xs.length+(2*b-4) := by
  let D := xs.map fun x => (x,(0:Int))
  have hd : Shade s N D :=
    fun k hk hc => ⟨_,List.mem_map.mpr ⟨_,hD k hk hc,rfl⟩,rfl⟩
  have he : xs.length=D.length := by simp [D]
  rw [he]
  rcases Nat.le_total i j with hm|hm
  · exact h.horizontal hb price hL hd hm hj
  rw [show ((run s j).pos.1-(run s i).pos.1).natAbs=
    ((run s i).pos.1-(run s j).pos.1).natAbs by omega]
  exact h.horizontal hb price hL hd hm hi

theorem Charge.rows (h : Charge R) (hb : 4≤b)
    (price : ∀ d, a*d≤wing d R+b) (hL : Covers s N L) (hD : Rows s N ys)
    (hi : i≤N) (hj : j≤N) :
    a*((run s j).pos.2-(run s i).pos.2).natAbs≤L.length+(7+R*9)*ys.length+(2*b-4) := by
  have hd : Columns (rotateState .east s) N ys := by
    intro k hk hc
    rw [rotate_run] at hc ⊢
    simp only [rotateState,rotatePoint_inverse] at hc
    exact hD k hk hc
  have hh := h.columns hb price (orient_cover .east hL) hd hi hj
  rw [rotate_run,rotate_run,List.length_map] at hh
  exact hh

theorem columns (hL : Covers s N L) (hD : Columns s N xs) (hi : i≤N) (hj : j≤N) :
    6*((run s j).pos.1-(run s i).pos.1).natAbs≤L.length+16*xs.length+32 :=
  six_charge.columns (a:=6) (b:=18) (by decide) (fun d => by unfold wing;omega) hL hD hi hj

theorem rows (hL : Covers s N L) (hD : Rows s N ys) (hi : i≤N) (hj : j≤N) :
    6*((run s j).pos.2-(run s i).pos.2).natAbs≤L.length+16*ys.length+32 :=
  six_charge.rows (a:=6) (b:=18) (by decide) (fun d => by unfold wing;omega) hL hD hi hj

end LangtonsAnt.Basin.Wing
