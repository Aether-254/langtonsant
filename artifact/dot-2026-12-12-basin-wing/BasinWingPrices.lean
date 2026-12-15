import BasinGrowth
import BasinWingProjection

/-!
# East and west excursions measured from the same board

The heading at either extremum is unrestricted. The prefix cover
is used as-is, even if the extremum is attained early.
-/
namespace LangtonsAnt.Basin.Wing
open Tier Spray

def Charge (R : Nat) :=
  ∀ {s : State} {N : Nat} {L D : List Point}, Covers s N L → Shade s N D →
    wing ((run s N).pos.1-s.pos.1).toNat R≤
      (inner L s.pos.1 (run s N).pos.1).length+(7+R*9)*(right D s.pos.1).length

variable {s : State} {N i j R : Nat} {L D : List Point}

theorem six_charge : Charge 1 := by
  intro s N L D hL hD
  let d := ((run s N).pos.1-s.pos.1).toNat
  by_cases h : (run s N).pos.1≤s.pos.1
  · simp [show ((run s N).pos.1-s.pos.1).toNat=0 by omega,wing]
  suffices wing d 1≤(inner L s.pos.1 (s.pos.1+d)).length+16*(right D s.pos.1).length by
    rw [show s.pos.1+(d:Int)=(run s N).pos.1 by unfold d;omega] at this
    exact this
  apply pay_inner _ _ _ _ _ (fun _ => 0) rfl rfl
  intro k hk hk'
  simp only [Nat.add_zero]
  unfold d fee at *
  rw [ite_eq_right (by omega : k≠0)]
  split
  · exact hD.full hL (by omega) (by omega)
  · have hh := hD.pay hL 1 (X:=s.pos.1+k) (by omega)
    split
    · exact hh.2 (by omega)
    · exact hh.1 (by omega)

def turnList (L : List Point) := L.map (rotatePoint .south)

theorem turn_cover (hL : Covers s N L) : Covers (rotateState .south s) N (turnList L) := by
  intro i hi
  rw [rotate_run]
  exact List.mem_map.mpr ⟨_,hL i hi,rfl⟩

theorem turn_drawn (hD : Shade s N D) : Shade (rotateState .south s) N (turnList D) := by
  intro i hi hc
  rw [rotate_run] at hc ⊢
  have he : s.board (run s i).pos=true := by
    simpa only [rotateState,inverseRotation,rotatePoint,Int.neg_neg] using hc
  obtain ⟨p,hp,hx⟩ := hD i hi he
  exact ⟨rotatePoint .south p,List.mem_map.mpr ⟨p,hp,rfl⟩,
    by simp only [rotateState,rotatePoint,hx]⟩

theorem turn_right (L : List Point) (X : Int) :
    (right (turnList L) (-X)).length=(left L X).length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    unfold turnList right left at *
    simp only [List.map_cons,List.filter_cons,rotatePoint,decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem turn_inner (L : List Point) (X Y : Int) :
    (inner (turnList L) (-X) (-Y)).length=(inner L Y X).length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    unfold turnList inner at *
    simp only [List.map_cons,List.filter_cons,rotatePoint,decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem Charge.east (h : Charge R) (hL : Covers s N L) (hD : Shade s N D) (hj : j≤N) :
    wing ((run s j).pos.1-s.pos.1).toNat R≤
      (inner L s.pos.1 (run s j).pos.1).length+(7+R*9)*(right D s.pos.1).length :=
  h (s:=s) (N:=j) (fun i hi => hL i (by omega)) (fun i hi => hD i (by omega))

theorem Charge.west (h : Charge R) (hL : Covers s N L) (hD : Shade s N D) (hi : i≤N) :
    wing (s.pos.1-(run s i).pos.1).toNat R≤
      (inner L (run s i).pos.1 s.pos.1).length+(7+R*9)*(left D s.pos.1).length := by
  have hh := h.east (turn_cover hL) (turn_drawn hD) hi
  rw [rotate_run] at hh
  simp only [rotateState,rotatePoint] at hh
  rw [show -(run s i).pos.1 - -s.pos.1=s.pos.1-(run s i).pos.1 by omega,
    turn_inner,turn_right] at hh
  exact hh

end LangtonsAnt.Basin.Wing
