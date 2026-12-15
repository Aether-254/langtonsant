import BasinWingReturn

/-!
# Combining both directions of travel without recharging a dark site

In this file i and j are ordered in time. When their x-coordinates
straddle the start, the two inner ledgers, the initial column, and
the earlier marked column are mutually disjoint. In all other cases
one direction alone suffices.
-/
namespace LangtonsAnt.Basin.Wing
open Tier Spray

variable {s : State} {N i j R a b : Nat} {L D : List Point}

theorem Charge.straddle (h : Charge R) (hL : Covers s N L) (hD : Shade s N D)
    (hi : i<j) (hj : j≤N) (hw : (run s i).pos.1<s.pos.1) (he : s.pos.1<(run s j).pos.1) :
    wing (s.pos.1-(run s i).pos.1).toNat R+wing ((run s j).pos.1-s.pos.1).toNat R+4
      ≤ L.length+(7+R*9)*D.length := by
  have h₁ := h.west hL hD (by omega : i≤N)
  have h₂ := h.east hL hD hj
  have h₃ := (endpoint_pair hi hj (Int.ne_of_lt hw) (by omega)).charge hL (Nat.le_refl _)
  have h₄ := center_pair hi hj hw he hL
  have h₅ := partition_four L (Z:=(run s j).pos.1) hw
  have h₆ := Nat.mul_le_mul_left (7+R*9) (separate D s.pos.1)
  rw [Nat.mul_add] at h₆
  omega

theorem Charge.along (h : Charge R) (hb : 4≤b)
    (price : ∀ d, a*d≤wing d R+b) (hL : Covers s N L) (hD : Shade s N D)
    (hi : i≤j) (hj : j≤N) :
    a*((run s j).pos.1-(run s i).pos.1).toNat≤L.length+(7+R*9)*D.length+(2*b-4) := by
  by_cases he : (run s j).pos.1≤s.pos.1
  · have h₁ := h.west hL hD (by omega : i≤N)
    have h₂ := price (s.pos.1-(run s i).pos.1).toNat
    have h₃ : (inner L (run s i).pos.1 s.pos.1).length≤L.length :=
      List.length_filter_le _ _
    have h₄ := Nat.mul_le_mul_left (7+R*9) (show (left D s.pos.1).length≤D.length from
      List.length_filter_le _ _)
    have h₅ := Nat.mul_le_mul_left a (show ((run s j).pos.1-(run s i).pos.1).toNat≤
      (s.pos.1-(run s i).pos.1).toNat by omega)
    omega
  by_cases hw : s.pos.1≤(run s i).pos.1
  · have h₁ := h.east hL hD hj
    have h₂ := price ((run s j).pos.1-s.pos.1).toNat
    have h₃ : (inner L s.pos.1 (run s j).pos.1).length≤L.length :=
      List.length_filter_le _ _
    have h₄ := Nat.mul_le_mul_left (7+R*9) (show (right D s.pos.1).length≤D.length from
      List.length_filter_le _ _)
    have h₅ := Nat.mul_le_mul_left a (show ((run s j).pos.1-(run s i).pos.1).toNat≤
      ((run s j).pos.1-s.pos.1).toNat by omega)
    omega
  have h₁ := h.straddle hL hD (show i<j by
    by_cases hh : i=j
    · rw [hh] at hw;omega
    · omega) hj (by omega) (by omega)
  have h₂ := price (s.pos.1-(run s i).pos.1).toNat
  have h₃ := price ((run s j).pos.1-s.pos.1).toNat
  rw [show ((run s j).pos.1-(run s i).pos.1).toNat=(s.pos.1-(run s i).pos.1).toNat+
    ((run s j).pos.1-s.pos.1).toNat by omega,Nat.mul_add]
  omega

theorem six_along (hL : Covers s N L) (hD : Shade s N D) (hi : i≤j) (hj : j≤N) :
    6*((run s j).pos.1-(run s i).pos.1).toNat≤L.length+16*D.length+32 :=
  six_charge.along (a:=6) (b:=18) (by decide) (fun d => by unfold wing;omega) hL hD hi hj

end LangtonsAnt.Basin.Wing
