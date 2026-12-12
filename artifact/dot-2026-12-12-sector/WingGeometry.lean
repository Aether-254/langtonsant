import WingReplay
import TiltTests

/-!
# Eight-times-dominant-coordinate obstruction

Clock the phase at one column rather than fitting a constant strip over a
long interval. If W+g < 8d, the possible levels fit between slopes zero
and one on either side of this pivot. This is useful even when the angle
is very far from diagonal.
-/
namespace LangtonsAnt.Oblique
open DiagonalStrip

namespace Wing
open Tilt

variable {s : State} {d c L W : Int} {o : Bool}

theorem between (hd : 0 < d) (hc : 0 ≤ c) (hcd : c ≤ d) {x y : Int}
    (hl : 0 < d*(y-pivot o) - c*(x-pivot o))
    (hu : d*(y-pivot o) - c*(x-pivot o) < 8*d) : fits o x y := by
  let z := pivot o
  have h₁ : d*(min x z-z) ≤ c*(x-z) := by
    rcases Int.le_total x z with h | h
    · rw [Int.min_eq_left h]
      exact Int.mul_le_mul_of_nonpos_right hcd (by omega)
    · rw [Int.min_eq_right h,Int.sub_self,Int.mul_zero]
      exact Int.mul_nonneg hc (by omega)
  have h₂ : c*(x-z) ≤ d*(max x z-z) := by
    rcases Int.le_total x z with h | h
    · rw [Int.max_eq_right h,Int.sub_self,Int.mul_zero]
      exact Int.mul_nonpos_of_nonneg_of_nonpos hc (by omega)
    · rw [Int.max_eq_left h]
      exact Int.mul_le_mul_of_nonneg_right hcd (by omega)
  rw [Int.mul_sub] at h₁ h₂
  change 0 < d*(y-z) - c*(x-z) at hl
  change d*(y-z) - c*(x-z) < 8*d at hu
  rw [Int.mul_sub,Int.mul_sub] at hl hu
  rw [Int.mul_sub] at h₁ h₂
  change min x z < y ∧ y ≤ max x z + 7
  constructor
  · by_cases he : y ≤ min x z
    · have := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hd)
      omega
    · omega
  · by_cases he : max x z + 8 ≤ y
    · have hv := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hd)
      rw [Int.mul_add,Int.mul_comm d 8] at hv
      omega
    · omega

theorem width (hd : 0 < d) (hc : 0 ≤ c) (hcd : c ≤ d)
    (hf : FiniteSupport s.board) (hu : Unbounded s o) (hs : Band s o d c L W) :
    8*d ≤ W + (Int.gcd (2*d) c : Int) := by
  by_cases hw : W + (Int.gcd (2*d) c : Int) < 8*d
  · obtain ⟨A,h₀,hf'⟩ := fresh o hf
    obtain ⟨X,B,hX,hB,hl,hg⟩ := place s (A+1) L hd hc
    let U := X-2-pivot o
    let Y := B-1-pivot o
    have hu' : A ≤ U := by unfold U pivot; split <;> omega
    have hp : (Y+1)%2 = axisParity (view o s) := by
      cases o with
      | false => change (B-1-0+1)%2 = axisParity s; omega
      | true =>
        change (B-1-1+1)%2 = axisParity (oppositeView s)
        rw [opposite_axis]
        omega
    have hv : ∀ t, Fits o U Y (run (view o s) t) := by
      intro t
      unfold Fits
      rw [view_run,view_x,view_weight]
      have he : d*(level o (run s t).pos-Y-pivot o) -
          c*(advance o (run s t).pos-U-pivot o) =
          d * level o (run s t).pos - c * advance o (run s t).pos -
            (d*(B-1)-c*(X-2)) := by
        rw [show level o (run s t).pos-Y-pivot o = level o (run s t).pos-(B-1)
          by unfold Y; omega, show advance o (run s t).pos-U-pivot o =
            advance o (run s t).pos-(X-2) by unfold U; omega,
          Int.mul_sub d _ (B-1),Int.mul_sub c _ (X-2)]
        omega
      have := hs t
      apply between hd hc hcd <;> rw [he] <;> omega
    have hb := confined (by rw [view_x]; omega : (view o s).pos.1 < U)
      (view_fresh (fun p hp => hf' p (by omega))) hp hv
    obtain ⟨t,ht⟩ := hu (U+8)
    have := hb t
    rw [view_run,view_x] at this
    omega
  · omega

variable {a b T w : Nat} {B : Int}

theorem project (h : Tube s 0 a b B w) (ha : 0 < a) (he : EscapesEast s) :
    ∃ o L, Unbounded s o ∧ Band s o (max a b : Nat) (delta a b) L w := by
  by_cases hle : a ≤ b
  · refine ⟨false,B,?_,?_⟩
    · intro u
      obtain ⟨N,hN⟩ := he u
      exact ⟨N,Int.le_of_lt (hN N (Nat.le_refl _))⟩
    intro n
    have hs := h n (Nat.zero_le _)
    have hz : ((max a b : Nat):Int)*level false (run s n).pos -
        (delta a b:Int)*advance false (run s n).pos = linear a b (run s n).pos := by
      have hl : (delta a b:Int) = (b:Int)-a := by unfold delta; omega
      simp only [Nat.max_eq_right hle,hl,level,advance,weight,linear,
        Bool.false_eq_true,↓reduceIte,Int.mul_add,Int.sub_mul]
      omega
    rwa [hz]
  · refine ⟨true,-B-w,south_of_east h ha he,?_⟩
    intro n
    have hs := h n (Nat.zero_le _)
    have hz : ((max a b : Nat):Int)*level true (run s n).pos -
        (delta a b:Int)*advance true (run s n).pos = -linear a b (run s n).pos := by
      have hl : (delta a b:Int) = (a:Int)-b := by unfold delta; omega
      simp only [Nat.max_eq_left (by omega : b ≤ a),hl,level,advance,weight,linear,↓reduceIte,
        Int.mul_neg,Int.mul_add,Int.sub_mul]
      omega
    rw [hz]
    omega

theorem face (h : Tube s T a b B w) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) :
    ∃ u : State, ∃ o L, FiniteSupport u.board ∧ Unbounded u o ∧
      Band u o (max a b : Nat) (delta a b) L w := by
  have ht : Tube (run s T) 0 a b B w := by
    intro i _
    rw [← run_add]
    exact h _ (by omega)
  have hs := finiteSupport_run _ hf T
  rcases (h.normalized ha hb).escapes with he | hw
  · obtain ⟨o,L,hu,hb⟩ := project ht ha he
    exact ⟨_,o,L,hs,hu,hb⟩
  · have he : EscapesEast (rotateState .south (run s T)) := by
      intro x
      obtain ⟨N,hN⟩ := hw (-x)
      refine ⟨N,fun i hi => ?_⟩
      rw [rotate_run]
      change x < -(run (run s T) i).pos.1
      have := hN i hi
      omega
    obtain ⟨o,L,hu,hb⟩ := project (half_tube ht) ha he
    exact ⟨_,o,L,finiteSupport_rotate hs .south,hu,hb⟩

end Wing

theorem Tube.eight_max {s : State} {a b T W : Nat} {B : Int} (h : Tube s T a b B W)
    (ha : 0 < a) (hb : 0 < b) (hf : FiniteSupport s.board) :
    8 * max a b ≤ W + Nat.gcd (2 * max a b) (Tilt.delta a b) := by
  obtain ⟨u,o,L,hf',hu,hs⟩ := Wing.face h ha hb hf
  have hh := Wing.width (by omega) (by omega) (by unfold Tilt.delta; omega) hf' hu hs
  rw [show 2*((max a b : Nat):Int) = ((2*max a b : Nat):Int) by omega,
    Int.gcd_natCast_natCast] at hh
  omega

end LangtonsAnt.Oblique
