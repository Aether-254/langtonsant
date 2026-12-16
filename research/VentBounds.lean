import VentPrice
import ArcPrice
import RampPrice
import LinearWordTube

/-!
A symmetric price for positive unequal normals. At small slopes the
Vent window controls the steep orientation; at larger slopes Ramp
supplies the part lost by the higher ceiling in that window.
-/
namespace LangtonsAnt.Oblique
open Tilt

namespace Vent

def Bounds (a b W : Nat) : Prop :=
  16*min a b + 2*delta a b ≤ W + Nat.gcd (2*min a b) (delta a b)

variable {a b W : Nat}

theorem combine (hv : Price a b W) (hr : Ramp.Bounds a b W) (hab : b < a) :
    Bounds a b W := by
  have hg : Nat.gcd (2*a) (a-b) = Nat.gcd (2*b) (a-b) := by
    have aux (d : Nat) : Nat.gcd (2*(b+d)) d = Nat.gcd (2*b) d := by
      rw [Nat.mul_add,Nat.gcd_add_mul_right_left]
    simpa only [show b+(a-b)=a by omega] using aux (a-b)
  unfold Bounds delta
  rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)]
  unfold Price at hv
  change 14*max a b ≤ W+6*delta a b+Nat.gcd (2*max a b) (delta a b) ∨
    16*max a b ≤ W+13*delta a b+Nat.gcd (2*max a b) (delta a b) at hr
  unfold delta at hr
  rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega),hg] at hr
  omega

theorem bounds {s : State} {T : Nat} {L : Int}
    (hi : Arc.Valid) (lo : Valid) (hr : Ramp.Bounds a b W) (h : Tube s T a b L W)
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hf : FiniteSupport s.board) :
    Bounds a b W := by
  by_cases hab : a < b
  · unfold Bounds delta
    rw [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
    exact Arc.price hi h ha hab hf
  exact combine (price lo h hb (by omega) hf) hr (by omega)

theorem Bounds.gap (hp : Bounds a b W) (hn : a ≠ b) : 16*min a b + delta a b ≤ W := by
  have := Nat.gcd_le_right (2*min a b) (show 0 < delta a b by unfold delta;omega)
  unfold Bounds at hp
  omega

theorem Bounds.strict (hp : Bounds a b W) (hn : a ≠ b) : 16*min a b < W := by
  have := hp.gap hn
  unfold delta at this
  omega

theorem Bounds.equality (hp : Bounds a b W) (hn : a ≠ b)
    (hw : W ≤ 16*min a b + delta a b) :
    W = 16*min a b + delta a b ∧ delta a b ∣ 2*min a b := by
  have := Nat.gcd_le_right (2*min a b) (show 0 < delta a b by unfold delta;omega)
  unfold Bounds at hp
  have he : Nat.gcd (2*min a b) (delta a b) = delta a b := by omega
  exact ⟨by omega,he ▸ Nat.gcd_dvd_left (2*min a b) (delta a b)⟩

theorem Bounds.away (hp : Bounds a b W) (hn : a ≠ b) (hd : ¬delta a b ∣ 2*min a b) :
    32*min a b + 3*delta a b ≤ 2*W := by
  let c := delta a b
  let g := Nat.gcd (2*min a b) c
  have hc : 0 < c := by unfold c delta;omega
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_right (2*min a b) c
  have h₂ : 2 ≤ k := by
    by_cases h₀ : k=0
    · rw [h₀,Nat.mul_zero] at hk;omega
    by_cases h₁ : k=1
    · rw [h₁,Nat.mul_one] at hk
      exact (hd (show c ∣ 2*min a b from hk.symm ▸ Nat.gcd_dvd_left (2*min a b) c)).elim
    omega
  have h := Nat.mul_le_mul_left g h₂
  change g*2 ≤ Nat.gcd (2*min a b) c*k at h
  rw [←hk] at h
  change 16*min a b + 2*c ≤ W + g at hp
  change 32*min a b + 3*c ≤ 2*W
  omega

#print axioms bounds
#print axioms Bounds.strict
#print axioms Bounds.equality
#print axioms Bounds.away
end Vent
end LangtonsAnt.Oblique
