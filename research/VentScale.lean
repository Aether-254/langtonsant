import VentBounds

/-!
Uniform separation even when a normal is arbitrarily close to diagonal.
Below 17 normalized units, the comparable diameter is an integer at
most 16. A repeated direction forces even transverse displacement.
-/
namespace LangtonsAnt.Oblique
open Tilt

variable {s : State} {T t P a b W D : Nat} {m n L : Int}

theorem drift_even (hh : HighwayFrom s t P (m,n)) : m.natAbs % 2 = n.natAbs % 2 := by
  obtain ⟨hp,hd⟩ := hh t (Nat.le_refl _)
  have h := (axisParity_run s (t+P)).trans (axisParity_run s t).symm
  unfold axisParity at h
  rw [hp,hd] at h
  simp only [weight] at h
  omega

theorem Tube.slope_drift (h : Tube s T a b L W) (hn : a ≠ b)
    (hh : HighwayFrom s t P (m,n)) (hx : 0 < m.natAbs) :
    2*b ≤ delta a b * m.natAbs := by
  have hr : a*m.natAbs=b*n.natAbs := Test.tangent_ratio (h.tangent hh)
  have hp := drift_even hh
  unfold delta
  by_cases ha : a < b
  · rw [Nat.max_eq_right (by omega),Nat.min_eq_left (by omega),Nat.sub_mul,hr]
    have := Nat.mul_lt_mul_of_pos_right ha hx
    have hy : n.natAbs < m.natAbs := Nat.lt_of_mul_lt_mul_left (by rw [←hr];exact this)
    have hle := Nat.mul_le_mul_left b (show n.natAbs+2 ≤ m.natAbs by omega)
    rw [Nat.mul_add,Nat.mul_comm b 2] at hle
    omega
  · rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega),Nat.sub_mul,hr]
    have := Nat.mul_lt_mul_of_pos_right (show b<a by omega) hx
    have hy : m.natAbs < n.natAbs := Nat.lt_of_mul_lt_mul_left (by rw [←hr];exact this)
    have hle := Nat.mul_le_mul_left b (show m.natAbs+2 ≤ n.natAbs by omega)
    rw [Nat.mul_add,Nat.mul_comm b 2] at hle
    omega

theorem Tube.slope_below_seventeen (h : Tube s T a b L W)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : W < 17*min a b) :
    2*b ≤ delta a b * driftCap 0 16 := by
  have he : 0 < min a b := by omega
  have hd : W/min a b < 17 := (Nat.div_lt_iff_lt_mul he).mpr hw
  have hc : Cone (run s T) 0 16 := by
    have hk := h.cone (r:=0) he (by rw [Nat.mul_one];exact Nat.min_le_left _ _)
      (Nat.min_le_right _ _)
    intro p q hp hq hne
    have := hk p q hp hq hne
    omega
  obtain ⟨t,P,m,n,_,ho,hcap,_,hh,_⟩ := effective_tail hc hf
  exact Nat.le_trans (h.slope_drift hn hh (by unfold Opposite at ho;omega))
    (Nat.mul_le_mul_left _ hcap)

namespace Vent

/-- This uses an explicit, possibly large, denominator independent
of the integer normal. No compactness or real arithmetic is needed. -/
theorem Bounds.uniform (hp : Bounds a b W) (hn : a ≠ b)
    (hs : W < 17*min a b → 2*b ≤ delta a b * D) (hD : 2 ≤ D) :
    2*min a b ≤ (W-16*min a b)*D := by
  by_cases hw : W < 17*min a b
  · have hg := hp.gap hn
    exact Nat.le_trans (show 2*min a b ≤ 2*b by omega)
      (Nat.le_trans (hs hw) (Nat.mul_le_mul_right _ (by omega)))
  · rw [Nat.mul_comm _ D]
    exact Nat.mul_le_mul hD (by omega)

end Vent
#print axioms drift_even
#print axioms Tube.slope_drift
#print axioms Tube.slope_below_seventeen
#print axioms Vent.Bounds.uniform
end LangtonsAnt.Oblique
