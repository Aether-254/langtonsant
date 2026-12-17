import LanyardSeries

/-!
# Actual spans certify each greedy block, including its open prefixes

A three-span block costs at least 90 updates. A two-span
block costing exactly 56 must have a short lead of 10 or 22.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

theorem Series.second (z : Series f r τ x) (i : Nat) :
    Span f r (τ (i+1)) (τ (i+2)) (x (i+1)) (x (i+2)) := z (i+1)

theorem Series.third (z : Series f r τ x) (i : Nat) :
    Span f r (τ (i+2)) (τ (i+3)) (x (i+2)) (x (i+3)) := z (i+2)

theorem Prices.tariff (a : Prices f) (z : Series f r τ x) : Tariff τ where
  closed := by
    intro i
    unfold pay advance
    split
    · omega
    next l =>
      split
      · omega
      rcases a.cover (z i) (by omega) (z.second i) with w|⟨_,_,h⟩
      · omega
      have b := h (z.third i)
      omega
  debt := by
    intro i j l m
    have b := a.low (z i)
    unfold pay
    unfold advance at m
    split at m
    · rw [show j=i by omega];omega
    next h =>
      by_cases e : j=i
      · rw [e];omega
      by_cases e : j=i+1
      · rw [e];omega
      split at m
      · omega
      rw [show j=i+2 by omega]
      rcases a.cover (z i) (by omega) (z.second i) with w|⟨_,g,_⟩ <;> omega
  exactTile := by
    intro i h
    unfold pay advance at h
    split at h
    · exact .inl (by omega)
    next l =>
      split at h
      · rcases a.pair (z i) (by omega) (z.second i) (by omega) with b|b
        · exact .inr (.inl ⟨b,by omega⟩)
        exact .inr (.inr ⟨b,by omega⟩)
      rcases a.cover (z i) (by omega) (z.second i) with w|⟨_,_,m⟩
      · omega
      have b := m (z.third i)
      omega

#print axioms Series.second
#print axioms Series.third
#print axioms Prices.tariff
end LangtonsAnt.Pigment.Lanyard
