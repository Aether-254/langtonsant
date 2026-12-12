import SevenPeriod
import RecordThirtyFive

namespace LangtonsAnt

/-- Signed and exchanged copies of a (3,1) drift. -/
def ThreeOneDrift (v : Point) : Prop :=
  (v.1.natAbs=3 ∧ v.2.natAbs=1) ∨ (v.1.natAbs=1 ∧ v.2.natAbs=3)

/-- Complete list of remaining drift shapes for short translating paths.
This does not assert existence of any of the listed exceptional tails. -/
theorem HighwayFrom.short_drift_trichotomy {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P) (hu : P≤105) :
    DiagonalDrift v ∨ (TwoCellAxialDrift v ∧ P%8=4 ∧ 60≤P) ∨
      (ThreeOneDrift v ∧ (P=90 ∨ P=94 ∨ P=98 ∨ P=102)) := by
  have hL := h.short_drift hf hu
  unfold driftL1 at hL
  have hmax := h.thirty_mul_linf hf
  have hx := h.x_clock
  have hy := h.y_clock
  have hzero := h.drift_ne_zero hp
  have hn : v.1≠0 ∨ v.2≠0 := by
    by_cases h : v.1=0
    · exact .inr (fun hv => hzero (Prod.ext h hv))
    · exact .inl h
  by_cases hd : v.1.natAbs=v.2.natAbs
  · exact .inl (h.short_diagonal hf hp hu hd)
  · by_cases hax : v.1=0 ∨ v.2=0
    · have hv : TwoCellAxialDrift v := by
        unfold TwoCellAxialDrift
        omega
      exact .inr (.inl ⟨hv,(periodic_tail_twoCellAxial_mod_eight hf hp hv h).1,h.sixty_le_period hf hp⟩)
    · have hv : ThreeOneDrift v := by
        unfold ThreeOneDrift
        omega
      have hL3 : 90≤P := by unfold ThreeOneDrift at hv; omega
      have hmod : P%4=2 := by unfold ThreeOneDrift at hv; omega
      exact .inr (.inr ⟨hv,by omega⟩)

theorem ConsistentWord.short_drift_trichotomy {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hu : P≤105) :
    DiagonalDrift (wordDrift P w) ∨ (TwoCellAxialDrift (wordDrift P w) ∧ P%8=4 ∧ 60≤P) ∨
      (ThreeOneDrift (wordDrift P w) ∧ (P=90 ∨ P=94 ∨ P=98 ∨ P=102)) :=
  (h.realization_highway h.period_pos).short_drift_trichotomy (wordRealization_finite P w) h.period_pos hu

#print axioms HighwayFrom.short_drift_trichotomy
#print axioms ConsistentWord.short_drift_trichotomy

end LangtonsAnt
