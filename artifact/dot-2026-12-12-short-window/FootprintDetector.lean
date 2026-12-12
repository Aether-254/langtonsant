import TenCapFast
import CertifiedWidthTen

namespace LangtonsAnt.WidthTen

/-- A checked footprint cap of nine shrinks the exact finite detector
from the 222-column advance to an advance of thirteen columns. -/
theorem short_detector_sound {D : Row → Prop} {k N : Nat}
    (hr : Roster D) (hu : TimedRight D k) (hf : FootprintRight D k 9)
    (s : FiniteState) (h : detectWindow s 8 N = true) : EventuallyStandard s.toState := by
  obtain ⟨r,X,B,hwin,_⟩ := (detectWindow_exact s 8 N).1 h
  obtain ⟨hx,hclear,hrect,hend⟩ := hwin
  have hk : X+(8:Nat)+5=X+(9:Int)+4 := by omega
  obtain ⟨T,hs⟩ := rectangle_eleven_standard_of_footprint hr hu hf (by decide)
    hx (fun p hp _ _ => hclear p hp) (by rwa [←hk]) (by rwa [←hk])
  have h' := hs.rotate (inverseRotation r)
  rw [rotateState_inverse] at h'
  exact ⟨T,_,by cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation],h'⟩

theorem short_detector_iff {D : Row → Prop} {k : Nat}
    (hr : Roster D) (hu : TimedRight D k) (hf : FootprintRight D k 9)
    (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ N, detectWindow s 8 N = true := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := detectWindow_eventually h 8
    exact ⟨N,hN N (Nat.le_refl _)⟩
  · rintro ⟨N,hN⟩
    exact short_detector_sound hr hu hf s hN

theorem conjecture_iff_short_detector {D : Row → Prop} {k : Nat}
    (hr : Roster D) (hu : TimedRight D k) (hf : FootprintRight D k 9) :
    HighwayConjecture ↔ ∀ s : FiniteState, ∃ N, detectWindow s 8 N = true := by
  rw [Certified.conjecture_iff_detector]
  constructor
  · intro h s
    exact (short_detector_iff hr hu hf s).1 ((Certified.standard_iff_detector s).2 (h s))
  · intro h s
    exact (Certified.standard_iff_detector s).1 ((short_detector_iff hr hu hf s).2 (h s))

#print axioms short_detector_sound
#print axioms short_detector_iff
#print axioms conjecture_iff_short_detector

end LangtonsAnt.WidthTen
