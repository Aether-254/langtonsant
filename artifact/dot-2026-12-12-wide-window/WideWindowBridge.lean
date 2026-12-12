import WideWindow
import ShortWindowCertified

namespace LangtonsAnt.WideWindow
open WidthTen

/-- Local aligned width-twelve claim needed by the detector. The claim
is finite in time, and guard requirements are confined to the rectangle. -/
def AlignedSound (K : Nat) : Prop :=
  ∀ {s : State} {X B : Int} {N : Nat},
    s.pos.1 < X-4 → (∀ p : Point, X-4 ≤ p.1 → s.board p=false) →
    (B+1)%2=axisParity s → Guard s (X-5) (X+K) B (B+12) N →
    X+K ≤ (run s N).pos.1 → ∃ T, StandardHighwayFrom s T (2,-2)

/-- A local span thirteen observation has one vertical rim which can be
discarded. One extra column of west lookback and one extra column of
advance ensure all of its necessary neighbouring steps were observed. -/
theorem rectangle_thirteen {K : Nat} (sound : AlignedSound K)
    {s : State} {X B : Int} {N : Nat} (hw : s.pos.1<X-6)
    (hf : ∀ p : Point, X-6 ≤ p.1 → s.board p=false)
    (hg : Guard s (X-6) (X+(K+1:Nat)) B (B+13) N)
    (he : X+(K+1:Nat) ≤ (run s N).pos.1) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  have hrect : RectangleGuard s (X-5) (X+(K+1:Nat)) B (B+13) N := by
    intro j hj hl hr
    exact hg j hj (by omega) hr
  obtain ⟨M,hM,hreach,hband⟩ := first_rectangle (by omega : s.pos.1<X-5)
    (by omega : X-5 ≤ X+(K+1:Nat)) hrect he
  have hclear : ClearBand s (X-5) B (B+13) := fun p hx _ _ => hf p (by omega)
  have hp : 0 ≤ axisParity s ∧ axisParity s ≤ 1 := by unfold axisParity; omega
  by_cases ha : (B+1)%2 = axisParity s
  · apply sound (s:=s) (X:=X) (B:=B) (N:=M) (by omega) (fun p hx => hf p (by omega)) ha _ (by omega)
    intro j hj hl _
    have h := hband j (by omega) (by omega)
    by_cases hr : weight (run s j).pos=B+13
    · have hnot := no_fresh_vertical_rim (by omega : s.pos.1<X-5) hclear hband
        (by omega : j<M+1) hl (.inr hr)
      omega
    · omega
  · have haa : (B+1+1)%2=axisParity s := by omega
    apply sound (s:=s) (X:=X) (B:=B+1) (N:=M) (by omega) (fun p hx => hf p (by omega)) haa _ (by omega)
    intro j hj hl _
    have h := hband j (by omega) (by omega)
    by_cases hr : weight (run s j).pos=B
    · have hnot := no_fresh_vertical_rim (by omega : s.pos.1<X-5) hclear hband
        (by omega : j<M+1) hl (.inl hr)
      omega
    · omega

theorem fast_thirteen_sound {s : FiniteState} {K N : Nat} (sound : AlignedSound K)
    (h : fast s 13 6 (K+1) N = true) : EventuallyStandard s.toState := by
  rw [fast_eq_detect,detect_exact] at h
  obtain ⟨r,X,B,⟨hx,hf,hg,he⟩,_⟩ := h
  obtain ⟨T,hT⟩ := rectangle_thirteen sound hx hf hg he
  have h' := hT.rotate (inverseRotation r)
  rw [rotateState_inverse] at h'
  exact ⟨T,_,by cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation],h'⟩

theorem fast_thirteen_exact (s : FiniteState) {K : Nat} (sound : AlignedSound K) :
    EventuallyStandard s.toState ↔ ∃ N, fast s 13 6 (K+1) N = true := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := detect_eventually h 13 6 (K+1) (by decide)
    exact ⟨N,by rw [fast_eq_detect]; exact hN N (Nat.le_refl _)⟩
  · rintro ⟨N,hN⟩
    exact fast_thirteen_sound sound hN

theorem conjecture_iff_fast_thirteen {K : Nat} (sound : AlignedSound K) :
    HighwayConjecture ↔ ∀ s : FiniteState, ∃ N, fast s 13 6 (K+1) N = true := by
  rw [Certified.conjecture_iff_detector_thirteen]
  constructor
  · intro h s
    exact (fast_thirteen_exact s sound).1 ((Certified.standard_iff_detector_thirteen s).2 (h s))
  · intro h s
    exact (Certified.standard_iff_detector_thirteen s).1 ((fast_thirteen_exact s sound).2 (h s))

/-- The opposite arrival parity in width twelve reduces to the already
certified width-ten route by discarding both vertical rims. -/
theorem rectangle_twelve {K : Nat} (sound : AlignedSound K) (hK : 12 ≤ K)
    {s : State} {X B : Int} {N : Nat} (hw : s.pos.1<X-5)
    (hf : ∀ p : Point, X-5 ≤ p.1 → s.board p=false)
    (hg : Guard s (X-5) (X+K) B (B+12) N)
    (he : X+K ≤ (run s N).pos.1) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  by_cases ha : (B+1)%2=axisParity s
  · exact sound (by omega) (fun p hp => hf p (by omega)) ha hg he
  · have hrect : RectangleGuard s (X-4) (X+K) B (B+12) N := by
      intro j hj hl hr
      exact hg j hj (by omega) hr
    obtain ⟨M,_,hreach,hband⟩ := first_rectangle (by omega : s.pos.1<X-4)
      (by omega : X-4 ≤ X+K) hrect he
    have hclear : ClearBand s (X-4) B (B+12) := fun p hx _ _ => hf p (by omega)
    have hp : 0 ≤ axisParity s ∧ axisParity s ≤ 1 := by unfold axisParity; omega
    have hmask : CellMask (X-3) (B+1) s.board 0 := by
      intro p hx hl hh
      simp [hf p (by omega)]
    have hcorr : Corridor s (X-3) (B+1) M := by
      intro j hj hx
      have h := hband j (by omega) (by omega)
      by_cases hrim : weight (run s j).pos = B ∨ weight (run s j).pos = B+12
      · have := no_fresh_vertical_rim (by omega : s.pos.1<X-4) hclear hband
          (by omega : j<M+1) (by omega) hrim
        rcases hrim with hr | hr <;> omega
      · omega
    exact finite_crossing_standard_of_footprint GeneratedDict.checkedRoster
      Certified.timedRoster GeneratedDict.checkedFootprint (by decide)
      (by omega) hmask (by omega) hcorr (by omega)

theorem fast_twelve_sound {s : FiniteState} {K N : Nat} (sound : AlignedSound K)
    (hK : 12 ≤ K) (h : fast s 12 5 K N = true) : EventuallyStandard s.toState := by
  rw [fast_eq_detect,detect_exact] at h
  obtain ⟨r,X,B,⟨hx,hf,hg,he⟩,_⟩ := h
  obtain ⟨T,hT⟩ := rectangle_twelve sound hK hx hf hg he
  have h' := hT.rotate (inverseRotation r)
  rw [rotateState_inverse] at h'
  exact ⟨T,_,by cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation],h'⟩

theorem fast_twelve_exact (s : FiniteState) {K : Nat} (sound : AlignedSound K) (hK : 12 ≤ K) :
    EventuallyStandard s.toState ↔ ∃ N, fast s 12 5 K N = true := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := detect_eventually h 12 5 K (by decide)
    exact ⟨N,by rw [fast_eq_detect]; exact hN N (Nat.le_refl _)⟩
  · rintro ⟨N,hN⟩
    exact fast_twelve_sound sound hK hN

#print axioms fast_twelve_exact
#print axioms rectangle_thirteen
#print axioms fast_thirteen_exact
#print axioms conjecture_iff_fast_thirteen

end LangtonsAnt.WideWindow
