import ProjectedControl
import SpanTwelveInk

namespace LangtonsAnt.Subband.ProjectedControl
open DiagonalStrip WidthTen.Certified

/-- Any sound east-facing classifier on aligned width twelve suffices
for both directions and both parities, after any finite transient. -/
theorem classify_span_twelve
    (east : ∀ {s : State} {B : Int}, FiniteSupport s.board →
      (B+1)%2=axisParity s → EscapesEast s →
      (∃ n, ∀ t, n≤t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+12) →
      ∃ T, StandardHighwayFrom s T (2,-2))
    {s : State} (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (h : ∀ t, N≤t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+12) :
    EventuallyStandard s := by
  apply Classical.byContradiction
  intro hn
  have ha := nonstandard_span_twelve_aligned hf B N h hn
  apply hn
  rcases strip_tail_escapes_one_end s B 12 N h with he | hw
  · obtain ⟨T,hT⟩ := east hf ha he ⟨N,h⟩
    exact ⟨T,(2,-2),by simp [DiagonalDrift],hT⟩
  · have hh (t : Nat) (ht : N≤t) :
        -B-12 ≤ weight (run (rotateState .south s) t).pos ∧
        weight (run (rotateState .south s) t).pos ≤ -B-12+12 := by
      rw [rotate_run]
      have h' := h t ht
      simp only [weight,rotateState,rotatePoint] at h' ⊢
      omega
    have hw' : EscapesEast (rotateState .south s) := by
      intro x
      obtain ⟨n,hn⟩ := hw (-x)
      refine ⟨n,fun t ht => ?_⟩
      rw [rotate_run]
      change x < -(run s t).pos.1
      have := hn t ht
      omega
    have haxis : (-B-12+1)%2=axisParity (rotateState .south s) := by
      unfold axisParity at ha ⊢
      cases hd : s.dir <;>
        simp [hd,rotateState,rotatePoint,rotateDir,Direction.right,Direction.horizontal,weight] at ha ⊢ <;>
        omega
    obtain ⟨T,hT⟩ := east (finiteSupport_rotate hf .south) haxis hw' ⟨N,hh⟩
    have hout := hT.rotate .south
    rw [rotate_south_twice] at hout
    exact ⟨T,(-2,2),by simp [DiagonalDrift],hout⟩

theorem classify_span_thirteen
    (east : ∀ {s : State} {B : Int}, FiniteSupport s.board →
      (B+1)%2=axisParity s → EscapesEast s →
      (∃ n, ∀ t, n≤t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+12) →
      ∃ T, StandardHighwayFrom s T (2,-2))
    {s : State} (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (h : ∀ t, N≤t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+13) :
    EventuallyStandard s := by
  obtain ⟨C,M,_,_,_,hh⟩ := WidthTen.trim_odd_strip hf B 12 (by decide) N (by
    intro j hj
    simpa only [show B+12+1=B+13 by omega] using h j hj)
  exact classify_span_twelve east hf C M hh

#print axioms classify_span_twelve
#print axioms classify_span_thirteen

end LangtonsAnt.Subband.ProjectedControl
