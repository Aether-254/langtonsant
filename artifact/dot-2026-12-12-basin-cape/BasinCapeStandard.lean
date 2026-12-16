import BasinCapeFar
import BasinGridReport
import BP162SharpWidth

/-!
# Exact axial separations on the standard track

The upper example works for all times, not just for one tail. The
lower pair in the standard word uses offsets 96 and 48+2·104, rather
than assuming a maximal pair occurs within a single period.
-/
namespace LangtonsAnt.Basin.Cape

variable {s : State} {v p u : Point} {T k : Nat}

theorem Apart.transport (r : Direction) (v : Point) :
    Apart k (rotatePoint r (addPoint v p)) (rotatePoint r (addPoint v u)) ↔ Apart k p u := by
  cases r <;> simp only [Apart,rotatePoint,addPoint] <;> omega

set_option maxRecDepth 8000 in
theorem offsets :
    wordPos certifiedColor 96=(-4,-2) ∧ wordPos certifiedColor 256=(-4,-12) := by
  rw [←show Ripple.Garden.coded=certifiedColor from funext Ripple.Garden.code_eq]
  decide +kernel

theorem standard_pair (h : StandardHighwayFrom s T v) :
    Apart 10 (run s (T+96)).pos (run s (T+256)).pos := by
  have hc : readColor (run s T)=certifiedColor := by
    funext i
    rw [←standardColor_eq_certifiedColor,←h.2]
    simp only [readColor,run_add]
  apply (Apart.transport (inverseRotation (run s T).dir) (negPoint (run s T).pos)).mp
  rw [run_add,run_add,←Ripple.Fibre.canonical_coordinate,←Ripple.Fibre.canonical_coordinate,
    hc,offsets.1,offsets.2]
  exact .inl ⟨rfl,by decide⟩

theorem Tight.nonstandard (h : Tight s) (hs : EventuallyStandard s) : False := by
  obtain ⟨T,v,_,hv⟩ := hs
  exact h _ _ (standard_pair hv)

theorem upper :
    ∃ s : State, FiniteSupport s.board ∧
      ∀ i j, ¬Apart 11 (run s i).pos (run s j).pos := by
  obtain ⟨s,hf,h⟩ := WhiteBarrier.standard_strip
  refine ⟨s,hf,?_⟩
  intro i j
  have h0 := h i
  have h1 := h j
  unfold Apart
  unfold weight at h0 h1
  omega

end LangtonsAnt.Basin.Cape
