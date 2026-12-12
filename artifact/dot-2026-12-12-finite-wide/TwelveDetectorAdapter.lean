import TwelvePassage
import WideWindowBridge

namespace LangtonsAnt.Twelve
open WideWindow

theorem Rated.aligned_sound {n k : Nat} {rows : Nat → Row} {target : Hints}
    {cost : Nat → Nat} (h : Rated n k rows target cost) (hn : 0<n)
    (hz : (rows 0).z=0) (hw : (rows 0).l.w.testBit 0 = true) :
    AlignedSound (cost 0) := by
  intro s X B N hx hf ha hg he
  obtain ⟨j,_,hj⟩ := h.embedded_before hn hz hw hx hf ha hg he
  obtain ⟨u,hu⟩ := Subband.embedded_standard hj
  exact ⟨j+u,WidthTen.standard_of_suffix hu⟩

theorem Rated.detector_thirteen {n k : Nat} {rows : Nat → Row} {target : Hints}
    {cost : Nat → Nat} (h : Rated n k rows target cost) (hn : 0<n)
    (hz : (rows 0).z=0) (hw : (rows 0).l.w.testBit 0 = true) (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ N, fast s 13 6 (cost 0+1) N = true :=
  fast_thirteen_exact s (h.aligned_sound hn hz hw)

#print axioms Rated.aligned_sound
#print axioms Rated.detector_thirteen

end LangtonsAnt.Twelve
