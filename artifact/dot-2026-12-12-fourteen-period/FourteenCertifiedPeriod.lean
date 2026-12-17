import FourteenPeriod
import FourteenCertifiedSpan

/-!
# Period obstruction from the accepted width-fifteen strip theorem

The layer hypothesis refers to the word's own frame, with no
hypothesis about the placement of the marks in its finite realization.
-/

namespace LangtonsAnt.Fourteen.Certified

variable {P : Nat} {w : Nat → Bool}

theorem period_sound : Period.Sound :=
  fun {_} hf B g => span_fifteen hf B 0 (fun n _ => g n)

theorem narrow_standard (h : ConsistentWord P w) (hd : weight (wordDrift P w) = 0)
    (hw : layerWidth P w ≤ 15) : EventuallyStandard (wordRealization P w) :=
  Period.standard period_sound h hd hw

theorem narrow_period (h : ConsistentWord P w) (hd : weight (wordDrift P w) = 0)
    (hw : layerWidth P w ≤ 15) : 104 ∣ P :=
  Period.divides period_sound h hd hw

theorem wide_period (hn : ¬104 ∣ P) (h : ConsistentWord P w)
    (hd : weight (wordDrift P w) = 0) : 16 ≤ layerWidth P w :=
  Period.wide period_sound hn h hd

theorem sixteen_144 (h : ConsistentWord 144 w) (hd : wordDrift 144 w = (2,-2)) :
    16 ≤ layerWidth 144 w := Period.sixteen_144 period_sound h hd

#print axioms period_sound
#print axioms narrow_standard
#print axioms narrow_period
#print axioms wide_period
#print axioms sixteen_144
end LangtonsAnt.Fourteen.Certified
