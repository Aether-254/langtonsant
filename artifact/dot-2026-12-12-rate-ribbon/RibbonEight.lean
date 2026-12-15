import RibbonTrack
import ReadWindows

/-!
# A single eight-arc target for the pulse converse

This module is conditional on Eight. It does not certify the finite
table, nor assume the output projection can be iterated. Instead the
same finite lookback is applied anew at every late aligned block.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

def Eight : Prop :=
  ∀ (s : State) (T : Nat), (∀ i<8, Arc s (clock T i) (kind i)) →
    ∀ i<104, readColor s (T+416+i)=standardColor (95+i)

variable {s : State} {a b c d : Int} {U : Nat}

theorem phase_windows (proof : Eight)
    (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d) :
    ∀ k≥28, ∀ i<104, readColor s (U+104*k+95+i)=standardColor (95+i) := by
  intro k hk i hi'
  have hm := track h hi (k:=k-4) (by omega)
  have hh := proof s (U+104*(k-4)+95) (fun j _ => hm j) i hi'
  rwa [show U+104*(k-4)+95+416=U+104*k+95 by omega] at hh

theorem standard (proof : Eight)
    (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d) :
    ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (U+104*29) v :=
  ReadWindows.from_windows (phase:=95) (K:=28) (U:=U) (by decide) (phase_windows proof h hi)

theorem iff_standard (proof : Eight) (hi : InkRectangle s a b c d) :
    StandardSignal s a b c d ↔ ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨U,h⟩
    exact ⟨_,standard proof h hi⟩
  rintro ⟨_,_,_,h⟩
  exact signal_of_standard h _ _ _ _

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.phase_windows
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.standard
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.iff_standard
