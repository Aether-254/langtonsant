import Period104Bridge
import RankedSpan

namespace LangtonsAnt.Period104Certified

theorem checked_span : Period104SpanBound :=
  fun h hd => RankPorts.layerWidth_le_thirteen h hd

/-- Any 104-step translating tail on a finite-support board is standard.
The given translation need not have been specified or normalized. -/
theorem standard_of_translation {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T 104 v) :
    EventuallyStandard s :=
  period104_standard_of_span checked_span hf h

theorem standard_iff_periodic_reads {s : State} (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ T, ∀ n≥T, readColor s (n+104)=readColor s n :=
  standard_iff_read_period104_of_span checked_span hf

theorem consistent_word_unique {w : Nat → Bool} (h : ConsistentWord 104 w) :
    ∃ t<104, ∀ i, w ((t+i)%104)=standardColor i :=
  consistent104_is_cyclic_of_span checked_span h

/-- The 104-step existence formulation and the original standard-highway
conjecture are equivalent. Neither universal existence statement is proved. -/
theorem conjectures_equivalent : HighwayConjecture ↔ Period104Conjecture := by
  constructor
  · intro h s hf
    obtain ⟨T,v,hd,hh⟩ := h s hf
    exact ⟨T,v,hd,hh.1⟩
  · intro h s hf
    obtain ⟨T,v,_,hh⟩ := h s hf
    exact standard_of_translation hf hh

#print axioms standard_of_translation
#print axioms standard_iff_periodic_reads
#print axioms consistent_word_unique
#print axioms conjectures_equivalent

end LangtonsAnt.Period104Certified
