import ClassAccepted

/-!
# Separating universal signal recurrence from classifying translating words
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

/-- Every periodic trajectory admits a genuine mask in every history
    box; this direction does not require the box to enclose initial ink. -/
theorem observed {v : View} (h : PeriodicTail v.s) :
    ∃ l T, 0<List.length l ∧ Pattern v T l := by
  obtain ⟨_,_,_,hp,ht⟩ := h
  obtain ⟨_,_,hs,_⟩ := Span.event_schedule ht v.a v.b v.c v.d
  obtain ⟨l,hl,ha⟩ := Gauge.observe (v:=v) hs hp
  exact ⟨l,_,hl,ha⟩

theorem all_words :
    ConsistentWordsAreStandard ↔ ∀ l, bad l=false := by
  rw [←periodicIsStandard_iff_consistentWordsAreStandard]
  refine ⟨forbidden,?_⟩
  intro h s hs ht
  obtain ⟨v,rfl,hv⟩ := Gauge.enclosed hs
  obtain ⟨l,T,hl,ha⟩ := observed (v:=v) ht
  exact Classical.byContradiction (fun hn => Bool.false_ne_true
    ((h l).symm.trans ((individual hv hl ha).mpr hn)))

theorem masks :
    ConsistentWordsAreStandard ↔ ∀ l, Occurs l ↔ Standard l := by
  rw [all_words]
  constructor
  · exact fun h l => ⟨fun ho => Classical.byContradiction (fun hn =>
      Bool.false_ne_true ((h l).symm.trans (bad_iff.mpr ⟨ho,hn⟩))),occurs⟩
  intro h l
  apply Bool.eq_false_iff.mpr
  intro hb
  exact (bad_iff.mp hb).2 ((h l).mp (bad_iff.mp hb).1)

theorem shrink_bad (l : List Bool) : bad (shrink l)=bad l := by
  apply Bool.eq_iff_iff.mpr
  by_cases hl : 0<l.length
  · rw [bad_iff,bad_iff,shrink_occurs]
    simp only [Standard,shrink_fixed (shrink_primitive hl)]
  rw [bad_iff,bad_iff,shrink_occurs]
  simp only [Occurs,hl,false_and]

theorem primitive_masks :
    ConsistentWordsAreStandard ↔ ∀ l, Primitive l → bad l=false := by
  rw [all_words]
  refine ⟨fun h l _ => h l,?_⟩
  intro h l
  apply Bool.eq_false_iff.mpr
  intro hb
  have hp := shrink_primitive (bad_iff.mp hb).1.1
  exact Bool.false_ne_true ((h _ hp).symm.trans ((shrink_bad l).trans hb))

/-- Untagged record bits become periodic; no universal period,
    onset bound or positive rate is built into this statement. -/
def Regular : Prop := ∀ s : State, FiniteSupport s.board →
  ∀ a b c d : Int, Span.Repeats s a b c d

theorem regular :
    Regular ↔ ∀ s : State, FiniteSupport s.board → PeriodicTail s := by
  constructor
  · intro h s hs
    obtain ⟨v,rfl,hv⟩ := Gauge.enclosed hs
    exact (Span.repeats_iff hv).mp (h _ hs _ _ _ _)
  intro h s hs a b c d
  obtain ⟨_,_,_,hp,ht⟩ := h s hs
  obtain ⟨_,_,hc,_⟩ := Span.event_schedule ht a b c d
  exact ⟨_,_,hp,hc⟩

theorem conjecture :
    HighwayConjecture ↔ Regular ∧ ∀ l, Primitive l → bad l=false := by
  rw [regular,←primitive_masks,←periodicIsStandard_iff_consistentWordsAreStandard]
  constructor
  · intro h
    refine ⟨fun s hs => ?_,fun s hs _ => h s hs⟩
    obtain ⟨_,_,_,hh⟩ := h s hs
    exact ⟨_,104,_,by decide,hh.1⟩
  rintro ⟨hr,hc⟩ s hs
  exact hc s hs (hr s hs)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.observed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.all_words
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.masks
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.shrink_bad
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.primitive_masks
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.regular
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.conjecture
