import ClassMarker

/-!
# All standard spellings occur, with exact late phase, even on the blank trajectory
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

variable {v : View} {T : Nat} {u : Point} {l : List Bool}

/-- The cutoff depends on the physical tail and prior enclosure, not
    the tested list. A sufficiently late *specified* origin fixes the
    phase, even when one passes a nonprimitive spelling. -/
theorem late (hs : StandardHighwayFrom v.s T u) :
    ∃ N≥T, ∀ A≥N, ∀ l : List Bool, 0<l.length →
      (Pattern v A l ↔ scan l=some ((A+104-T%104)%104)) := by
  obtain ⟨N,hN,hm⟩ := Span.standard_phase hs v.a v.b v.c v.d
  have hp : Span.PulseFrom v.s v.a v.b v.c v.d (T+104*N) := by
    intro i
    rw [hm _ (by omega),Span.standardPulse,Span.standardPulse];omega
  refine ⟨N,hN,fun A hA l hl => ?_⟩
  constructor
  · intro h
    apply scan_exact.mpr
    refine ⟨Nat.mod_lt _ (by decide),?_⟩
    have he := aligned hl h hp
    rwa [show (T+104*N)%104=T%104 by omega] at he
  intro he i
  change Span.record v.s v.a v.b v.c v.d (A+i)=atBit l i
  apply Bool.eq_iff_iff.mpr
  rw [hm _ (by omega),coord (scan_exact.mp he).2,expected,
    decide_eq_true_iff,Span.standardPulse]
  omega

theorem holds (hs : StandardHighwayFrom v.s T u) :
    Standard l ↔ 0<l.length ∧ ∃ U, Pattern v U l := by
  constructor
  · rintro ⟨j,hj,he⟩
    obtain ⟨N,_,hm⟩ := late (v:=v) hs
    refine ⟨positive he,T+104*N+j,(hm _ (by omega) _ (positive he)).mpr ?_⟩
    rw [show (T+104*N+j+104-T%104)%104=j by omega]
    exact scan_exact.mpr ⟨hj,he⟩
  rintro ⟨hl,U,h⟩
  exact (signal hl h).mpr (Span.signal_of_standard hs _ _ _ _)

theorem occurs (h : Standard l) : Occurs l := by
  let b : View := ⟨LangtonsAnt.blank,0,0,0,0⟩
  obtain ⟨hl,U,hp⟩ := (holds (v:=b) blank_standard).mp h
  exact ⟨hl,b,U,fun _ hf => by contradiction,hp⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.late
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.holds
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.occurs
