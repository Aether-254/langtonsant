import GaugeWheel

/-!
# The literal primitive standard record word
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

/-- The origin is the certified standard turn phase. These are *departure*
    ticks, not the arrival times of new sites. -/
def base : List Bool := (List.range 104).map (fun i =>
  decide (i=4 ∨ i=37 ∨ i=47 ∨ i=94))

theorem size : base.length=104 := by simp [base]

theorem pulse (i : Nat) : atBit base i=true ↔ Span.standardPulse i := by
  have hi : i%104<104 := Nat.mod_lt _ (by decide)
  rw [atBit,size,base,List.getElem?_map,List.getElem?_range]
  · simp [Span.standardPulse]
  exact hi

theorem prime : Primitive base := by
  refine ⟨by rw [size];decide,cyclic _,?_⟩
  intro q hq h
  have ha : Span.standardPulse (4+q) := by
    rw [←pulse,h,pulse,Span.standardPulse];omega
  have hb : Span.standardPulse (37+q) := by
    rw [←pulse,h,pulse,Span.standardPulse];omega
  rw [size]
  unfold Span.standardPulse at ha hb
  omega

theorem pattern_base {v : View} {T : Nat} :
    Pattern v T base ↔ Span.PulseFrom v.s v.a v.b v.c v.d T := by
  change (∀ i, lamp v (T+i)=atBit base i) ↔ _
  constructor
  · intro h i
    change lamp v (T+i)=true ↔ _
    rw [h,pulse]
  intro h i
  apply Bool.eq_iff_iff.mpr
  rw [pulse];exact h i

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.pulse
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.prime
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.pattern_base
