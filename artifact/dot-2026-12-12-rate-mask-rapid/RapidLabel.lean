import RapidShift

/-!
# The one-stride return and its ordered launch-time reads
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

open Track.Spindle

variable {m l : List Bool} {z k j : Nat}

theorem placed (proof : Lock) (h : scan l=some j) (hz : Accept (shrink l) z k) :
    label (shrink l) z k=name j :=
  (label_iff proof h).mp (joint_iff.mpr ⟨z,k,hz,rfl⟩)

theorem span (h : scan l=some j) : (shrink l).length=104 := by
  rw [(scan_exact.mp h).2,phase_size,size]

theorem stride (hn : m.length=104) (k : Nat) : tick (half m.length) k=104*k := by
  rw [hn];rfl

theorem single (proof : Lock) (h : scan l=some j) (hz : Accept (shrink l) z k) :
    k=1 := by
  have he := congrArg List.length (placed proof h hz)
  rw [label_size,width,stride (span h)] at he
  omega

/-- The mask origin is at the stamp time, not the initial point of
    the ticket. For k=1 the stamp is 208−(anchor m+1). -/
theorem offset (hn : m.length=104) (hz : Accept m z 1) :
    stampAt m 1+(1+anchor m)=208 := by
  have ha := (anchor_data hz.2.1).1
  have hp : 2*half m.length=104 := by rw [hn];rfl
  change tick (half m.length) 1+(2*half m.length-anchor m-1)+(1+anchor m)=208
  rw [stride hn]
  omega

theorem launch (hp : Primitive m) (hn : m.length=104) (hz : Accept m z 1)
    (he : label m z 1=name j) (i : Nat) :
    readColor (body m z) i=certifiedColor (j+(1+anchor m+i)) := by
  have hr : RootWord.ReadPeriod (tick (half m.length) 1) (readColor (body m z)) :=
    (pool_least hz.pool hp).2.1
  rw [stride hn] at hr
  have ht : Timed (body m z) (stampAt m 1) (label m z 1) :=
    (word_timed hz.pool hp).2
  have ho := offset hn hz
  have hh : i+104*1*2=stampAt m 1+(1+anchor m+i) := by omega
  rw [←hr.mul 2 i,hh,ht,he,color]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.placed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.span
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.stride
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.single
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.offset
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.launch
