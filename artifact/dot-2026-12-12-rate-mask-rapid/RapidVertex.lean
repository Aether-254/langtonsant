import RapidLabel

/-!
# Recover the exact accepted graph key by packing the shifted standard read bits
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

open Track.Spindle

/-- No recursion through the ant or candidate vertices. The list of
    retained indices depends only on the 104-bit reference rotation. -/
def key (j : Nat) :=
  let m := reroot base j
  Corner.Tip.pack (fun i => certifiedColor (j+(1+anchor m+i))) (Punch.Bright.remain m)

variable {l : List Bool} {j z k : Nat}

theorem identify (proof : Lock) (h : scan l=some j) (hz : Accept (shrink l) z k) :
    z=key j ∧ k=1 := by
  have hk := single proof h hz
  subst k
  refine ⟨?_,rfl⟩
  have hp := shrink_primitive (positive (scan_exact.mp h).2)
  have hr := funext (launch hp (span h) hz (placed proof h hz))
  calc
    z = Punch.Bright.encode (shrink l) (body (shrink l) z) := (self_key hz).symm
    _ = key j := by rw [Punch.Bright.encode,hr,(scan_exact.mp h).2];rfl

attribute [local irreducible] key

theorem sole (proof : Lock) (h : scan l=some j) :
    Accept (shrink l) z k ↔ z=key j ∧ k=1 := by
  refine ⟨identify proof h,?_⟩
  rintro ⟨hz,hk⟩
  obtain ⟨y,n,hy,_⟩ := joint_iff.mp (supply h)
  obtain ⟨he,hn⟩ := identify proof h hy
  rwa [hz,hk,←he,←hn]

theorem streamed (proof : Lock) (h : scan l=some j) :
    Run.stream l=some (key j,1) := by
  have hs := (Run.stream_iff l).mpr (occurs ((scans l).mp (by rw [h];rfl)))
  obtain ⟨⟨z,k⟩,he⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hz,hk⟩ := identify proof h (Run.stream_valid he)
  rw [he,hz,hk]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.identify
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.sole
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.streamed
