import RapidName

/-!
# Read uniqueness back to the stated origin, not only at the late lock
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

variable {s : State} {T U j : Nat} {u : Point} {w : List Bool}

/-- The physical lock may be later than the observed origin. Exact
    periodicity of reads is what permits pulling its name back. -/
theorem recover (hw : Primitive w) (h : Timed s T w)
    (hs : StandardHighwayFrom s U u) (he : (U+j)%104=T%104) :
    w=name j := by
  apply Gauge.literal hw (named j)
  funext i
  let t := T+(i+w.length*(104*U))
  have ht : U≤t := by
    have hq := Nat.mul_le_mul_right (104*U) hw.1
    rw [Nat.one_mul] at hq
    dsimp [t];omega
  have hp : readColor s t=atBit w i := by
    dsimp [t];rw [h,(cyclic w).mul]
  have ha : readColor s t=standardColor (t-U) := by
    rw [←hs.2,Nat.add_sub_of_le ht]
  have hm : (t-U)%104=(j+i)%104 := by
    dsimp [t] at ht ⊢;rw [Nat.mul_left_comm] at ht ⊢;omega
  rw [←hp,ha,standardColor_eq_certifiedColor,color,
    certifiedColor,certifiedColor,hm]

/-- Supplied by the checked record theorem at the very end. -/
def Lock : Prop :=
  ∀ (v : View) (T : Nat) (l : List Bool) (j : Nat), v.Legit →
    Pattern v T l → scan l=some j →
      ∃ u, DiagonalDrift u ∧ StandardHighwayFrom v.s (T+(104-j)+104*29) u

variable {l : List Bool}

theorem label_iff (proof : Lock) (h : scan l=some j) :
    Joint l w ↔ w=name j := by
  constructor
  · rintro ⟨_,hw,v,T,hv,ha,ht⟩
    obtain ⟨u,_,hs⟩ := proof v T l j hv ha h
    have hj := (scan_exact.mp h).1
    exact recover hw ht hs (by omega)
  rintro rfl
  exact supply h

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.recover
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.label_iff
