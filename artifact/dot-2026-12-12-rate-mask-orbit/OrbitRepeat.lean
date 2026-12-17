import OrbitBox

/-!
# Reobserve the identical ordered pair on the same board after a common multiple
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

open Track.Spindle

variable {v z : View} {U : Nat} {l w : List Bool}

/-- No support or legitimacy is needed for this alignment itself.
    The cutoff may depend on both actual histories. -/
theorem reobserve (he : z.s=v.s) (hw : Primitive w) (ht : Timed v.s U w)
    (hl : 0<l.length) (ha : Pattern v U l) (N : Nat) :
    ∃ k, let t := U+w.length*(l.length*k)
         N≤t ∧ Pattern z t l ∧ Timed z.s t w := by
  have hz : Timed z.s U w := he.symm ▸ ht
  obtain ⟨R,hr⟩ := Gauge.eventual (v:=z) hz hw
  let k := R+N
  have hh : k≤w.length*(l.length*k) :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ hl) (Nat.le_mul_of_pos_left _ hw.1)
  have hk : R+N=k := rfl
  refine ⟨k,by omega,?_,?_⟩
  · intro i
    rw [Nat.add_assoc,hr _ (by omega),Gauge.decode ht hw ha hl]
    rw [Nat.mul_left_comm,Nat.add_comm]
    exact (cyclic l).mul (w.length*k) i
  intro i
  rw [Nat.add_assoc,hz,Nat.add_comm _ i]
  exact (cyclic w).mul (l.length*k) i

theorem repeated (h : Joint l w) (N B : Nat) :
    ∃ v t, View.Legit v ∧ Wide v B ∧ N≤t ∧ Pattern v t l ∧ Timed v.s t w := by
  obtain ⟨hl,hw,v,U,hv,ha,ht⟩ := h
  obtain ⟨k,hn,hs,hr⟩ := reobserve (v:=v) (z:=pad v B) rfl hw ht hl ha N
  exact ⟨pad v B,_,cover hv B,wide v B,hn,hs,hr⟩

theorem has_name (h : Occurs l) : ∃ w, Joint l w := by
  obtain ⟨z,k,hz⟩ := occurs_iff.mp h
  exact ⟨_,joint_iff.mpr ⟨z,k,hz,rfl⟩⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.reobserve
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.repeated
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.has_name
