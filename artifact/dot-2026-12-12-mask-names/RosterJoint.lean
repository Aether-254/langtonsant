import RosterWord

/-!
# Exact paired masks and primitive read words
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord

/-- The two literal words begin at the very same physical departure. -/
def Joint (l w : List Bool) :=
  0<l.length ∧ Primitive w ∧ ∃ v T, View.Legit v ∧ Pattern v T l ∧ Timed v.s T w

/-- Index the read word relative to the stated mask onset, but permit
the early reads themselves to differ for any finite time. -/
def LateJoint (l w : List Bool) :=
  0<l.length ∧ Primitive w ∧ ∃ v T, View.Legit v ∧ Pattern v T l ∧
    ∃ A, ∀ n≥A, readColor v.s (T+n)=atBit w n

variable {l w m : List Bool} {v : View} {T n : Nat}

theorem reroot_bits (h : 0<w.length) (j : Nat) :
    atBit (reroot w j)=(fun n => atBit w (j+n)) := funext fun n => phase_bit h j n

theorem Primitive.rerooted (h : Primitive w) (j : Nat) : Primitive (reroot w j) := by
  rw [Primitive,phase_size,reroot_bits h.1]
  exact shifted_least h j

theorem pattern_advance (h : Pattern v T l) (hd : l.length∣n) :
    Pattern v (T+n) l := by
  intro i
  rw [Nat.add_right_comm T n i,Nat.add_assoc,h]
  exact (cyclic l).of_dvd hd i

theorem Joint.advance (h : Joint l w) (hd : l.length∣n) : Joint l (reroot w n) := by
  obtain ⟨hq,hw,v,T,hl,hv,hs⟩ := h
  exact ⟨hq,hw.rerooted n,v,T+n,hl,pattern_advance hv hd,hs.move hw.1 n⟩

theorem late_joint_iff : LateJoint l w ↔ Joint l w := by
  constructor
  · rintro ⟨hq,hw,v,T,hl,hv,A,hA⟩
    let j := l.length*(w.length*A)
    have hlp : l.length∣j := Nat.dvd_mul_right _ _
    have hwp : w.length∣j := by
      rw [show j=w.length*(l.length*A) from Nat.mul_left_comm _ _ _]
      exact Nat.dvd_mul_right _ _
    have hu : A≤j := Nat.le_trans (Nat.le_mul_of_pos_left A hw.1)
      (Nat.le_mul_of_pos_left _ hq)
    refine ⟨hq,hw,v,T+j,hl,pattern_advance hv hlp,fun i => ?_⟩
    rw [Nat.add_right_comm T j i,Nat.add_assoc,hA _ (by omega)]
    exact (cyclic w).of_dvd hwp i
  rintro ⟨hq,hw,v,T,hl,hv,hs⟩
  exact ⟨hq,hw,v,T,hl,hv,0,fun i _ => hs i⟩

theorem joint_shrink : Joint (shrink l) w ↔ Joint l w := by
  simp only [Joint,shrink_size,shrink_pattern]

theorem joint_bound (hm : Primitive m) (h : Pattern v T m) (hl : v.Legit)
    (hw : Primitive w) (ht : Timed v.s T w) :
    ∃ k, 0<k ∧ k≤limit (half m.length) (fee m) ∧ w.length=tick (half m.length) k := by
  have ho := original h hl hm.1
  rw [shrink_fixed hm] at ho
  obtain ⟨r,k,i,_,hk,hi,_,_,_,_,_,he,_⟩ := ho
  exact ⟨k,hk,by omega,(ht.minimal hw).unique he⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.reroot_bits
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Primitive.rerooted
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.pattern_advance
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Joint.advance
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.late_joint_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.joint_shrink
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.joint_bound
