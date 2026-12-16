import GaugeWitness

/-!
# Exact covariance of the decoder and its phase stabilizer
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

open Track.Spindle

variable {l w : List Bool} {i j : Nat}

theorem shift (h : Joint l w) (i : Nat) : Joint (reroot l i) (reroot w i) := by
  obtain ⟨hl,hw,v,T,hv,ha,ht⟩ := h
  exact ⟨by rw [phase_size];exact hl,hw.rerooted i,
    v,T+i,hv,ha.forward hl i,ht.move hw.1 i⟩

theorem covariance (h : Realizable w) (i : Nat) :
    extract (reroot w i)=reroot (extract w) i := by
  rw [root (shift (primitive_mask h) i),shrink_fixed ((primitive h.1).rerooted i)]

theorem full_covariance (h : Realizable w) (i : Nat) :
    profile (reroot w i)=reroot (profile w) i :=
  ext (by rw [size,phase_size,phase_size,size]) (exact_profile (shift (produces h) i))

theorem phase_mask (h : Joint l w) (i j : Nat) :
    extract (reroot w i)=extract (reroot w j) ↔
      i%(shrink l).length=j%(shrink l).length := by
  rw [covariance (realizable h),covariance (realizable h),root h,
    Turns.phase_same (shrink_primitive h.1)]

theorem origin_eq (hw : 0<w.length) : reroot w 0=w :=
  ext (phase_size _ _) (by rw [reroot_bits hw];simp)

theorem preserve (h : Joint l w) (i : Nat) :
    Joint l (reroot w i) ↔ (shrink l).length∣i := by
  constructor
  · intro hi
    have he : extract (reroot w i)=extract (reroot w 0) := by
      rw [origin_eq h.2.1.1,root hi,root h]
    have hh := (phase_mask h i 0).mp he
    rw [Nat.zero_mod] at hh
    exact Nat.dvd_of_mod_eq_zero hh
  rintro ⟨n,rfl⟩
  exact h.rephase n

theorem shifted (h : Joint l w) (i j : Nat) :
    Joint (reroot l i) (reroot w j) ↔ i%(shrink l).length=j%(shrink l).length := by
  have ha := shift h i
  have hb := shift h j
  rw [joint,←root ha,eq_comm,phase_mask h]
  exact and_iff_right (realizable hb)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.shift
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.covariance
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.full_covariance
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.phase_mask
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.origin_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.preserve
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.shifted
