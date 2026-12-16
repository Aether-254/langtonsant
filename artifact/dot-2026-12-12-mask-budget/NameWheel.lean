import RosterNames

/-!
# All departures at a fixed primitive record phase give distinct read rotations
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord

/-- Take one turn through the whole read word in jumps of q bits. -/
def wheel (q : Nat) (w : List Bool) :=
  (List.range (w.length/q)).map fun j => reroot w (q*j)

variable {l w u : List Bool} {i j q : Nat}

theorem Primitive.different (hw : Primitive w) (hij : i<j) (hj : j<w.length) :
    reroot w i≠reroot w j := by
  intro he
  have hs := shifted_least hw i
  have hp : ReadPeriod (j-i) (fun n => atBit w (i+n)) := by
    intro n
    change atBit w (i+(n+(j-i)))=atBit w (i+n)
    rw [show i+(n+(j-i))=j+n by omega]
    have h := congrArg atBit he
    rw [reroot_bits hw.1,reroot_bits hw.1] at h
    exact congrFun h.symm n
  have := hs.2.2 _ (by omega) hp
  omega

theorem wheel_size (q : Nat) (w : List Bool) :
    (wheel q w).length=w.length/q := by simp [wheel]

theorem wheel_eq (h : u∈wheel q w) : u.length=w.length := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact phase_size _ _

theorem wheel_distinct (hw : Primitive w) (hq : 0<q) : (wheel q w).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hh : j<w.length/q := by rwa [wheel_size] at hj
  unfold wheel at hi hj ⊢
  simp only [List.getElem_map,List.getElem_range]
  exact hw.different (Nat.mul_lt_mul_of_pos_left hij hq)
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hh hq) (Nat.mul_div_le _ _))

theorem Joint.divides (h : Joint l w) : (shrink l).length∣w.length := by
  have hm := shrink_primitive h.1
  obtain ⟨_,hw,v,T,hl,hv,ht⟩ := joint_shrink.mpr h
  have he := echo_iff.mpr (ht.minimal hw).2.1
  exact Nat.dvd_trans (half_dvd _) (hm.aligned hv he)

theorem Joint.rephase (h : Joint l w) (j : Nat) :
    Joint l (reroot w ((shrink l).length*j)) :=
  joint_shrink.mp ((joint_shrink.mpr h).advance (Nat.dvd_mul_right _ j))

theorem Joint.wheel_mem (h : Joint l w) (hu : u∈wheel (shrink l).length w) :
    u∈names l := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
  exact names_iff.mpr (h.rephase j)

theorem Joint.wheel_price (h : Joint l w) :
    (shrink l).length*(wheel (shrink l).length w).length=w.length := by
  rw [wheel_size,Nat.mul_div_cancel' h.divides]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Primitive.different
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.wheel_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.wheel_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.wheel_distinct
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Joint.divides
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Joint.rephase
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Joint.wheel_mem
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Joint.wheel_price
