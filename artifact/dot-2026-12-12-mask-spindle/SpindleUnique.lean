import SpindleCover

/-!
# Distinct accepted vertices correspond to distinct ordered primitive read labels
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

open Punch.Bright

variable {m l : List Bool} {k z j y : Nat}

theorem self_key (h : Accept m z k) : encode m (body m z)=z := by
  obtain ⟨x,hx,rfl,_⟩ := circuit_iff.mp h.1
  exact (advance_iff.mp (hx 0)).1

theorem label_reads (hm : Primitive m) (hz : Accept m z k) (hy : Accept m y k)
    (he : label m z k=label m y k) (n : Nat) :
    readColor (body m z) n=readColor (body m y) n := by
  let p := half m.length
  let P := tick p k
  have hs : 2*p≤P := Nat.le_mul_of_pos_right _ hz.1.1
  have ht : stampAt m k≤n+P+P := by
    change P+(2*p-anchor m-1)≤n+P+P
    omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le ht
  have rz : Timed (body m z) (stampAt m k) (label m z k) := (word_timed hz.pool hm).2
  have ry : Timed (body m y) (stampAt m k) (label m y k) := (word_timed hy.pool hm).2
  have pz : RootWord.ReadPeriod P (readColor (body m z)) := (pool_least hz.pool hm).2.1
  have py : RootWord.ReadPeriod P (readColor (body m y)) := (pool_least hy.pool hm).2.1
  have hx : readColor (body m z) (n+P+P)=readColor (body m y) (n+P+P) := by
    rw [hi,rz,ry,he]
  rwa [pz _,pz _,py _,py _] at hx

theorem injective (hm : Primitive m) (hz : Accept m z k) (hy : Accept m y j)
    (he : label m z k=label m y j) : z=y ∧ k=j := by
  have hl := congrArg List.length he
  rw [label_size,label_size] at hl
  have hp := half_pos hm.1
  have hk : k=j := Nat.mul_left_cancel (by omega : 0<2*half m.length) hl
  subst j
  exact ⟨(self_key hz).symm.trans ((encode_eq m (label_reads hm hz hy he)).trans (self_key hy)),rfl⟩

theorem unique {w : List Bool} (hw : Joint l w) :
    let m := shrink l
    ∃ z k, Accept m z k ∧ label m z k=w ∧
      ∀ y j, Accept m y j → label m y j=w → y=z ∧ j=k := by
  obtain ⟨z,k,hz,he⟩ := joint_iff.mp hw
  exact ⟨z,k,hz,he,fun y j hy hf => injective (shrink_primitive hw.1) hy hz (hf.trans he.symm)⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.self_key
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.label_reads
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.injective
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.unique
