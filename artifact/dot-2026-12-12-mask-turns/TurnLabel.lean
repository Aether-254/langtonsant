import RunStream

/-!
# A canonical key with the right periodic reads is the unique labelled vertex
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns

open Punch.Bright RootWord

variable {m w : List Bool} {z y k : Nat}

theorem joint (hm : Primitive m) (h : Accept m z k) : Joint m (label m z k) := by
  rw [joint_iff,shrink_fixed hm]
  exact ⟨z,k,h,rfl⟩

theorem supplied (hm : Primitive m) (hw : Joint m w)
    (hp : w.length=tick (half m.length) k) :
    ∃ z, Accept m z k ∧ label m z k=w := by
  obtain ⟨z,j,hz,rfl⟩ := representative hm hw
  rw [label_size] at hp
  have hh := half_pos hm.1
  have hj : j=k := Nat.mul_left_cancel (by omega : 0<2*half m.length) hp
  subst j
  exact ⟨z,hz,rfl⟩

theorem identify (hm : Primitive m) (hw : Joint m w)
    (hp : w.length=tick (half m.length) k) (hz : encode m (body m z)=z)
    (hr : ReadPeriod (tick (half m.length) k) (readColor (body m z)))
    (ht : Timed (body m z) (stampAt m k) w) :
    Accept m z k ∧ label m z k=w := by
  obtain ⟨y,hy,rfl⟩ := supplied hm hw hp
  have hu : Timed (body m y) (stampAt m k) (label m y k) := (word_timed hy.pool hm).2
  let P := tick (half m.length) k
  have hs : 2*half m.length≤P := Nat.le_mul_of_pos_right _ hy.1.1
  have hv : ReadPeriod P (readColor (body m y)) := (pool_least hy.pool hm).2.1
  have hx (n : Nat) : readColor (body m z) n=readColor (body m y) n := by
    have he : stampAt m k≤n+P+P := by
      change P+(2*half m.length-anchor m-1)≤n+P+P
      omega
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le he
    have hh : readColor (body m z) (n+P+P)=readColor (body m y) (n+P+P) := by
      rw [hi,ht,hu]
    change ReadPeriod P (readColor (body m z)) at hr
    rwa [hr _,hr _,hv _,hv _] at hh
  have he : z=y := hz.symm.trans ((encode_eq m hx).trans (self_key hy))
  subst z
  exact ⟨hy,rfl⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.joint
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.supplied
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.identify
