import RosterPool

/-!
# Every retained pair realizes its own primitive motion and the full requested word
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord

variable {m l : List Bool} {r k : Nat}

theorem pool_sound (h : (r,k)∈pool m) :
    let p := half m.length
    let a := fee m
    let f := seed p a r
    let P := tick p k
    0<m.length ∧ 0<k ∧ k≤limit p a ∧
      firstHit f.toState p a=some k ∧ Pass f.toState p a k ∧
      Pattern (boxed f) (P+(2*p-anchor m-1)) m := by
  obtain ⟨hm,_,_,_,ha⟩ := pool_iff.mp h
  obtain ⟨hf,hp,hv⟩ := attempt_iff.mp ha
  obtain ⟨hb,hu,_⟩ := hit_bounds hf
  have hd := (anchor_data hm).1
  have he : m.length∣tick (half m.length) k :=
    Nat.dvd_trans (half_dvd _) (Nat.dvd_mul_right _ _)
  exact ⟨List.length_pos_of_mem hm,hb,hu,hf,hp,hv.sound hd hp.positive he hp.sound.1⟩

theorem pool_least (h : (r,k)∈pool m) (hl : Primitive m) :
    LeastReadPeriod (tick (half m.length) k) (readColor (chosen m r)) := by
  obtain ⟨_,_,_,hf,hp,hv⟩ := pool_sound h
  obtain ⟨Q,hq,he⟩ := hp.has_root hf
  have hr : Echo (chosen m r) Q := ⟨0,fun n _ => hq.2.1 n⟩
  rw [he,Nat.lcm_eq_right (hl.aligned hv hr)]
  exact hq

theorem pool_witness (h : (r,k)∈pool (shrink l)) :
    let m := shrink l
    let p := half m.length
    let f := seed p (fee m) r
    let P := tick p k
    let w := vector f.toState 0 P
    0<l.length ∧ (boxed f).Legit ∧ Pattern (boxed f) (P+(2*p-anchor m-1)) l ∧
      HighwayFrom f.toState 0 P w ∧ LeastReadPeriod P (readColor f.toState) ∧
      Minimal f.toState P := by
  obtain ⟨hm,_,_,_,hp,hv⟩ := pool_sound h
  have hq := (shrink_size l).mp hm
  have he := pool_least h (shrink_primitive hq)
  exact ⟨hq,boxed_legit _,shrink_pattern.mp hv,hp.sound.1,he,minimal he⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.pool_sound
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.pool_least
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.pool_witness
