import ReturnRepeat

/-!
# First-hit periods are exact least common multiples
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord

variable {s : State} {p a k Q : Nat}

theorem Pass.period (h : Pass s p a k) : ReadPeriod (tick p k) (readColor s) :=
  fun n => (h.sound.2 n).symm

theorem Pass.matched (h : Pass s p a k) (hf : firstHit s p a=some k) (j : Nat) :
    Echo s (tick p j) ↔ k∣j := by
  constructor
  · intro he
    have hm := (he.now h.positive h.period).mod h.period
    rw [show tick p j%tick p k=tick p (j%k) from Nat.mul_mod_mul_left _ _ _] at hm
    apply Nat.dvd_of_mod_eq_zero
    by_cases hz : j%k=0
    · exact hz
    have hw := first_le (j:=j%k) hf (by omega) (fun i _ => (hm i).symm)
    exact (Nat.not_le.mpr (Nat.mod_lt j (hit_bounds hf).1) hw).elim
  intro hd
  exact ⟨0,fun n _ => h.period.of_dvd (Nat.mul_dvd_mul_left _ hd) n⟩

theorem Pass.travel (h : Pass s p a k) (hf : firstHit s p a=some k) (j : Nat) :
    Travel s (tick p j) ↔ k∣j := echo_iff.symm.trans (h.matched hf j)

theorem Pass.align (h : Pass s p a k) (hf : firstHit s p a=some k)
    (hq : LeastReadPeriod Q (readColor s)) : tick p k=Nat.lcm (2*p) Q := by
  apply Nat.dvd_antisymm
  · obtain ⟨j,hj⟩ := Nat.dvd_lcm_left (2*p) Q
    have hd := Nat.dvd_lcm_right (2*p) Q
    rw [hj] at hd ⊢
    exact Nat.mul_dvd_mul_left _ ((h.matched hf j).mp ((root_spectrum hq _).1.mpr hd))
  exact Nat.lcm_dvd (Nat.dvd_mul_right _ _) (hq.dvd h.period)

theorem Pass.has_root (h : Pass s p a k) (hf : firstHit s p a=some k) :
    ∃ Q, LeastReadPeriod Q (readColor s) ∧ tick p k=Nat.lcm (2*p) Q := by
  obtain ⟨Q,hq⟩ := exists_least_read_period h.positive h.period
  exact ⟨Q,hq,h.align hf hq⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Pass.period
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Pass.matched
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Pass.travel
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Pass.align
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Pass.has_root
