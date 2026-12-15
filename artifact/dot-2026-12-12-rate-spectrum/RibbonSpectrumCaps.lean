import RibbonSpectrumLarge

/-!
# Phase-orbit occupancy at each divisor of 104

The seven representative small-gcd counts have length 104.
The only other closed enumeration is the divisors of 104.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

open Signal

variable {g P : Nat}

theorem divisors (hd : g∣104) :
    g=1 ∨ g=2 ∨ g=4 ∨ g=8 ∨ g=13 ∨ g=26 ∨ g=52 ∨ g=104 := by
  let good (k : Nat) := decide (k∣104 →
    k=1 ∨ k=2 ∨ k=4 ∨ k=8 ∨ k=13 ∨ k=26 ∨ k=52 ∨ k=104)
  have h : (List.range 105).all good=true := by decide +kernel
  have he := List.all_eq_true.mp h g (List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)))
  exact (of_decide_eq_true he) hd

theorem small (hd : g∣104) (hl : g≤4) (p : Nat) : occ g p=4 := by
  rw [occ_mod (Nat.dvd_refl g)]
  rcases divisors hd with h|h|h|h|h|h|h|h
  · subst g;rw [Nat.mod_one];decide +kernel
  · subst g
    rcases (show p%2=0 ∨ p%2=1 by omega) with he|he <;> rw [he] <;> decide +kernel
  · subst g
    rcases (show p%4=0 ∨ p%4=1 ∨ p%4=2 ∨ p%4=3 by omega) with
      he|he|he|he <;> rw [he] <;> decide +kernel
  all_goals omega

theorem flat (hp : Nat.gcd P 104≤4) (p : Nat) : occ P p=4 := by
  rw [occ_gcd]
  exact small (Nat.gcd_dvd_right P 104) hp p

theorem cap (P p : Nat) : occ P p≤max 4 (Nat.gcd P 104) := by
  by_cases hl : Nat.gcd P 104≤4
  · rw [flat hl]
    exact Nat.le_max_left _ _
  rw [occ_gcd]
  have hd := Nat.gcd_dvd_right P 104
  refine Nat.le_trans (large hd ?_ p) (Nat.le_max_right _ _)
  rcases divisors hd with h|h|h|h|h|h|h|h <;> first | omega | (rw [h];decide)

theorem cap8 (hp : ¬13∣P) (p : Nat) : occ P p≤8 := by
  have hn : ¬13∣Nat.gcd P 104 := fun h => hp (Nat.dvd_trans h (Nat.gcd_dvd_left P 104))
  apply Nat.le_trans (cap P p)
  rw [Nat.dvd_iff_mod_eq_zero] at hn
  have := divisors (Nat.gcd_dvd_right P 104)
  omega

theorem cap26 (hp : ¬52∣P) (p : Nat) : occ P p≤26 := by
  have hn : ¬52∣Nat.gcd P 104 := fun h => hp (Nat.dvd_trans h (Nat.gcd_dvd_left P 104))
  apply Nat.le_trans (cap P p)
  rw [Nat.dvd_iff_mod_eq_zero] at hn
  have := divisors (Nat.gcd_dvd_right P 104)
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.divisors
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.small
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.flat
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.cap
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.cap8
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.cap26
