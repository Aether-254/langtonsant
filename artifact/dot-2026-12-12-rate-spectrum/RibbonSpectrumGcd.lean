import RibbonSpectrumSum

/-!
# Reducing the 104-copy hit count to the phase gcd

For each starting residue p, occ P p counts target marks on
the 104 phases p+jP, j=0,...,103. A double summation avoids
choosing inverses in modular arithmetic.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

open Signal

def occ (P p : Nat) := count (orbit p P) 0 104

theorem occ_total (P p : Nat) :
    occ P p=total (fun j => if pulse (p+P*j) then 1 else 0) 104 := by
  simpa only [occ,Nat.zero_add,orbit] using (total_bits (orbit p P) 0 104).symm

theorem occ_104 (P p : Nat) : occ P (p+104)=occ P p := by
  rw [occ_total,occ_total]
  apply total_same
  intro i
  rw [Nat.add_right_comm,pulse_lag (Nat.dvd_refl 104)]

theorem occ_step (P p : Nat) : occ P (p+P)=occ P p := by
  have hh (j : Nat) : orbit p P (j+104)=orbit p P j := by
    rw [orbit,orbit,Nat.mul_add,←Nat.add_assoc,pulse_lag (Nat.dvd_mul_left 104 P)]
  have he := count_cycle _ hh 1
  rw [occ,occ,←he]
  simp only [count,orbit,Nat.zero_add,Nat.mul_add,Nat.mul_one,Nat.add_assoc]

theorem occ_mod {P g : Nat} (hd : g∣P) (p : Nat) : occ g p=occ g (p%P) := by
  obtain ⟨k,rfl⟩ := hd
  have h := lag_mul (lag_mul (occ_step g) · k) (p%(g*k)) (p/(g*k))
  rwa [Nat.mod_add_div] at h

theorem crossed (P Q p : Nat) :
    total (fun j => occ P (p+Q*j)) 104=total (fun i => occ Q (p+P*i)) 104 := by
  simp only [occ_total]
  rw [total_comm]
  apply total_same
  intro i
  apply total_same
  intro j
  rw [Nat.add_right_comm]

theorem occ_gcd (P p : Nat) : occ P p=occ (Nat.gcd P 104) p := by
  let g := Nat.gcd P 104
  have ha : total (fun j => occ P (p+g*j)) 104=104*occ P p := by
    rw [←total_const]
    exact total_same (lag_mul (lag_gcd (occ_step P) (occ_104 P)) p) _
  have hb : total (fun i => occ g (p+P*i)) 104=104*occ g p := by
    rw [←total_const]
    have hx : ∀ i, occ g (i+P)=occ g i := by
      obtain ⟨k,hk⟩ := Nat.gcd_dvd_left P 104
      intro i
      have he := lag_mul (occ_step g) i k
      rwa [show g*k=P from hk.symm] at he
    exact total_same (lag_mul hx p) _
  rw [crossed,hb] at ha
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<104) ha.symm

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.occ_total
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.occ_104
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.occ_step
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.occ_mod
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.crossed
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.occ_gcd
