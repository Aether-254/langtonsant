import RibbonSpectrumCommon

/-!
# Exact loss and lower bounds on the synchronized block

For the P-tick mass A the three expressions for the 104P-tick
error are 4P+96A (exact), 4P+88A and 4P+52A (lower bounds).
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

open Signal

variable {s : State} {a b c d : Int} {t U P k : Nat}

theorem weighted_le (h : ∀ i, occ P i≤k)
    (s : State) (a b c d : Int) (t p : Nat) :
    weighted s a b c d t p P≤k*(events s a b c d t P).length := by
  change _≤k*count (record s a b c d) t P
  rw [weighted,←total_bits,←total_mul]
  apply total_upper
  intro i
  split
  · simpa using h (p+i)
  simp

theorem weighted_eq (h : ∀ i, occ P i=k)
    (s : State) (a b c d : Int) (t p : Nat) :
    weighted s a b c d t p P=k*(events s a b c d t P).length := by
  change _=k*count (record s a b c d) t P
  rw [weighted,←total_bits,←total_mul]
  apply total_same
  intro i
  split
  · simpa using h (p+i)
  simp

theorem exact4 (hc : SignalCycle s a b c d U P) (ht : U≤t)
    (hd : Nat.gcd P 104≤4) (p : Nat) :
    errors s a b c d t p (P*104)=4*P+96*(events s a b c d t P).length := by
  have := weighted_eq (flat hd) s a b c d t p
  have := common hc ht p
  omega

theorem lower13 (hc : SignalCycle s a b c d U P) (ht : U≤t)
    (hd : ¬13∣P) (p : Nat) :
    4*P+88*(events s a b c d t P).length≤errors s a b c d t p (P*104) := by
  have := weighted_le (cap8 hd) s a b c d t p
  have := common hc ht p
  omega

theorem lower52 (hc : SignalCycle s a b c d U P) (ht : U≤t)
    (hd : ¬52∣P) (p : Nat) :
    4*P+52*(events s a b c d t P).length≤errors s a b c d t p (P*104) := by
  have := weighted_le (cap26 hd) s a b c d t p
  have := common hc ht p
  omega

theorem strict52 (hc : SignalCycle s a b c d U P) (ht : U≤t)
    (hd : ¬52∣P) (p : Nat) :
    4*P+52≤errors s a b c d t p (P*104) := by
  have hp : 0<P := Nat.pos_of_ne_zero (fun hq => hd (hq ▸ Nat.dvd_zero 52))
  have := hc.positive hp ht
  have := lower52 hc ht hd p
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.weighted_le
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.weighted_eq
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.exact4
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.lower13
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.lower52
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.strict52
