import RibbonSpectrumCaps

/-!
# The exact common-block Hamming identity

Each phase of a P-periodic record signal appears 104 times.
Charge one loss for every one on either side, then cancel twice
the number of coincident ones.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

open Signal

variable {s : State} {a b c d : Int} {t U P : Nat}

theorem tile (f : Nat → Bool) (P q : Nat) :
    count f 0 (P*q)=total (fun i =>
      total (fun j => if f (i+P*j) then 1 else 0) q) P := by
  rw [total_comm]
  induction q with
  | zero => rw [Nat.mul_zero,count_zero,total]
  | succ q ih =>
    rw [Nat.mul_succ,count_add,ih,total,Nat.zero_add]
    congr 1
    rw [←total_bits]
    apply total_same
    intro i
    rw [Nat.add_comm]

def weighted (s : State) (a b c d : Int) (t p P : Nat) :=
  total (fun i => if record s a b c d (t+i) then occ P (p+i) else 0) P

theorem profile (hc : SignalCycle s a b c d U P) (ht : U≤t) (p : Nat) :
    count (hitAt (record s a b c d) t p) 0 (P*104)=weighted s a b c d t p P := by
  rw [tile,weighted]
  apply total_same
  intro i
  by_cases hi : record s a b c d (t+i)=true
  · rw [ite_eq_left hi,occ_total]
    apply total_same
    intro j
    simp only [hitAt,←Nat.add_assoc,hc.iterate (show U≤t+i by omega) j,hi,Bool.true_and]
  simp only [hitAt,←Nat.add_assoc,hc.iterate (show U≤t+i by omega),Bool.eq_false_iff.mpr hi,
    Bool.false_and,Bool.false_eq_true,ite_false,total_const,Nat.mul_zero]

theorem partition (f : Nat → Bool) (t p n : Nat) :
    count (hitAt f t p) 0 n+count (extraAt f t p) 0 n=count f t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_succ,count_succ,count_succ,Nat.zero_add,hitAt,extraAt]
    cases f (t+n) <;> cases pulse (p+n) <;> simp <;> omega

theorem common (hc : SignalCycle s a b c d U P) (ht : U≤t) (p : Nat) :
    errors s a b c d t p (P*104)+2*weighted s a b c d t p P=
    4*P+104*(events s a b c d t P).length := by
  have h₁ := mass s a b c d t p (P*104)
  have h₂ := partition (record s a b c d) t p (P*104)
  rw [profile hc ht] at h₁ h₂
  have h₃ : count (record s a b c d) t (P*104)=104*(events s a b c d t P).length :=
    hc.count ht 104
  have h₄ := whole (Nat.dvd_mul_left 104 P) p
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.tile
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.profile
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.partition
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.common
