import RibbonLensKernel

/-!
# Hamming scores and the residue histogram of a binary word

For an n-tick word f, hist f n counts true indices by residue
modulo 104. The output is a row on Nat. The Hamming distance
cost f n p includes the population term count f 0 n.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

def hist (f : Nat → Bool) (n x : Nat) :=
  count (fun i => f i && decide (i%104=x%104)) 0 n

def cost (f : Nat → Bool) (n p : Nat) :=
  count (fun i => f i != pulse (p+i)) 0 n

def bit (i x : Nat) : Nat := if i%104=x%104 then 1 else 0

theorem row_hist (f : Nat → Bool) (n : Nat) : Row (hist f n) := by
  intro i
  simp only [hist,show (i+104)%104=i%104 by omega]

theorem bit_sum (i : Nat) : total (bit i) 104=1 := by
  have hh (n : Nat) (hn : n≤104) :
      total (bit i) n=if i%104<n then 1 else 0 := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total,ih (by omega),bit,Nat.mod_eq_of_lt (by omega : n<104)]
      split <;> split <;> split <;> omega
  rw [hh 104 (Nat.le_refl _),ite_eq_left (by omega)]

theorem hist_succ (f : Nat → Bool) (n i : Nat) :
    hist f (n+1) i=hist f n i+(if f n then bit n i else 0) := by
  rw [hist,hist,count_succ,Nat.zero_add]
  cases f n <;> simp [bit]

theorem hist_sum (f : Nat → Bool) (n : Nat) :
    total (hist f n) 104=count f 0 n := by
  induction n with
  | zero =>
    change total (fun _ => 0) 104=0
    rw [total_const]
  | succ n ih =>
    rw [total_same (hist_succ f n),total_add,ih,count_succ,Nat.zero_add]
    cases f n <;> simp [bit_sum,total_const]

theorem overlap {p x : Nat} (hp : (p+x)%104=0) (i : Nat) :
    (if pulse (p+i) then 1 else 0)=stencil (bit i) x := by
  have he (d : Nat) (hd : d<104) :
      bit i (x+d)=(if (p+i)%104=d then 1 else 0) := by
    unfold bit
    split <;> split <;> omega
  have hz := he 0 (by decide)
  rw [Nat.add_zero] at hz
  rw [stencil,hz,he 14 (by decide),he 47 (by decide),he 57 (by decide)]
  split <;> rename_i h
  · rw [hit,beat] at h
    rcases h with h|h|h|h <;> rw [h] <;> decide
  rw [hit,beat] at h
  simp [show (p+i)%104≠0 by omega, show (p+i)%104≠14 by omega,
    show (p+i)%104≠47 by omega,show (p+i)%104≠57 by omega]

theorem population (f : Nat → Bool) (n : Nat) {p x : Nat} (hp : (p+x)%104=0) :
    cost f n p+2*stencil (hist f n) x=marks p n+count f 0 n := by
  unfold cost marks stencil
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count_succ,hist_succ,Nat.zero_add]
    have hh := overlap hp n
    unfold stencil at hh
    cases f n <;> cases ha : pulse (p+n) <;> simp [ha] at hh <;> simp <;> omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.row_hist
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.bit_sum
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.hist_succ
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.hist_sum
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.overlap
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.population
