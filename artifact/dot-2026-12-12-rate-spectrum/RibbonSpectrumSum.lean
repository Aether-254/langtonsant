import RibbonGain

/-!
# Finite rectangular sums and cyclic translations

The arithmetic below works over Nat throughout. It does not use
a measured limit or a theorem about infinite series.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

open Signal

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n+f n

theorem total_same {f g : Nat → Nat} (h : ∀ i, f i=g i) (n : Nat) :
    total f n=total g n := by
  rw [funext h]

theorem total_upper {f g : Nat → Nat} (h : ∀ i, f i≤g i) (n : Nat) :
    total f n≤total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (h n)

theorem total_const (k n : Nat) : total (fun _ => k) n=n*k := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Nat.succ_mul]

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,total,ih];omega

theorem total_mul (k : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => k*f i) n=k*total f n := by
  induction n with
  | zero => rw [total,total,Nat.mul_zero]
  | succ n ih => rw [total,total,ih,Nat.mul_add]

theorem total_comm (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i => total (f i) n) m=total (fun j => total (fun i => f i j) m) n := by
  induction n with
  | zero => simp [total,total_const]
  | succ n ih => simp only [total,total_add,ih]

theorem total_bits (f : Nat → Bool) (t n : Nat) :
    total (fun i => if f (t+i) then 1 else 0) n=count f t n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih,count_succ]

theorem lag_mul {f : Nat → Nat} {m : Nat} (h : ∀ i, f (i+m)=f i) (i k : Nat) :
    f (i+m*k)=f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,h,ih]

theorem lag_gcd {f : Nat → Nat} {m n : Nat}
    (hm : ∀ i, f (i+m)=f i) (hn : ∀ i, f (i+n)=f i) :
    ∀ i, f (i+Nat.gcd m n)=f i := by
  induction m,n using Nat.gcd.induction with
  | H0 n => simpa using hn
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hm
    intro i
    rw [←lag_mul hm (i+n%m) (n/m),Nat.add_assoc,Nat.mod_add_div,hn]

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.total_upper
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.total_comm
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.total_bits
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.lag_mul
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.lag_gcd
