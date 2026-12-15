import RibbonGainTarget

/-!
# Every proper phase orbit has at most half target marks

The orbit need not start at a marked phase. The proof uses a
permutation by one or three steps of a closed cycle; in particular
it covers 104 / gcd(P,104) steps for every proper gcd.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain

open Signal

variable {P K : Nat}

def orbit (p P j : Nat) := pulse (p+P*j)

theorem hit (i : Nat) : pulse i=true ↔ beat i := by
  rw [pulse,decide_eq_true_eq]
  rfl

theorem orbit_closed (hp : ¬104∣P) (hk : 104∣P*K) (p : Nat) :
    2*count (orbit p P) 0 K≤K := by
  obtain ⟨Q,_,⟨m,rfl⟩,ha⟩ := apart_shift hp
  have hr (i : Nat) : orbit p P (i+K)=orbit p P i := by
    rw [Nat.dvd_iff_mod_eq_zero] at hk
    unfold orbit pulse
    rw [Nat.mul_add,Nat.add_assoc p (P*i) (P*K) |>.symm,
        show (p+P*i+P*K)%104=(p+P*i)%104 by omega]
  have hb (n : Nat) : count (orbit p P) 0 n+count (orbit p P) m n≤n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [count_succ,count_succ,Nat.zero_add]
      split
      next h =>
        have h' : ¬orbit p P (m+n)=true := by
          rw [orbit,hit,Nat.add_comm m n,Nat.mul_add,←Nat.add_assoc]
          exact ha _ ((hit _).mp h)
        rw [ite_eq_right h']
        omega
      split <;> omega
  have hh := hb K
  rw [count_cycle _ hr m] at hh
  omega

theorem orbit_gcd (hp : Nat.gcd P 104<104) (p : Nat) :
    2*count (orbit p P) 0 (104/Nat.gcd P 104)≤104/Nat.gcd P 104 := by
  have h := Nat.mul_dvd_mul_right (Nat.gcd_dvd_left P 104) (104/Nat.gcd P 104)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right P 104)] at h
  exact orbit_closed (fun hd => Nat.ne_of_lt hp (Nat.gcd_eq_right_iff_dvd.mpr hd)) h p

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.hit
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.orbit_closed
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.orbit_gcd
