import RibbonSpectrumBias

/-!
# Exact phase average and a three-phase lower bound

For any word, summing errors over all phases pays four per zero
and one hundred per one. Three consecutive target words are
disjoint at each offset, so even this short bank carries a
positive surcharge on every actual mark.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

open Signal

def price (b : Bool) (i : Nat) : Nat := if b != pulse i then 1 else 0

theorem phase_price (b : Bool) (n : Nat) :
    total (fun p => price b (p+n)) 104=4+96*(if b then 1 else 0) := by
  let f := fun i => b != pulse i
  have hh (i : Nat) : f (i+104)=f i := by
    unfold f
    rw [pulse_lag (Nat.dvd_refl 104)]
  have hx : total (fun p => price b (p+n)) 104=count f n 104 := by
    rw [←total_bits]
    apply total_same
    intro p
    rw [Nat.add_comm]
    rfl
  rw [hx,count_cycle f hh]
  unfold f
  cases b <;> decide +kernel

theorem last_price (s : State) (a b c d : Int) (t n p : Nat) :
    errors s a b c d t p (n+1)=errors s a b c d t p n+
      price (record s a b c d (t+n)) (p+n) := by
  rw [errors_add]
  congr 1
  cases hr : record s a b c d (t+n) <;> cases ha : pulse (p+n) <;>
    simp [errors,List.range_succ,price,hr,ha]

def bill (s : State) (a b c d : Int) (t n : Nat) :=
  total (fun p => errors s a b c d t p n) 104

theorem average (s : State) (a b c d : Int) (t n : Nat) :
    bill s a b c d t n=4*n+96*(events s a b c d t n).length := by
  unfold bill
  induction n with
  | zero =>
    change total (fun _ => 0) 104=0
    rw [total_const]
  | succ n ih =>
    have hx := count_succ (record s a b c d) t n
    change (events s a b c d t (n+1)).length=(events s a b c d t n).length+_ at hx
    rw [total_same (last_price s a b c d t n),total_add,ih,phase_price,hx]
    omega

theorem three_price (b : Bool) (p : Nat) :
    (if pulse p then 1 else 0)+(if pulse (p+1) then 1 else 0)+
    (if pulse (p+2) then 1 else 0)+(if b then 1 else 0)≤
    price b p+price b (p+1)+price b (p+2) := by
  have he : ¬(pulse p=true ∧ pulse (p+1)=true) ∧
      ¬(pulse p=true ∧ pulse (p+2)=true) ∧
      ¬(pulse (p+1)=true ∧ pulse (p+2)=true) := by
    simp only [hit,beat]
    omega
  unfold price
  cases b <;> cases ha : pulse p <;> cases hb : pulse (p+1) <;> cases hc : pulse (p+2) <;>
    simp_all

theorem three (s : State) (a b c d : Int) (t p n : Nat) :
    marks p n+marks (p+1) n+marks (p+2) n+(events s a b c d t n).length≤
    errors s a b c d t p n+errors s a b c d t (p+1) n+errors s a b c d t (p+2) n := by
  unfold marks
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have hx := count_succ (record s a b c d) t n
    change (events s a b c d t (n+1)).length=(events s a b c d t n).length+_ at hx
    rw [count_succ,count_succ,count_succ,hx,last_price,last_price,last_price,
      Nat.add_right_comm p 1 n,Nat.add_right_comm p 2 n]
    have := three_price (record s a b c d (t+n)) (p+n)
    omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.phase_price
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.last_price
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.average
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.three_price
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.three
