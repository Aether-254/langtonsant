import RibbonLensScores

/-!
# Exactly which 101 scores are used

For each residue modulo four the sum of its 26 costs is
n+24A. Phases 0 through 100 include the entire zero class and
all but the last member of each other class. Thus they recover
the three omitted scores. No arbitrary-subset claim is needed.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

def rail (b : Bool) (r : Nat) := total (fun i => price b (r+4*i)) 26

theorem rail_price (b : Bool) (r : Nat) :
    rail b r=1+24*(if b then 1 else 0) := by
  let f (i : Nat) := b != pulse (r%4+4*i)
  have hh (i : Nat) : f (i+26)=f i := by
    unfold f
    rw [Nat.mul_add,←Nat.add_assoc,pulse_lag (by decide : 104∣4*26)]
  have he : rail b r=rail b (r%4) := by
    have hx := count_cycle _ hh (r/4)
    rw [←total_bits,←total_bits] at hx
    simpa only [rail,price,f,Nat.mul_add 4 (r/4),←Nat.add_assoc,Nat.mod_add_div,
      Nat.zero_add] using hx
  rw [he]
  rcases (show r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3 by omega) with
    h|h|h|h <;> rw [h] <;> cases b <;> decide +kernel

theorem column (f : Nat → Bool) (n r : Nat) :
    total (fun i => cost f n (r+4*i)) 26=n+24*count f 0 n := by
  induction n with
  | zero =>
    change total (fun _ => 0) 26=0
    rw [total_const]
  | succ n ih =>
    have hh (i : Nat) : cost f (n+1) (r+4*i)=cost f n (r+4*i)+price (f n) (r+n+4*i) := by
      rw [cost_succ,Nat.add_right_comm r (4*i) n]
    rw [total_same hh,total_add,ih,count_succ,Nat.zero_add]
    have hy := rail_price (f n) (r+n)
    unfold rail at hy
    omega

variable {f g : Nat → Bool} {n : Nat}

theorem mass101 (he : ∀ p<101, cost f n p=cost g n p) :
    count f 0 n=count g 0 n := by
  have hx : total (fun i => cost f n (0+4*i)) 26=total (fun i => cost g n (0+4*i)) 26 :=
    bounded (fun i hi => he _ (by omega))
  rw [column,column] at hx
  omega

theorem fill (he : ∀ p<100, cost f n p=cost g n p) (r : Nat) (hr : r<4) :
    cost f n (r+100)+24*count g 0 n=cost g n (r+100)+24*count f 0 n := by
  have hx : total (fun i => cost f n (r+4*i)) 25=total (fun i => cost g n (r+4*i)) 25 :=
    bounded (fun i hi => he _ (by omega))
  have hf := column f n r
  have hg := column g n r
  rw [total,hx] at hf
  rw [total] at hg
  rw [show 4*25=100 by rfl] at hf hg
  omega

theorem complete (he : ∀ p<100, cost f n p=cost g n p)
    (hm : count f 0 n=count g 0 n) : ∀ p<104, cost f n p=cost g n p := by
  intro p hp
  by_cases hl : p<100
  · exact he p hl
  have hx := fill he (p-100) (by omega)
  rw [show p-100+100=p by omega,hm] at hx
  exact Nat.add_right_cancel hx

theorem prefix101 :
    (∀ p<101, cost f n p=cost g n p) ↔ Balanced (hist f n) (hist g n) :=
  ⟨fun he => full_kernel (complete (fun p hp => he p (by omega)) (mass101 he)),
    fun h p _ => h.scores p⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.rail_price
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.column
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.mass101
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.fill
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.complete
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.prefix101
