import RibbonLensHistogram

/-!
# Kernel of the full 104-phase Hamming observation

The total errors first determine the total true population. After
it cancels, the complete vector determines precisely the histogram
up to a four-periodic zero-sum difference.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

variable {f g : Nat → Bool} {n : Nat}

theorem cost_succ (f : Nat → Bool) (n p : Nat) :
    cost f (n+1) p=cost f n p+price (f n) (p+n) := by
  rw [cost,cost,count_succ,Nat.zero_add,price]

theorem cost_sum (f : Nat → Bool) (n : Nat) :
    total (cost f n) 104=4*n+96*count f 0 n := by
  induction n with
  | zero =>
    change total (fun _ => 0) 104=0
    rw [total_const]
  | succ n ih =>
    rw [total_same (cost_succ f n),total_add,ih,phase_price,count_succ,Nat.zero_add]
    omega

theorem same_mass (he : ∀ p<104, cost f n p=cost g n p) :
    count f 0 n=count g 0 n := by
  have h := bounded he
  rw [cost_sum,cost_sum] at h
  omega

theorem full_kernel (he : ∀ p<104, cost f n p=cost g n p) :
    Balanced (hist f n) (hist g n) := by
  apply (stencil_iff (row_hist _ _) (row_hist _ _)).mp
  intro x
  let p := (104-x%104)%104
  have hp : (p+x)%104=0 := by unfold p;omega
  have ha := population f n hp
  have hb := population g n hp
  rw [he p (by unfold p;omega),same_mass he] at ha
  omega

theorem Balanced.scores (h : Balanced (hist f n) (hist g n)) (p : Nat) :
    cost f n p=cost g n p := by
  have hx := sum_stencil_eq (row_hist _ _) (row_hist _ _) h.stencils
  rw [hist_sum,hist_sum] at hx
  let x := (104-p%104)%104
  have hp : (p+x)%104=0 := by unfold x;omega
  have ha := population f n hp
  have hb := population g n hp
  rw [h.stencils x,hx] at ha
  omega

theorem full_iff :
    (∀ p<104, cost f n p=cost g n p) ↔ Balanced (hist f n) (hist g n) :=
  ⟨full_kernel,fun h p _ => h.scores p⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.cost_sum
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.same_mass
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.full_kernel
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.Balanced.scores
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.full_iff
