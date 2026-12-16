import QuietPascalReflect

/-!
# Four equally spaced channels

There are r=n%4 channels with q+1 slots and 4−r with q=n/4.
For any weight depending only on the number of slots the product
therefore has a closed form independent of phase and starting time.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePascal
open HueDecode (Clock Counts)
open HueBallot (product)

def stagger (f : Nat → Nat) (n : Nat) :=
  (f (n/4))^(4-n%4)*(f (n/4+1))^(n%4)

def cap (n : Nat) := stagger center n

theorem factor (f : Nat → Nat) {n k : Nat} (h : n/4≤k ∧ k≤(n+3)/4) :
    f k=(f (n/4))^(n/4+1-k)*(f (n/4+1))^(k-n/4) := by
  have hh : k=n/4 ∨ k=n/4+1 := by omega
  rcases hh with rfl|rfl <;> simp

theorem grouped (f : Nat → Nat) {n i j k l : Nat} (ht : i+j+k+l=n)
    (hi : n/4≤i ∧ i≤(n+3)/4) (hj : n/4≤j ∧ j≤(n+3)/4)
    (hk : n/4≤k ∧ k≤(n+3)/4) (hl : n/4≤l ∧ l≤(n+3)/4) :
    f i*f j*f k*f l=stagger f n := by
  have hu : 4-n%4=(n/4+1-i)+(n/4+1-j)+(n/4+1-k)+(n/4+1-l) := by omega
  have hv : n%4=(i-n/4)+(j-n/4)+(k-n/4)+(l-n/4) := by omega
  rw [factor f hi,factor f hj,factor f hk,factor f hl,stagger,hu,hv]
  simp only [Nat.pow_add]
  ac_rfl

theorem braid (o : Clock) (a n : Nat) (f : Nat → Nat) :
    product (fun C => f (HueBallot.slots o a n C))=stagger f n :=
  grouped f (HueBallot.partition o a n)
    (HueBallot.sizes _ _ _ _) (HueBallot.sizes _ _ _ _) (HueBallot.sizes _ _ _ _) (HueBallot.sizes _ _ _ _)

theorem monotone {A B : Counts} (h : ∀ C, A C≤B C) : product A≤product B :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (h _) (h _)) (h _)) (h _)

end LangtonsAnt.BlackCountBound.Sluice.HuePascal
