import GalleryCount
import LatchInverse

/-!
# Trading index bits for dyadic height

A library of cardinality at most 2^m adds m bits to the logarithmic
cutoff. A factor 2^w of slack in that cutoff costs w levels in the
integer double logarithm. It may buy a much larger index budget.
-/
namespace LangtonsAnt.Hamming.Gallery
open Latch

def Thin (m n k : Nat) : Prop :=
  ∀ cs : List Board, cs.length ≤ 2^m → ∀ (s : State) (T : Nat),
    (k+1) * count (Close cs k) (run s T) n ≤ n

theorem thin_zero (m n : Nat) : Thin m n 0 := by
  intro cs _ s T
  rw [Nat.one_mul]
  exact count_le _ _ _

theorem thin_max {m n i j : Nat} (hi : Thin m n i) (hj : Thin m n j) :
    Thin m n (max i j) := by
  rcases Nat.le_total i j with h|h
  · rw [Nat.max_eq_right h];exact hj
  · rw [Nat.max_eq_left h];exact hi

theorem coefficient (A : Base) {p w m H : Nat} (hp : A.cap ≤ 2^p)
    (hm : p+5+m ≤ 2^w*(H+5)) (k : Nat) {cs : List Board} (hc : cs.length ≤ 2^m) :
    coeff A k * cs.length * (2*(k+1)) ≤ 2^(2^w * budget H k) := by
  rw [Nat.mul_right_comm (coeff A k)]
  refine Nat.le_trans (Nat.mul_le_mul (coeff_budget A hp k) hc) ?_
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  let j := (162*k+k*k)/32
  have hj : j ≤ 2^w*j := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  change p+5+j+m ≤ 2^w*(H+5+j)
  rw [Nat.mul_add]
  omega

theorem cutoff_thin (A : Base) {p w m H k n : Nat} (hp : A.cap ≤ 2^p)
    (hm : p+5+m ≤ 2^w*(H+5)) (hn : 2^(2^w * cutoff A.radius H k) ≤ n) :
    Thin m n k := by
  intro cs hc s T
  rw [cutoff,← Nat.mul_assoc,Nat.pow_mul] at hn
  exact sparse A cs k s T n (k+1)
    (Nat.le_trans (Nat.pow_le_pow_left (coefficient A hp hm k hc) _) hn)

def threshold (w q d E n : Nat) := (q*((n.log2).log2-w)-E)/d

theorem threshold_thin (A : Base) {p w m H q d E : Nat}
    (hp : A.cap ≤ 2^p) (hm : p+5+m ≤ 2^w*(H+5))
    (hq : 0 < q) (hd : 0 < d)
    (h : ∀ k, (cutoff A.radius H k)^q ≤ 2^(E+d*k)) (n : Nat) :
    Thin m n (threshold w q d E n) := by
  let k := threshold w q d E n
  by_cases hk : k=0
  · rw [show threshold w q d E n=0 from hk]
    exact thin_zero _ _
  have hw : w < (n.log2).log2 := by
    apply Nat.lt_of_not_ge
    intro hh
    simp [k,threshold,Nat.sub_eq_zero_of_le hh] at hk
  have hn : n.log2 ≠ 0 := by
    intro hz
    simp [hz] at hw
  have hp' : n ≠ 0 := fun he => hn (by rw [he];rfl)
  have hh : E+d*k ≤ q*((n.log2).log2-w) := by
    have hdv : k*d ≤ q*((n.log2).log2-w)-E := Nat.div_mul_le_self _ _
    have := Nat.mul_pos (Nat.pos_of_ne_zero hk) hd
    rw [Nat.mul_comm d]
    omega
  have hc : cutoff A.radius H k ≤ 2^((n.log2).log2-w) := by
    apply (Nat.pow_le_pow_iff_left (n:=q) (Nat.ne_of_gt hq)).mp
    rw [← Nat.pow_mul,Nat.mul_comm ((n.log2).log2-w)]
    exact Nat.le_trans (h k) (Nat.pow_le_pow_right (by decide) hh)
  have hu := Nat.mul_le_mul_left (2^w) hc
  rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hw)] at hu
  exact cutoff_thin A hp hm
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans hu (Nat.log2_self_le hn)))
      (Nat.log2_self_le hp'))

end LangtonsAnt.Hamming.Gallery
