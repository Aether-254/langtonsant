import GalleryLevel

/-!
# Window-adaptive coding and mean Hamming distortion

A nonnegative integer error at a tick is admissible if *some* entry
of the library matches the snapshot up to that many cells. There is
no causality condition on the selected index or on how the library
itself is chosen. Only its size and its use throughout the same window
matter.
-/
namespace LangtonsAnt.Hamming.Gallery
open Latch

def Fits (cs : List Board) (s : State) (T n : Nat) (err : Nat → Nat) : Prop :=
  ∀ i < n, Close cs (err i) (run s (T+i))

theorem outside {cs : List Board} {s : State} {T n : Nat} {err : Nat → Nat}
    (h : Fits cs s T n err) (k : Nat) :
    (k+1) * (n-count (Close cs k) (run s T) n) ≤ ((List.range n).map err).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (fun i hi => h i (by omega))
    rw [count_step,List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_singleton,List.sum_singleton]
    split
    · rw [Nat.add_sub_add_right];omega
    · rename_i hn
      have hl : k+1 ≤ err n := by
        apply Nat.lt_of_not_le
        intro he
        obtain ⟨c,hc,xs,hl,hx⟩ := h n (by omega)
        apply hn
        rw [← run_add]
        exact ⟨c,hc,xs,Nat.le_trans hl he,hx⟩
      have he := count_le (Close cs k) (run s T) n
      rw [show n+1-(count (Close cs k) (run s T) n+0)=n-count (Close cs k) (run s T) n+1
        by omega,Nat.mul_succ]
      omega

theorem mean {m n k : Nat} (ht : Thin m n k) {cs : List Board} (hc : cs.length ≤ 2^m)
    {s : State} {T : Nat} {err : Nat → Nat} (h : Fits cs s T n err) :
    k*n ≤ ((List.range n).map err).sum := by
  have hs := ht cs hc s T
  refine Nat.le_trans ?_ (outside h k)
  rw [Nat.mul_sub_left_distrib,Nat.succ_mul]
  omega

theorem level_mean {w : Nat} {cs : List Board} (hc : cs.length ≤ 2^allowance w)
    {s : State} {T n : Nat} {err : Nat → Nat} (h : Fits cs s T n err) :
    level w n*n ≤ ((List.range n).map err).sum := mean (level_thin w n) hc h

theorem half_mean {cs : List Board} {n : Nat} (hc : cs.length ≤ 2^(2^((n.log2).log2/2)))
    {s : State} {T : Nat} {err : Nat → Nat} (h : Fits cs s T n err) :
    level ((n.log2).log2/2) n*n ≤ ((List.range n).map err).sum := mean (half n) hc h

theorem quota {cs : List Board} {s : State} {T n : Nat} {err : Nat → Nat}
    (h : Fits cs s T n err) {k : Nat} (hl : ((List.range n).map err).sum ≤ k*n) :
    n ≤ (k+1) * count (Close cs k) (run s T) n := by
  have ht := Nat.le_trans (outside h k) hl
  rw [Nat.mul_sub_left_distrib,Nat.succ_mul] at ht
  omega

/-- An upper bound on the *mean* error suffices; no bound on
the worst tick of the window is assumed. -/
theorem mean_covering (A : Base) {cs : List Board} {s : State} {T n : Nat} {err : Nat → Nat}
    (h : Fits cs s T n err) {k : Nat} (hl : ((List.range n).map err).sum ≤ k*n) :
    n ≤ (coeff A k * cs.length * (2*(k+1)))^degree A.radius k := by
  have ht := quota h hl
  have hm := estimate A cs k s T n (2*(k+1)) (by omega)
  rw [Nat.mul_assoc] at hm
  omega

theorem mean_bits (A : Base) {p : Nat} (hp : A.cap ≤ 2^p) {cs : List Board} {m : Nat}
    (hc : cs.length ≤ 2^m) {s : State} {T n : Nat} {err : Nat → Nat}
    (h : Fits cs s T n err) {k : Nat} (hl : ((List.range n).map err).sum ≤ k*n) :
    n.log2 ≤ (budget p k + m) * degree A.radius k := by
  by_cases hn : n=0
  · subst n;exact Nat.zero_le _
  have he : coeff A k * cs.length * (2*(k+1)) ≤ 2^(budget p k + m) := by
    rw [Nat.mul_right_comm (coeff A k),Nat.pow_add]
    exact Nat.mul_le_mul (coeff_budget A hp k) hc
  apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.log2_self_le hn) (Nat.le_trans (mean_covering A h hl)
    (Nat.pow_le_pow_left he _))

theorem seven_bits {cs : List Board} {m : Nat} (hc : cs.length ≤ 2^m)
    {s : State} {T n : Nat} {err : Nat → Nat}
    (h : Fits cs s T n err) (hl : ((List.range n).map err).sum ≤ 7*n) :
    n.log2 ≤ m+56 := by
  by_cases hn : n=0
  · subst n;exact Nat.zero_le _
  have he : n ≤ 8*(cs.length*7189549636383720) :=
    Nat.le_trans (quota h hl) (Nat.mul_le_mul_left _ (direct seed cs s T n))
  apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
  rw [Nat.pow_add]
  refine Nat.le_trans (Nat.log2_self_le hn) ?_
  omega

end LangtonsAnt.Hamming.Gallery
