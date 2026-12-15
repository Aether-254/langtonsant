import LatchEnvelope

/-!
# Explicit double-logarithmic levels

All logarithms are integer base-two logarithms. An affine bound on
the logarithm of the cutoff gives a completely uniform occupation
threshold. The comparison board is fixed over the queried window
only; it may change from window to window.
-/
namespace LangtonsAnt.Hamming.Latch

def Sparse (n k : Nat) : Prop :=
  ∀ (c : Board) (s : State) (T : Nat), (k+1) * count (Ball c k) (run s T) n ≤ n

theorem sparse_zero (n : Nat) : Sparse n 0 := by
  intro c s T
  rw [Nat.one_mul]
  exact count_le _ _ _

theorem sparse_max {n i j : Nat} (hi : Sparse n i) (hj : Sparse n j) :
    Sparse n (max i j) := by
  rcases Nat.le_total i j with h|h
  · rw [Nat.max_eq_right h];exact hj
  · rw [Nat.max_eq_left h];exact hi

def affine (q d E n : Nat) := (q*(n.log2).log2 - E)/d

theorem affine_sparse (A : Base) {p q d E : Nat}
    (hp : A.cap ≤ 2^p) (hq : 0 < q) (hd : 0 < d)
    (h : ∀ k, (cutoff A.radius p k)^q ≤ 2^(E+d*k)) (n : Nat) :
    Sparse n (affine q d E n) := by
  let k := affine q d E n
  by_cases hk : k=0
  · rw [show affine q d E n=0 from hk]
    exact sparse_zero _
  have hn : n.log2 ≠ 0 := by
    intro hz
    simp [k,affine,hz] at hk
  have hp' : n ≠ 0 := fun he => hn (by rw [he];rfl)
  have hh : E+d*k ≤ q*(n.log2).log2 := by
    have hm : k*d ≤ q*(n.log2).log2-E := Nat.div_mul_le_self _ _
    have := Nat.mul_pos (Nat.pos_of_ne_zero hk) hd
    rw [Nat.mul_comm d]
    omega
  have hw : cutoff A.radius p k ≤ 2^(n.log2).log2 := by
    apply (Nat.pow_le_pow_iff_left (n:=q) (Nat.ne_of_gt hq)).mp
    rw [← Nat.pow_mul,Nat.mul_comm (n.log2).log2]
    exact Nat.le_trans (h k) (Nat.pow_le_pow_right (by decide) hh)
  have hu : 2^cutoff A.radius p k ≤ n :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans hw (Nat.log2_self_le hn)))
      (Nat.log2_self_le hp')
  exact fun c s T => cutoff_sparse A hp k c s T n hu

def grant (k C n : Nat) := if (k+1)*C ≤ n then k else 0

theorem grant_sparse {k C : Nat} (h : ∀ c s n, count (Ball c k) s n ≤ C) (n : Nat) :
    Sparse n (grant k C n) := by
  unfold grant
  split
  · rename_i hm
    exact fun c s T => Nat.le_trans (Nat.mul_le_mul_left _ (h c (run s T) n)) hm
  · exact sparse_zero n

end LangtonsAnt.Hamming.Latch
