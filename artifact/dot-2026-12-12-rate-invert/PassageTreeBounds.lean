import PassageClosedRate

/-!
# Analytic guarantees for the adaptive optimizer

The finite menu already includes every depth covered by the new
power threshold. All of its numerical outputs satisfy the closed-form
estimates, without relying on realization by a trajectory.
-/
namespace LangtonsAnt.FinitePassage
open Catalogue

private theorem covered {N k : Nat} (hN : depthThreshold k≤N) :
    k≤N.log2.log2+1 := by
  have he : 2^(2^(k-1))≤N :=
    Nat.le_trans (Nat.pow_le_pow_left (show 2≤8*k+2 by omega) _) hN
  have hn := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) he
  have hm := (Nat.le_log2 (Nat.ne_of_gt hn)).mpr he
  have hl := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hm
  have hk := (Nat.le_log2 (Nat.ne_of_gt hl)).mpr hm
  omega

private theorem available {N k : Nat} (hN : depthThreshold k≤N) (w : Nat) :
    (4*k+2)*adaptive N w ≤ N+1+w*deficit N k := by
  rw [Nat.mul_comm]
  apply (Nat.le_div_iff_mul_le (by omega)).mp
  exact Nat.le_trans (Nat.min_le_left _ _) (menu_le (covered hN))

theorem head_scale {N k : Nat} (hN : depthThreshold k≤N) : 4*k*headLimit N≤N :=
  threshold_one hN (available hN 4)

theorem axis_scale {N k : Nat} (hN : depthThreshold k≤N) : (4*k-2)*axisLimit N≤N :=
  threshold_pair hN (available hN 8)

private theorem old_scale (N w : Nat) : recordCharge N*adaptive N w≤N := by
  by_cases he : 0<recordCharge N
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le he).mp (adaptive_le he)
  simp [show recordCharge N=0 by omega]

theorem head_closed (N : Nat) :
    max (2*N.log2.log2) (4*treeDepth N)*headLimit N≤N := by
  rw [Nat.max_def]
  split
  · by_cases hk : 0<treeDepth N
    · exact head_scale (tree_fits hk)
    simp [show treeDepth N=0 by omega]
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) (old_scale N 4)

theorem axis_closed (N : Nat) :
    max (2*N.log2.log2) (4*treeDepth N-2)*axisLimit N≤N := by
  rw [Nat.max_def]
  split
  · by_cases hk : 0<treeDepth N
    · exact axis_scale (tree_fits hk)
    simp [show treeDepth N=0 by omega]
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) (old_scale N 8)

theorem sharp_records {s : State} {R N i : Nat}
    (h : SeedBox s R) (hn : ¬Witnessed s N) (hi : i≤N) :
    max (2*N.log2.log2) (4*treeDepth N)*(boxRadius (run s i).pos-R)≤N := by
  have hr := adaptive_box h hn hi
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (head_closed N)

theorem Span.sharp_growth {s : State} {a b : Int}
    (h : ∀ p : Point, s.board p=true → a≤p.1 ∧ p.1≤b) {T N : Nat}
    (hn : ¬Witnessed s (T+N)) :
    max (2*N.log2.log2) (4*treeDepth N-2)*(width s a b (T+N)-width s a b T)≤N := by
  have hr := adaptive_growth h hn
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (axis_closed N)

theorem threshold_examples :
    depthThreshold 1=10 ∧ depthThreshold 2=324 ∧ depthThreshold 3=456976 ∧
    depthThreshold 4=1785793904896 ∧ chargeThreshold 4=664755987758715062125461567954763776 :=
  by decide +kernel

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.head_scale
#print axioms LangtonsAnt.FinitePassage.axis_scale
#print axioms LangtonsAnt.FinitePassage.head_closed
#print axioms LangtonsAnt.FinitePassage.axis_closed
#print axioms LangtonsAnt.FinitePassage.sharp_records
#print axioms LangtonsAnt.FinitePassage.Span.sharp_growth
#print axioms LangtonsAnt.FinitePassage.threshold_examples
