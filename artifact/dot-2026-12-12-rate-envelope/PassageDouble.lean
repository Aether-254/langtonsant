import PassageTally

/-!
# Uniform log-log bound at small and large horizons

The explicit fourfold estimate is asymptotically stronger. Low depths
are covered separately here, giving a positive twice-log-log coefficient
already at N=4, with no hidden lower bound on N.
-/
namespace LangtonsAnt.FinitePassage

private theorem two_le_pow (j : Nat) : 2*j≤2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    by_cases h : j=0
    · subst j;decide
    rw [Nat.pow_succ]
    omega

private theorem log_gap {L : Nat} (hl : 10≤L) : L.log2+7≤L := by
  have he : L<2^(L-6) := by
    induction hl with
    | refl => decide
    | @step L h ih =>
      change 10≤L at h
      rw [Nat.succ_sub (show 6≤L by omega),Nat.pow_succ]
      omega
  have := (Nat.log2_lt (show L≠0 by omega)).mpr he
  omega

theorem depthAt_large {L : Nat} (hl : 8≤L) : 2*L ≤ 4*depthAt L := by
  by_cases h : 10≤L
  · have hg := log_gap h
    have ht := Nat.le_trans (two_le_pow (L.log2+3).log2)
      (Nat.log2_self_le (show L.log2+3≠0 by omega))
    unfold depthAt
    omega
  have : L=8 ∨ L=9 := by omega
  rcases this with rfl|rfl <;> decide

private theorem horizon_le {N b : Nat} (hb : 0<b) (hl : b≤N.log2.log2) :
    2^(2^b)≤N := by
  have hn : N≠0 := by intro h;subst N;simp at hl;omega
  have hm : N.log2≠0 := by intro h;rw [h,Nat.log2_zero] at hl;omega
  rw [←Nat.le_log2 hn,←Nat.le_log2 hm];exact hl

private theorem six_or_eight {r R N : Nat}
    (h1 : r*r≤N) (h2 : 10*R≤N+9+4*r) (hN : 256≤N) :
    6*R ≤ N ∧ (65536≤N → 8*R≤N) := by
  have hr : r≤32 ∨ 32*r≤N := by
    by_cases h : r≤32
    · exact Or.inl h
    exact Or.inr (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h1)
  omega

/-- A uniform bound twelve times stronger than L·R ≤ 6N, including all
smaller record times i, with L evaluated at the prescribed horizon N. -/
theorem double_reach {s : State} {A : Int} {i N : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (hi : i≤N) :
    2*N.log2.log2*reach s A i ≤ N := by
  let L := N.log2.log2
  change 2*L*_ ≤ N
  by_cases hl : 8≤L
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (depthAt_large hl)) (fourfold_reach h₀ hw hd hi)
  by_cases h7 : 7≤L
  · have hN : chargeThreshold 4 ≤ N := Nat.le_trans (by decide) (horizon_le (by decide) h7)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2*L≤4*4 by omega))
      (charge_reach h₀ hw hd hi hN)
  by_cases h6 : 6≤L
  · have hN : chargeThreshold 3 ≤ N := Nat.le_trans (by decide) (horizon_le (by decide) h6)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2*L≤4*3 by omega))
      (charge_reach h₀ hw hd hi hN)
  by_cases h5 : 5≤L
  · have hN : 4294967296 ≤ N := horizon_le (by decide) h5
    obtain ⟨u,v,hu,hv,hr⟩ := adjusted_reach h₀ hw hd hi (show 3≤10 by decide)
    have hv' : v≤24361803 := hv
    rw [show L=5 by omega]
    omega
  obtain ⟨ha,r,hr,hb⟩ := small_depth_reach h₀ hw hd hi
  by_cases h4 : 4≤L
  · have hN : 65536≤N := horizon_le (by decide) h4
    rw [show L=4 by omega]
    exact (six_or_eight (Nat.le_trans hr hi) (Nat.le_trans hb (by omega)) (by omega)).2 hN
  by_cases h3 : 3≤L
  · have hN : 256≤N := horizon_le (by decide) h3
    rw [show L=3 by omega]
    exact (six_or_eight (Nat.le_trans hr hi) (Nat.le_trans hb (by omega)) hN).1
  by_cases h2 : 2≤L
  · have hN : 16≤N := horizon_le (by decide) h2
    rw [show L=2 by omega]
    omega
  by_cases h1 : 1≤L
  · have hN : 4≤N := horizon_le (by decide) h1
    rw [show L=1 by omega]
    omega
  rw [show L=0 by omega];simp

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.depthAt_large
#print axioms LangtonsAnt.FinitePassage.double_reach
