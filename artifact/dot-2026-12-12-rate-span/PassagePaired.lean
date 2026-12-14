import PassagePairedCharge

/-!
# Low-horizon pairing for the same record coefficient

Two separate sets of width-two keys can exist at once, one at each
end. Charge each independently and use the simultaneous flux only
for the total count of actual crossings.
-/
namespace LangtonsAnt.FinitePassage.Span

private theorem horizon {N b : Nat} (hb : 0<b) (hl : b≤N.log2.log2) :
    2^(2^b)≤N := by
  have hn : N≠0 := by intro h;subst N;simp at hl;omega
  have hm : N.log2≠0 := by intro h;rw [h,Nat.log2_zero] at hl;omega
  rw [←Nat.le_log2 hn,←Nat.le_log2 hm];exact hl

private theorem root_estimate {N r a : Nat} (h : r*r≤N) (ha : a*a≤N) : a*r≤N := by
  by_cases hr : a≤r
  · exact Nat.le_trans (Nat.mul_le_mul_right _ hr) h
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) ha

theorem paired_double {N D E F G : Nat} (h : Family N D E) (h' : Family N F G)
    (hf : 4*(E+G)≤N+1+2*(D+F)) : 2*N.log2.log2*(D+F)≤N := by
  let L := N.log2.log2
  change 2*L*_ ≤ N
  by_cases hl : 8≤L
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (depthAt_large hl))
      (charge h h' hf (charge_fits N))
  by_cases h7 : 7≤L
  · have hN : chargeThreshold 4 ≤ N := Nat.le_trans (by decide) (horizon (by decide) h7)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2*L≤4*4 by omega))
      (charge h h' hf hN)
  by_cases h6 : 6≤L
  · have hN : chargeThreshold 3 ≤ N := Nat.le_trans (by decide) (horizon (by decide) h6)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2*L≤4*3 by omega))
      (charge h h' hf hN)
  obtain ⟨r,hr,ht,hu⟩ := h.pairs
  obtain ⟨q,hq,ht',hu'⟩ := h'.pairs
  by_cases h5 : 5≤L
  · have hN : 4294967296 ≤ N := horizon (by decide) h5
    obtain ⟨u,v,h1,h2,h3⟩ := hu 10 (by decide)
    obtain ⟨w,z,h4,h5',h6'⟩ := hu' 10 (by decide)
    have hv : v≤24361803 := h2
    have hz : z≤24361803 := h5'
    have h7' := root_estimate hr (a := 1024) (by omega)
    have h8 := root_estimate hq (a := 1024) (by omega)
    rw [show L=5 by omega]
    omega
  by_cases h3 : 3≤L
  · have hN : 256≤N := horizon (by decide) h3
    by_cases h4 : 4≤L
    · have hN' : 65536≤N := horizon (by decide) h4
      have he := root_estimate hr (a := 256) (by omega)
      have hg := root_estimate hq (a := 256) (by omega)
      rw [show L=4 by omega]
      omega
    have he := root_estimate hr (a := 16) (by omega)
    have hg := root_estimate hq (a := 16) (by omega)
    rw [show L=3 by omega]
    omega
  have hs := h.singles
  have hs' := h'.singles
  by_cases h2 : 2≤L
  · have hN : 16≤N := horizon (by decide) h2
    rw [show L=2 by omega]
    omega
  by_cases h1 : 1≤L
  · have hN : 4≤N := horizon (by decide) h1
    rw [show L=1 by omega]
    omega
  rw [show L=0 by omega];simp

theorem paired {N D E F G : Nat} (h : Family N D E) (h' : Family N F G)
    (hf : 4*(E+G)≤N+1+2*(D+F)) : recordCharge N*(D+F)≤N := by
  unfold recordCharge
  rw [Nat.max_def]
  split
  · exact charge h h' hf (charge_fits N)
  · exact paired_double h h' hf

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.paired_double
#print axioms LangtonsAnt.FinitePassage.Span.paired
