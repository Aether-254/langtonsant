import DuoQuota
import DuoShape

/-!
# Finite boards for all two-site grades and additive corners

The four extremal points for the pair envelope and every nonzero
profile grade are realized at adjacent horizontal sites, starting
north at the white origin. A single seed also attains the smaller
5/24 offsets for a diagonal neighbor and a more distant target.
-/

namespace LangtonsAnt.RangePower.Root.Duo
open Phase (inside)

private def cells2 : List Point :=
  []

private def cells6 : List Point :=
  [(1,0),(1,1),(0,1)]

private def cells10 : List Point :=
  [(-1,0),(-1,-1),(1,1),(0,1),(2,-1),(2,0)]

private def cells11 : List Point :=
  [(-1,0),(-1,-1),(1,1),(0,1),(2,-1),(2,0),(1,-2),(0,-2)]

private def cells13 : List Point :=
  [(1,0),(1,1),(0,1),(-1,2),(-2,1),(-2,0),(-1,-1),(2,-1)]

private def cells17 : List Point :=
  [(-1,-1),(-1,2),(0,2),(-2,-1),(-2,-2),(-1,-3),(0,-3),(1,-2),
   (-2,0),(2,2),(2,1)]

private def cells20 : List Point :=
  [(-1,-1),(-2,1),(-2,0),(1,2),(1,3),(0,4),(-1,4),(-2,3),
   (-2,2),(1,1),(-2,-1),(-2,-2),(-1,-3),(0,-3),(1,-2)]

private def cells24 : List Point :=
  [(-1,0),(-1,-1),(1,1),(0,1),(2,-2),(3,-2),(4,-1),(4,0),
   (3,1),(2,1),(0,-2),(1,-2),(-1,1),(-2,1),(-3,0),(-3,-1),
   (-2,-2),(-1,-2),(0,3),(1,3)]

private def cells27 : List Point :=
  [(0,-1),(0,-2),(1,-2),(-1,0),(-1,-1),(1,1),(0,1),(0,2),
   (0,3),(1,3),(1,2),(2,-1),(-1,-2),(-1,-3),(0,-4),(1,-4),
   (2,-3),(2,-2),(3,1),(3,0)]

private def cells30 : List Point :=
  [(1,0),(1,1),(0,1),(2,1),(2,2),(1,2),(3,2),(3,3),
   (2,4),(1,4),(0,3),(-1,2),(-1,1),(2,-1),(-1,-2),(-1,-3),
   (0,-4),(1,-4),(2,-3),(2,-2),(-1,-1),(0,4),(-1,4),(-2,3),
   (-2,2),(3,-2),(4,-1),(4,0),(3,1)]

private def cells16 : List Point :=
  [(-1,-1),(-1,2),(0,2),(-2,-1),(-2,-2),(-1,-3),(0,-3),(1,-2),(-2,0)]

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem tier2 : Admits 2 244530 ∧ inside [O,(1,0)] (sample cells2) 2=2 :=
  realized cells2 2 (Or.inl rfl) (by decide +kernel)

private theorem tier6 : Admits 6 489060 ∧ inside [O,(1,0)] (sample cells6) 10=6 :=
  realized cells6 10 (Or.inl rfl) (by decide +kernel)

private theorem tier7 : Admits 7 529815 ∧ inside [O,(1,0)] (sample cells6) 14=7 :=
  realized cells6 14 (Or.inl rfl) (by decide +kernel)

private theorem tier10 : Admits 10 652080 ∧ inside [O,(1,0)] (sample cells10) 22=10 :=
  realized cells10 22 (Or.inl rfl) (by decide +kernel)

private theorem tier11 : Admits 11 782496 ∧ inside [O,(1,0)] (sample cells11) 33=11 :=
  realized cells11 33 (Or.inl rfl) (by decide +kernel)

private theorem tier12 : Admits 12 800280 ∧ inside [O,(1,0)] (sample cells11) 37=12 :=
  realized cells11 37 (Or.inl rfl) (by decide +kernel)

private theorem tier13 : Admits 13 869440 ∧ inside [O,(1,0)] (sample cells13) 41=13 :=
  realized cells13 41 (Or.inl rfl) (by decide +kernel)

private theorem tier15 : Admits 15 902880 ∧ inside [O,(1,0)] (sample cells13) 50=15 :=
  realized cells13 50 (Or.inl rfl) (by decide +kernel)

private theorem tier17 : Admits 17 978120 ∧ inside [O,(-1,0)] (sample cells17) 65=17 :=
  realized cells17 65 (Or.inr rfl) (by decide +kernel)

private theorem tier20 : Admits 20 1053360 ∧ inside [O,(-1,0)] (sample cells20) 78=20 :=
  realized cells20 78 (Or.inr rfl) (by decide +kernel)

private theorem tier24 : Admits 24 1075932 ∧ inside [O,(1,0)] (sample cells24) 102=24 :=
  realized cells24 102 (Or.inl rfl) (by decide +kernel)

private theorem tier27 : Admits 27 1132560 ∧ inside [O,(1,0)] (sample cells27) 118=27 :=
  realized cells27 118 (Or.inl rfl) (by decide +kernel)

private theorem tier30 : Admits 30 1155960 ∧ inside [O,(1,0)] (sample cells30) 138=30 :=
  realized cells30 138 (Or.inl rfl) (by decide +kernel)

private theorem corner16 : inside [O,(-1,0)] (sample cells16) 50=16 := by
  have h : play (-1,0) 16 24453000 50 0 0 (sample cells16)=true := by decide +kernel
  simpa only [Nat.zero_add] using (play_spec h).2.symm

theorem samples : Samples := by
  intro j hj
  unfold grade
  split
  · split
    · split
      · exact single.mono (by omega)
      · split
        · exact tier2.1.mono (by omega)
        · exact tier6.1.mono (by omega)
    · split
      · split
        · exact tier7.1.mono (by omega)
        · exact tier10.1.mono (by omega)
      · split
        · exact tier11.1.mono (by omega)
        · exact tier12.1.mono (by omega)
  · split
    · split
      · exact tier13.1.mono (by omega)
      · split
        · exact tier15.1.mono (by omega)
        · exact tier17.1.mono (by omega)
    · split
      · split
        · exact tier20.1.mono (by omega)
        · exact tier24.1.mono (by omega)
      · split
        · exact tier27.1.mono (by omega)
        · exact tier30.1.mono (by omega)

theorem necessary {a b K : Nat}
    (h : ∀ s, Canonical s → FiniteSupport s.board → ∀ q, Side q →
      ∀ n, a*inside [O,q] s n≤b*n+K) : offset a b≤K := by
  rw [offset_iff]
  have h₂ := h (sample cells2) (sample_canonical _) (sample_finite _) (1,0) (Or.inl rfl) 2
  have h₆ := h (sample cells6) (sample_canonical _) (sample_finite _) (1,0) (Or.inl rfl) 10
  have h₁₀ := h (sample cells10) (sample_canonical _) (sample_finite _) (1,0) (Or.inl rfl) 22
  have h₁₆ := h (sample cells16) (sample_canonical _) (sample_finite _) (-1,0) (Or.inr rfl) 50
  rw [tier2.2] at h₂
  rw [tier6.2] at h₆
  rw [tier10.2] at h₁₀
  rw [corner16] at h₁₆
  exact ⟨h₂,h₆,h₁₀,h₁₆⟩

theorem spatial_samples :
    ∃ s, Canonical s ∧ FiniteSupport s.board ∧
      inside [O,(1,-1)] s 27=10 ∧ inside [O,(2,-1)] s 36=10 := by
  have h₁ : play (1,-1) 10 24453000 27 0 0 (sample cells10)=true := by decide +kernel
  have h₂ : play (2,-1) 10 24453000 36 0 0 (sample cells10)=true := by decide +kernel
  refine ⟨sample cells10,sample_canonical _,sample_finite _,?_,?_⟩
  · simpa only [Nat.zero_add] using (play_spec h₁).2.symm
  · simpa only [Nat.zero_add] using (play_spec h₂).2.symm

theorem off_needed {a b K : Nat}
    (h : ∀ s, Canonical s → FiniteSupport s.board →
      ∀ n, a*inside [O,(1,-1)] s n≤b*n+K) : offCost a b≤K := by
  have h₁ : inside [O,(1,-1)] (sample cells10) 1=1 := by
    have h₀ : play (1,-1) 1 24453000 1 0 0 (sample cells10)=true := by decide +kernel
    simpa only [Nat.zero_add] using (play_spec h₀).2.symm
  have h₃ : play (1,-1) 3 24453000 5 0 0 (sample cells10)=true := by decide +kernel
  have h₉ : play (1,-1) 9 24453000 23 0 0 (sample cells10)=true := by decide +kernel
  have h₁₀ : play (1,-1) 10 24453000 27 0 0 (sample cells10)=true := by decide +kernel
  have he := h (sample cells10) (sample_canonical _) (sample_finite _)
  rw [off_cost]
  have hu := he 1
  rw [h₁,Nat.mul_one,Nat.mul_one] at hu
  refine ⟨hu,?_,?_,?_⟩
  · rw [(play_spec h₃).2,Nat.zero_add]
    exact he _
  · rw [(play_spec h₉).2,Nat.zero_add]
    exact he _
  · rw [(play_spec h₁₀).2,Nat.zero_add]
    exact he _

theorem far_needed {a b K : Nat}
    (h : ∀ s, Canonical s → FiniteSupport s.board →
      ∀ n, a*inside [O,(2,-1)] s n≤b*n+K) : farCost a b≤K := by
  have h₁ : inside [O,(2,-1)] (sample cells10) 1=1 := by
    have h₀ : play (2,-1) 1 24453000 1 0 0 (sample cells10)=true := by decide +kernel
    simpa only [Nat.zero_add] using (play_spec h₀).2.symm
  have h₂ : play (2,-1) 2 24453000 4 0 0 (sample [(1,-1)])=true := by decide +kernel
  have h₁₀ : play (2,-1) 10 24453000 36 0 0 (sample cells10)=true := by decide +kernel
  have he := h (sample cells10) (sample_canonical _) (sample_finite _)
  rw [far_cost]
  have hu := he 1
  rw [h₁,Nat.mul_one,Nat.mul_one] at hu
  refine ⟨hu,?_,?_⟩
  · rw [(play_spec h₂).2,Nat.zero_add]
    exact h (sample [(1,-1)]) (sample_canonical _) (sample_finite _) _
  · rw [(play_spec h₁₀).2,Nat.zero_add]
    exact he _

end LangtonsAnt.RangePower.Root.Duo
