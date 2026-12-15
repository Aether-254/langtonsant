import DuoEnvelope

/-!
# The improved lines when the two sites are not neighbors

The two smaller tariffs apply, respectively, when the sites do not
share an edge, and when their distance in at least one coordinate
is at least two. The latter condition excludes coinciding sites,
although the bound also holds for them.
-/

namespace LangtonsAnt.RangePower.Root.Duo
open Phase (inside)
open Lines (Line interpolate)

def Off (p q : Point) : Prop := (p.1-q.1).natAbs+(p.2-q.2).natAbs≠1
def Far (p q : Point) : Prop := 2≤(p.1-q.1).natAbs ∨ 2≤(p.2-q.2).natAbs

def offCost (a b : Nat) :=
  max (a-b) (max (3*a-5*b) (max (9*a-23*b) (10*a-27*b)))

def farCost (a b : Nat) :=
  max (a-b) (max (2*a-4*b) (10*a-36*b))

variable {p q : Point} {m n V a b K : Nat}

theorem off_toll (h : Off p q) : toll p q≤105 := by
  unfold Off at h
  simp only [toll,ite_eq_right h]
  split <;> decide

theorem far_toll (h : Far p q) : toll p q≤60 := by
  unfold Far at h
  simp only [toll]
  split
  · omega
  · split <;> omega

theorem off_cost : offCost a b≤K ↔
    a≤b+K ∧ a*3≤b*5+K ∧ a*9≤b*23+K ∧ a*10≤b*27+K := by
  unfold offCost
  omega

theorem far_cost : farCost a b≤K ↔
    a≤b+K ∧ a*2≤b*4+K ∧ a*10≤b*36+K := by
  unfold farCost
  omega

theorem off_lines (hn : V≤n) (h₂ : 2*V≤n+1) (h₃ : 3*V≤n+4)
    (h₄ : 4*V≤n+13) (h₅ : 24*V≤5*n+105)
    (ha : 5*a≤24*b) (hk : offCost a b≤K) : a*V≤b*n+K := by
  obtain ⟨hi,hj,ht,hu⟩ := off_cost.mp hk
  by_cases h : a≤b
  · exact Nat.le_trans (Nat.mul_le_mul h hn) (Nat.le_add_right _ _)
  by_cases hx : a≤2*b
  · have hw : Line 1 1 V n 1 1 := by unfold Line;omega
    have hz : Line 2 1 V n 1 1 := by unfold Line;omega
    exact (interpolate hw hz (by decide) (by decide) (by omega) (by omega)).apply (by omega)
  by_cases hy : a≤3*b
  · have hw : Line 2 1 V n 3 5 := by unfold Line;omega
    have hz : Line 3 1 V n 3 5 := by unfold Line;omega
    exact (interpolate hw hz (by decide) (by decide) (by omega) (by omega)).apply hj
  by_cases hz : a≤4*b
  · have hw : Line 3 1 V n 9 23 := by unfold Line;omega
    have hv : Line 4 1 V n 9 23 := by unfold Line;omega
    exact (interpolate hw hv (by decide) (by decide) (by omega) (by omega)).apply ht
  have hw : Line 4 1 V n 10 27 := by unfold Line;omega
  have hv : Line 24 5 V n 10 27 := by unfold Line;omega
  exact (interpolate hw hv (by decide) (by decide) (by omega) (by omega)).apply hu

theorem far_lines (hn : V≤n) (h₃ : 3*V≤n+2)
    (h₄ : 4*V≤n+4) (h₅ : 24*V≤5*n+60)
    (ha : 5*a≤24*b) (hk : farCost a b≤K) : a*V≤b*n+K := by
  obtain ⟨hi,hj,ht⟩ := far_cost.mp hk
  by_cases h : a≤b
  · exact Nat.le_trans (Nat.mul_le_mul h hn) (Nat.le_add_right _ _)
  by_cases hx : a≤3*b
  · have hw : Line 1 1 V n 1 1 := by unfold Line;omega
    have hz : Line 3 1 V n 1 1 := by unfold Line;omega
    exact (interpolate hw hz (by decide) (by decide) (by omega) (by omega)).apply (by omega)
  by_cases hy : a≤4*b
  · have hw : Line 3 1 V n 2 4 := by unfold Line;omega
    have hz : Line 4 1 V n 2 4 := by unfold Line;omega
    exact (interpolate hw hz (by decide) (by decide) (by omega) (by omega)).apply hj
  have hw : Line 4 1 V n 10 36 := by unfold Line;omega
  have hv : Line 24 5 V n 10 36 := by unfold Line;omega
  exact (interpolate hw hv (by decide) (by decide) (by omega) (by omega)).apply ht

theorem off_of (hc : seek m 0 0 0 Profile.white=true)
    (ha : 5*a≤24*b) (hk : offCost a b≤K)
    (h : Off p q) (s : State) (n : Nat) : a*inside [p,q] s n≤b*n+K := by
  obtain ⟨_,_,_,he,hs,_⟩ := envelope_of hc p q s n
  have ht := off_toll h
  obtain ⟨h₁,h₂,h₃⟩ := hs.resolve_left (Nat.not_lt_of_ge ht)
  have := Phase.complement [p,q] s n
  exact off_lines (by omega) h₁ h₂ h₃ (by omega) ha hk

theorem far_of (hc : seek m 0 0 0 Profile.white=true)
    (ha : 5*a≤24*b) (hk : farCost a b≤K)
    (h : Far p q) (s : State) (n : Nat) : a*inside [p,q] s n≤b*n+K := by
  obtain ⟨_,_,_,he,_,hs⟩ := envelope_of hc p q s n
  have ht := far_toll h
  obtain ⟨h₁,h₂⟩ := hs.resolve_left (Nat.not_lt_of_ge ht)
  have := Phase.complement [p,q] s n
  exact far_lines (by omega) h₁ h₂ (by omega) ha hk

end LangtonsAnt.RangePower.Root.Duo
