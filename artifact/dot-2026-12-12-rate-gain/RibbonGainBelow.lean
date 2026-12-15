import RibbonGainUniform

/-!
# Quantified comparison to error rate 1/26

Below is the fixed-margin condition in denominator form:
E/n ≤ (1−1/K)/26 for one K>0 at arbitrarily large lengths.
It is equivalent to a positive uniform gain over all zeroes.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain

open Signal

def Below (s : State) (a b c d : Int) : Prop :=
  ∃ K>0, ∀ N, ∃ t p n, N≤n ∧ n+26*(K*errors s a b c d t p n)≤K*n

variable {s : State} {a b c d : Int}

theorem uniform_iff : Uniform s a b c d ↔ Below s a b c d := by
  constructor
  · rintro ⟨K,hk,h⟩
    refine ⟨K,hk,fun N => ?_⟩
    obtain ⟨t,p,n,hn,he⟩ := h (N+5*K)
    have hm := Nat.mul_le_mul_left K (marks_bound p n).2
    rw [Nat.mul_add,Nat.mul_left_comm K 26,Nat.mul_comm K 103] at hm
    exact ⟨t,p,n,by omega,by omega⟩
  rintro ⟨K,hk,h⟩
  refine ⟨52*K,by omega,fun N => ?_⟩
  obtain ⟨t,p,n,hn,he⟩ := h (N+206*K)
  have hm := Nat.mul_le_mul_left K (marks_bound p n).1
  rw [Nat.mul_add,Nat.mul_left_comm K 26,Nat.mul_comm K 103] at hm
  refine ⟨t,p,n,by omega,?_⟩
  simp only [Nat.mul_assoc]
  omega

theorem Below.physical (h : Below s a b c d) (hs : InkRectangle s a b c d) :
    PeriodicTail s ∧ ∀ u P v, HighwayFrom s u P v → 104∣P :=
  (uniform_iff.mpr h).physical hs

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.uniform_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Below.physical
