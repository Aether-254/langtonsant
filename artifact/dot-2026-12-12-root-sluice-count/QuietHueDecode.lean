import QuietCountWitness

/-!
# Five-step Hamming counts from two four-count snapshots

The clock origin and endpoint times are known. Neither the lists
of changed sites nor any head positions are decoder arguments.
A single bit about the earlier head suffices throughout the gap;
it is ignored outside the tied-positive repeated-hue case.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueDecode
open RankUnion (origin)
open XorArea (support)
open Tubes (area)

def bracket (o : Clock) (A B : Counts) (a z : Nat) (b : Bool) :=
  area (fun i => answer o A B a z i b) a (z+1)

variable {a i z : Nat}

theorem safe (s : State) (ha : a≤i) (hz : i≤z) (hg : z≤a+5)
    (b : Bool)
    (h : z≤a+4 ∨ i=a ∨ i=z ∨
      counts s a (channel (origin s) a)≠counts s z (channel (origin s) a) ∨
      counts s a (channel (origin s) a)=0) :
    answer (origin s) (counts s a) (counts s z) a z i b=(support s i).length := by
  apply (usable s ha hz hg b).mpr
  right
  unfold need
  dsimp only
  rw [decide_eq_false_iff_not]
  omega

theorem short (s : State) (ha : a≤i) (hz : i≤z) (hg : z≤a+4) (b : Bool) :
    answer (origin s) (counts s a) (counts s z) a z i b=(support s i).length :=
  safe s ha hz (by omega) b (Or.inl hg)

theorem possibilities (s : State) (ha : a≤i) (hz : i≤z) (hg : z≤a+5) :
    let ask := answer (origin s) (counts s a) (counts s z) a z i
    (support s i).length=ask true ∨ (support s i).length=ask false := by
  have he := correct s ha hz hg
  cases h : hit s a <;> rw [h] at he
  · exact Or.inr he.symm
  exact Or.inl he.symm

theorem measured (s : State) (hg : z≤a+5) :
    bracket (origin s) (counts s a) (counts s z) a z (hit s a)=
      area (fun i => (support s i).length) a (z+1) := by
  unfold bracket area
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  have := List.mem_range.mp hu
  exact correct s (by omega) (by omega) hg

theorem gap_area (o : Clock) (A B : Counts) (a : Nat) :
    let C := channel o a
    bracket o A B a (a+5) false=bracket o A B a (a+5) true+
      (if A C=B C ∧ 0<A C then 8 else 0) := by
  dsimp only
  have hs (i : Nat) (hi : a<i) (hj : i<a+5) :
      answer o A B a (a+5) i false=answer o A B a (a+5) i true+
        (if A (channel o a)=B (channel o a) ∧ 0<A (channel o a) then 2 else 0) := by
    rw [loss]
    simp [need,hi,hj]
  have h₁ := hs (a+1) (by omega) (by omega)
  have h₂ := hs (a+2) (by omega) (by omega)
  have h₃ := hs (a+3) (by omega) (by omega)
  have h₄ := hs (a+4) (by omega) (by omega)
  have hl := loss o A B a (a+5) a
  have hr := loss o A B a (a+5) (a+5)
  simp [need] at hl hr
  rw [bracket,bracket,show a+5+1=a+6 by omega,RankFive.six,RankFive.six]
  by_cases ht : A (channel o a)=B (channel o a) ∧ 0<A (channel o a)
  · simp only [ite_eq_left ht] at h₁ h₂ h₃ h₄ ⊢
    omega
  simp only [ite_eq_right ht] at h₁ h₂ h₃ h₄ ⊢
  omega

end LangtonsAnt.BlackCountBound.Sluice.HueDecode
