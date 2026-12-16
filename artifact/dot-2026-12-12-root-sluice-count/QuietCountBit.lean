import QuietCountShift

/-!
# The decoder's exact dependence on its Boolean

The hit bit changes the returned total by two precisely at
strict interior times in a five-transition gap with tied
positive masses in the repeated hue. It is immaterial for
all other cases.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueDecode
open RangePower.Root.Phase (Hue part total part_lengths)
open RankUnion (origin mass)
open XorArea (support)

variable {a z i : Nat}

theorem decoding (s : State) (ha : a≤i) (hz : i≤z) (hg : z≤a+5) :
    read (origin s) (counts s a) (counts s z) a z i (hit s a)=counts s i :=
  funext (fun C => correct_hue s C ha hz hg)

theorem correct (s : State) (ha : a≤i) (hz : i≤z) (hg : z≤a+5) :
    answer (origin s) (counts s a) (counts s z) a z i (hit s a)=(support s i).length := by
  rw [answer,decoding s ha hz hg]
  exact part_lengths (support s i)

theorem middle_gap (A B : Nat) :
    middle A B false=middle A B true+(if A=B ∧ 0<A then 2 else 0) := by
  by_cases he : A=B
  · subst B
    by_cases hz : A=0
    · simp [middle,hz]
    have hp : 0<A := by omega
    simp [middle,hz,hp]
    omega
  simp [middle,he]

theorem local_gap (o : Clock) (A B : Counts) (a z i : Nat) (C : Hue) :
    read o A B a z i false C=read o A B a z i true C+
      (if C=channel o a then (if need o A B a z i then 2 else 0) else 0) := by
  by_cases hC : C=channel o a
  · subst C
    simp only [read,need,decide_eq_true_eq,ite_true,and_true]
    by_cases ha : i≤a
    · simp [ha,show ¬a<i by omega]
    by_cases hz : z≤i
    · simp [ha,hz,show ¬i<z by omega]
    by_cases he : z=a+5
    · subst z
      simp only [ha,hz,ite_false,show a<i by omega,show i<a+5 by omega,
        ite_true,true_and]
      exact middle_gap _ _
    simp [ha,hz,he]
  simp [read,hC]

theorem loss (o : Clock) (A B : Counts) (a z i : Nat) :
    answer o A B a z i false=answer o A B a z i true+(if need o A B a z i then 2 else 0) := by
  have h₁ := local_gap o A B a z i (false,false)
  have h₂ := local_gap o A B a z i (false,true)
  have h₃ := local_gap o A B a z i (true,false)
  have h₄ := local_gap o A B a z i (true,true)
  obtain ⟨x,y,he⟩ : ∃ x y, channel o a=(x,y) := ⟨_,_,rfl⟩
  cases x <;> cases y <;>
    simp [he,answer,sum] at h₁ h₂ h₃ h₄ ⊢ <;> omega

theorem sensitive (o : Clock) (A B : Counts) (a z i : Nat) (b c : Bool) :
    answer o A B a z i b=answer o A B a z i c ↔ b=c ∨ need o A B a z i=false := by
  have hh := loss o A B a z i
  cases h : need o A B a z i <;> cases b <;> cases c <;> simp [h] at hh ⊢ <;> omega

theorem usable (s : State) (ha : a≤i) (hz : i≤z) (hg : z≤a+5) (b : Bool) :
    answer (origin s) (counts s a) (counts s z) a z i b=(support s i).length ↔
      b=hit s a ∨ need (origin s) (counts s a) (counts s z) a z i=false := by
  rw [←correct s ha hz hg,sensitive]

end LangtonsAnt.BlackCountBound.Sluice.HueDecode
