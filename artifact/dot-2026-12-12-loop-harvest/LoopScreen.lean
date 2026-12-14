import LoopFar

/-!
# A return-time screen with hereditary separation

The threshold J can depend on the earlier *time*, not just its index
among chosen cuts. Every further subsequence retains the separation.
-/

namespace LangtonsAnt.RangePower.Patch.Loop
open Occupation (Frequent)
open Hamming (Ball)
noncomputable section

variable {s : State} {p : Point} {L : Nat}

private def cap (J : Nat → Nat) : Nat → Nat
  | 0 => J 0
  | k+1 => cap J k + J (k+1)

private theorem below_cap {i k : Nat} (h : i ≤ k) (J : Nat → Nat) : J i ≤ cap J k := by
  induction k with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ k ih =>
    by_cases he : i=k+1
    · rw [he];exact Nat.le_add_left _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

private def roster (h : Frequent (fun T _ => T=0) s p L) (r : Nat)
    (C : Board) (J : Nat → Nat) : Nat → Nat
  | 0 => Classical.choose (far_return h r 0 (J 0) C)
  | k+1 => Classical.choose (far_return h r (roster h r C J k) (cap J (roster h r C J k)) C)

private theorem progress (h : Frequent (fun T _ => T=0) s p L) (r : Nat)
    (C : Board) (J : Nat → Nat) (k : Nat) :
    roster h r C J k < visits s (roster h r C J (k+1)) p :=
  (Classical.choose_spec (far_return h r (roster h r C J k) (cap J (roster h r C J k)) C)).2.1

private theorem ret (h : Frequent (fun T _ => T=0) s p L) (r : Nat)
    (C : Board) (J : Nat → Nat) (k : Nat) :
    AtReturn s p r (r*L+1) 0 (roster h r C J k) := by
  cases k with
  | zero => exact (Classical.choose_spec (far_return h r 0 (J 0) C)).1
  | succ k =>
    exact (Classical.choose_spec
      (far_return h r (roster h r C J k) (cap J (roster h r C J k)) C)).1

theorem separated (h : Frequent (fun T _ => T=0) s p L) (r : Nat)
    (C : Board) (J : Nat → Nat) :
    ∃ F : Nat → Prop, Screen s p r (r*L+1) F ∧
      ∀ u v, F u → F v → u < v → ∀ m ≤ u, ¬ Ball C (J m) (run s v) := by
  let N := roster h r C J
  have hg (k : Nat) : N k < N (k+1) :=
    Nat.lt_of_lt_of_le (progress h r C J k) (visits_le_length _ _ _)
  refine ⟨fun t => ∃ k, N k=t,?_,?_⟩
  · intro M
    have hm : M ≤ N M := by have := clocks hg (Nat.zero_le M);omega
    exact ⟨0,N (M+1),⟨ret h r C J (M+1),M+1,rfl⟩,
      Nat.lt_of_le_of_lt hm (progress h r C J M)⟩
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ hij m hm ⟨xs,hl,hc⟩
    have hu : i < j := Nat.lt_of_not_ge fun he => by have := clocks hg he;omega
    cases j with
    | zero => omega
    | succ j =>
      have hh := clocks hg (show i ≤ j by omega)
      have hb := (Classical.choose_spec
        (far_return h r (N j) (cap J (N j)) C)).2.2
      exact hb ⟨xs,Nat.le_trans hl (below_cap (by omega : m ≤ N j) J),hc⟩

end
end LangtonsAnt.RangePower.Patch.Loop
