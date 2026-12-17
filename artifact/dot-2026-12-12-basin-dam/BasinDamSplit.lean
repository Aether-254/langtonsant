import BasinDamBill

/-!
# Decomposition determined solely by list membership

The stopping point is the first column not selected or the
right boundary, even if the actual low row continues across it.
Every selected interval still satisfies the physical run's
hypotheses because Dike does not require absent endpoints.
-/
namespace LangtonsAnt.Basin.Dam
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

variable {s : State} {q : Bool} {A B r : Int} {P : Int → Prop}

theorem opening (lt : A<B) (h : P A) :
    ∃ m : Nat, 1≤m ∧ A+m≤B ∧ (∀ t, A≤t → t<A+m → P t) ∧
      (A+m=B ∨ ¬P (A+m)) := by
  let F := fun m : Nat => A+m=B ∨ ¬P (A+m)
  have hh : F (B-A).toNat := .inl (by omega)
  obtain ⟨m,he,hm⟩ := exists_first_nat F ⟨_,hh⟩
  have h0 : ¬F 0 := by simp [F,h];omega
  have hp : 1≤m := by
    apply Nat.pos_of_ne_zero
    intro u;subst m;contradiction
  have hl : A+m≤B := by
    have := Nat.le_of_not_gt fun u => hm _ u hh
    omega
  refine ⟨m,hp,hl,?_,he⟩
  intro t l u
  apply Classical.byContradiction
  intro z
  apply hm (t-A).toNat (by omega)
  unfold F
  rw [show A+(t-A).toNat=t by omega]
  exact .inr z

theorem account (w : Rim s q A B r) (gap : ¬P (A-1))
    (hit : ∀ t, P t → At s q t (r-t)) : Paid s q A B r P := by
  suffices aux : ∀ (n : Nat) (x : Int), B-x≤n → Rim s q x B r → ¬P (x-1) →
      Paid s q x B r P from aux (B-A).toNat A (by omega) w gap
  intro n
  induction n with
  | zero =>
    intro x hl u _
    have := u.order
    rw [show B=x by omega]
    exact Paid.none _ _ _ _ _
  | succ n ih =>
    intro x hl u g
    have := u.order
    by_cases he : x=B
    · rw [he];exact Paid.none _ _ _ _ _
    by_cases e : P x
    · obtain ⟨m,hp,hz,d,k⟩ := opening (B:=B) (by omega) e
      have a : Run s q x r m :=
        ⟨u.restrict (by omega) (by omega) hz,fun t l h => hit _ (d t l h)⟩
      have v := Paid.run a hp g d
      by_cases hb : x+m=B
      · rwa [hb] at v
      have hg := k.resolve_left hb
      have rest := ih (x+m+1) (by omega) (u.restrict (by omega) (by omega) (by omega))
        (by rw [show x+m+1-1=x+m by omega];exact hg)
      exact v.join rest (by omega) (by omega) hg
    have rest := ih (x+1) (by omega) (u.restrict (by omega) (by omega) (by omega))
      (by rw [show x+1-1=x by omega];exact e)
    exact rest.skip e

end LangtonsAnt.Basin.Dam
