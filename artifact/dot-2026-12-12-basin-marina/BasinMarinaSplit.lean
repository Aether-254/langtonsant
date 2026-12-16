import BasinMarinaOne

/-!
# Disjoint run accounting all the way to an occupied endpoint

The first missing site in the interval may not exist. Stop at
the right endpoint in that case. Otherwise use the same one-site
separation rule as in Quay; it does not require the endpoints
outside the range to be empty.
-/
namespace LangtonsAnt.Basin.Marina
open Grid Gulf Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {A B C r : Int}

theorem Rim.opening (w : Rim s q A B r) (lt : A<B) (h : At s q A (r-A)) :
    ∃ m : Nat, 1≤m ∧ A+m≤B ∧ Run s q A r m ∧
      (A+m=B ∨ ¬At s q (A+m) (r-(A+m))) := by
  let P := fun m : Nat => A+m=B ∨ ¬At s q (A+m) (r-(A+m))
  have hh : P (B-A).toNat := .inl (by omega)
  obtain ⟨m,he,hm⟩ := exists_first_nat P ⟨_,hh⟩
  have h0 : ¬P 0 := by simp [P,h];omega
  have hp : 1≤m := by
    apply Nat.pos_of_ne_zero
    intro u;subst m;contradiction
  have hl : A+m≤B := by
    have := Nat.le_of_not_gt fun u => hm _ u hh
    omega
  refine ⟨m,hp,hl,⟨w.restrict (by omega) (by omega) hl,?_⟩,he⟩
  intro t l u
  apply Classical.byContradiction
  intro z
  apply hm (t-A).toNat (by omega)
  unfold P
  rw [show A+(t-A).toNat=t by omega]
  exact .inr z

theorem Rim.bill (w : Rim s q A B r) : Bill s q A B r := by
  suffices aux : ∀ (n : Nat) (x : Int), B-x≤n → Rim s q x B r → Bill s q x B r from
    aux (B-A).toNat A (by omega) w
  intro n
  induction n with
  | zero =>
    intro x hl u
    have := u.order
    rw [show B=x by omega]
    exact Bill.none _ _ _ _
  | succ n ih =>
    intro x hl u
    have := u.order
    by_cases he : x=B
    · rw [he];exact Bill.none _ _ _ _
    by_cases e : At s q x (r-x)
    · obtain ⟨m,hp,hz,d,g⟩ := u.opening (by omega) e
      have v := d.bill hp
      by_cases hb : x+m=B
      · rwa [hb] at v
      have hg := g.resolve_left hb
      exact v.join (ih (x+m+1) (by omega) (u.restrict (by omega) (by omega) (by omega)))
        (by omega) (by omega) hg
    exact (ih (x+1) (by omega) (u.restrict (by omega) (by omega) (by omega))).skip e

end LangtonsAnt.Basin.Marina
