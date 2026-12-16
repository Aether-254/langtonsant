import BasinQuayBill

/-!
# Maximal-run decomposition between two empty sites

Scan the interval from west to east. At the first occupied site
continue up to but excluding the first missing site. The latter
exists because the right boundary is empty. No hit at the gap
is charged, and the residual interval has its own left margin.
-/
namespace LangtonsAnt.Basin.Quay
open Grid Gulf Pier Jetty Buoy

structure Slab (s : State) (q : Bool) (A B r : Int) : Prop where
  start : s.pos.1<A-1
  blank : Clear s (A-1)
  order : A≤B
  west : ¬At s q (A-1) (r-(A-1))
  east : ¬At s q B (r-B)
  empty : ∀ t, A-2≤t → t≤B → ¬At s q t (r-t-1)

variable {s : State} {q : Bool} {A B C r : Int}

theorem Slab.opening (w : Slab s q A B r) (h : At s q A (r-A)) :
    ∃ m : Nat, 1≤m ∧ A+m≤B ∧ Line s q A r m := by
  let P := fun m : Nat => ¬At s q (A+m) (r-(A+m))
  have hh : P (B-A).toNat := by
    have := w.order
    unfold P
    rw [show A+(B-A).toNat=B by omega]
    exact w.east
  obtain ⟨m,he,hm⟩ := exists_first_nat P ⟨_,hh⟩
  have h0 : ¬P 0 := by simp [P,h]
  have hp : 1≤m := by
    apply Nat.pos_of_ne_zero
    intro u;subst m;contradiction
  have hl : A+m≤B := by
    have := w.order
    have := Nat.le_of_not_gt fun u => hm _ u hh
    omega
  refine ⟨m,hp,hl,⟨w.start,w.blank,?_,?_⟩,w.west,he,
    w.empty _ (by omega) (by omega),w.empty _ (by omega) hl⟩
  · intro t l u
    exact w.empty _ (by omega) (by omega)
  intro t l u
  apply Classical.byContradiction
  intro z
  apply hm (t-A).toNat (by omega)
  unfold P
  rw [show A+(t-A).toNat=t by omega]
  exact z

theorem Slab.after (w : Slab s q A B r) (l : A≤C) (h : C<B)
    (e : ¬At s q C (r-C)) : Slab s q (C+1) B r := by
  have := w.start
  refine ⟨by omega,fun p hp => w.blank _ (by omega),by omega,?_,w.east,
    fun _ u v => w.empty _ (by omega) v⟩
  rw [show C+1-1=C by omega];exact e

theorem Slab.bill (w : Slab s q A B r) : Bill s q A B r := by
  suffices aux : ∀ (n : Nat) (x : Int), B-x≤n → Slab s q x B r → Bill s q x B r from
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
    · obtain ⟨m,hp,hz,line⟩ := u.opening e
      have v := Bill.run line hp
      by_cases hb : x+m=B
      · rwa [hb] at v
      exact v.join (ih (x+m+1) (by omega) (u.after (by omega) (by omega) line.east))
        (by omega) (by omega) line.east
    exact (ih (x+1) (by omega) (u.after (by omega) (by omega) e)).skip e

end LangtonsAnt.Basin.Quay
