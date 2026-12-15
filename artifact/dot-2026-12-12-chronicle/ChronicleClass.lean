import ChronicleGate

/-!
# Sharp continuation sets under a black-count promise

Any class between minimum cost C and exact or at-most C has the
same finite discovery continuations of an observed physical prefix.
The number C is fixed, not chosen after constructing the continuation.
-/
namespace LangtonsAnt.Pigment.Chronicle
open Strata Ledger
set_option maxHeartbeats 0
variable {x y z w : Stream} {A : Family} {C k n : Nat}

structure Promise (C : Nat) (A : Family) : Prop where
  rich : ∀ x, Minimal C x → A x
  safe : ∀ x, A x → Cap C x

theorem minimal_class (C : Nat) : Promise C (Minimal C) :=
  ⟨fun _ h => h,fun _ h => h.1⟩

theorem cap_class (C : Nat) : Promise C (Cap C) :=
  ⟨fun _ h => h.1,fun _ h => h⟩

theorem exact_class (C : Nat) : Promise C (Exact C) := by
  constructor
  · intro x h
    obtain ⟨f,a,d,u,e,_⟩ := min_present h
    exact ⟨f,a,d,u,e⟩
  rintro x ⟨f,_,_,u,e⟩
  exact ⟨f,Nat.le_of_eq u,e⟩

theorem actual_cap (a : Cap C x) : Physical x := by
  obtain ⟨f,_,rfl⟩ := a
  exact ⟨f.toState,rfl⟩

theorem charge_eq (h : Near z w k) : charge z k=charge w k :=
  congrArg (fun l => List.count true l) (word_eq.mpr h)

theorem truncate (z : Stream) (k : Nat) :
    ∃ y, Minimal (charge z k) y ∧ Near (unpack y) z k := by
  let w : Stream := fun i => if i<k then z i else false
  have u : Near w z k := fun i l => ite_eq_left l
  have h : Weight w (charge z k) := by
    rw [←charge_eq u]
    exact exact_tail (fun i l => ite_eq_right (Nat.not_lt_of_ge l))
  exact ⟨expand w,(minimum _ _).mpr h,by rwa [split]⟩

theorem enrich (a : Cap C y) (n k : Nat) :
    ∃ u, Minimal C u ∧ Near y u n ∧ Near (unpack y) (unpack u) k := by
  obtain ⟨m,r⟩ := homeomorphism.inverse y (actual_cap a) k
  obtain ⟨u,g,h⟩ := dense C y a (n+m)
  exact ⟨u,g,h.symm.short (by omega),r u (actual_cap g.1) (h.symm.short (by omega))⟩

theorem access (p : Promise C A) (a : Physical x) (l : price x n≤C) :
    (∃ y, A y ∧ Near x y n ∧ Near (unpack y) z k) ↔
      Near (unpack x) z (min k (size x n)) ∧ charge z k≤C := by
  constructor
  · rintro ⟨y,g,r,h⟩
    have u := p.safe _ g
    have b := actual_cap u
    have v := (sync a b).mp r
    have t := (cap_iff b).mp u k
    rw [charge_eq h] at t
    exact ⟨(v.short (Nat.min_le_right _ _)).trans (h.short (Nat.min_le_left _ _)),t⟩
  rintro ⟨e,c⟩
  rcases Nat.le_total k (size x n) with u|u
  · have h : Local x n C := local_cap.mpr
      ⟨_,⟨board x n,l,rfl⟩,physical_iff.mp a n⟩
    obtain ⟨y,g,b⟩ := neighboring h
    have r := (sync a (actual_cap g.1)).mp b.symm
    rw [Nat.min_eq_left u] at e
    exact ⟨y,p.rich _ g,b.symm,(r.symm.short u).trans e⟩
  rw [Nat.min_eq_right u] at e
  obtain ⟨y,g,b⟩ := truncate z k
  have h := Strata.increase c g.1
  have r := (sync a (actual_cap h)).mpr (e.trans (b.symm.short u))
  obtain ⟨w,f,q,d⟩ := enrich h n k
  exact ⟨w,p.rich _ f,r.trans q,d.symm.trans b⟩

#print axioms minimal_class
#print axioms cap_class
#print axioms exact_class
#print axioms truncate
#print axioms enrich
#print axioms access
end LangtonsAnt.Pigment.Chronicle
