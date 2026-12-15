import ChronicleClass

/-!
# The exact recovery threshold with a known black-count budget

The entire unseen discovery sequence is determined as soon as
the minimum cost of the observed history reaches the budget.
Before that moment even the very next discovery is ambiguous
under the strongest promise of C active marks.
-/
namespace LangtonsAnt.Pigment.Chronicle
open Strata Ledger
set_option maxHeartbeats 0
variable {x : Stream} {A : Family} {C k n : Nat}

def Knows (A : Family) (x : Stream) (n k : Nat) :=
  ∀ y, A y → Near x y n → ∀ z, A z → Near x z n → Near (unpack y) (unpack z) k

theorem next_choice (p : Promise C A) (a : Physical x) (l : price x n<C) (b : Bool) :
    ∃ y, A y ∧ Near x y n ∧ unpack y (size x n)=b := by
  let i := size x n
  let z : Stream := fun j => if j=i then b else unpack x j
  have e : Near (unpack x) z i := fun j u => (ite_eq_right (Nat.ne_of_lt u)).symm
  have h : charge z (i+1)≤C := by
    rw [charge_step,←charge_eq e]
    have q : charge (unpack x) i=price x n := (price_formula a n).symm
    rw [q]
    split <;> omega
  have u : Near (unpack x) z (min (i+1) (size x n)) := e.short (Nat.min_le_right _ _)
  obtain ⟨y,r,t,d⟩ := (access p a (Nat.le_of_lt l)).mpr ⟨u,h⟩
  exact ⟨y,r,t,(d i (Nat.lt_succ_self _)).trans (ite_eq_left rfl)⟩

theorem knows_iff (p : Promise C A) (a : Physical x) (l : price x n≤C) :
    Knows A x n k ↔ k≤size x n ∨ price x n=C := by
  constructor
  · intro h
    rcases (show k≤size x n ∨ size x n<k from by omega) with t|t
    · exact Or.inl t
    refine Or.inr (Nat.le_antisymm l (Nat.le_of_not_lt ?_))
    intro g
    obtain ⟨y,b,v,w⟩ := next_choice p a g false
    obtain ⟨z,c,r,u⟩ := next_choice p a g true
    have e := h y b v z c r _ t
    rw [w,u] at e
    exact Bool.false_ne_true e
  rintro (t|t) y b v z c r
  · have q := ((sync a (actual_cap (p.safe y b))).mp v).symm
    have u := (sync a (actual_cap (p.safe z c))).mp r
    exact (q.trans u).short t
  have g : Local x n C := local_cap.mpr ⟨_,⟨board x n,l,rfl⟩,physical_iff.mp a _⟩
  have e := lock_all g (Nat.le_of_eq t.symm) (p.safe y b) v.symm
  have w := lock_all g (Nat.le_of_eq t.symm) (p.safe z c) r.symm
  rw [e,w]
  exact .refl _ _

theorem minimum_recovery (a : Physical x) (l : price x n≤C) :
    Knows (Minimal C) x n k ↔ k≤size x n ∨ price x n=C :=
  knows_iff (minimal_class C) a l

theorem exact_recovery (a : Physical x) (l : price x n≤C) :
    Knows (Exact C) x n k ↔ k≤size x n ∨ price x n=C :=
  knows_iff (exact_class C) a l

theorem capped_recovery (a : Physical x) (l : price x n≤C) :
    Knows (Cap C) x n k ↔ k≤size x n ∨ price x n=C :=
  knows_iff (cap_class C) a l

#print axioms next_choice
#print axioms knows_iff
#print axioms minimum_recovery
#print axioms exact_recovery
#print axioms capped_recovery
end LangtonsAnt.Pigment.Chronicle
