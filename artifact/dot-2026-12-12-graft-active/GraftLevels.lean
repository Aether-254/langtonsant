import GraftActive

/-!
# Minimal-price standard approximants

The cost is now a lower bound for *every* realization of the
complete approximating stream, not just the size of a supplied list.
-/
namespace LangtonsAnt.Pigment.Graft
open Ledger Strata Chronicle
set_option maxHeartbeats 700000
variable {x : Stream} {N C D k : Nat}

theorem local_active (h : Local x N C) :
    ∃ z, Good (Minimal (C+14)) z ∧ Near z x N := by
  obtain ⟨y,m,q⟩ := neighboring h
  obtain ⟨f,b,d,e,rfl,j,u⟩ := min_present m
  obtain ⟨g,p,a,_⟩ := active f u b d N 0
  rw [e] at a
  exact ⟨_,a,p.near q⟩

theorem any_price (p : Physical x) (l : price x N+14≤D) :
    ∃ z, Good (Minimal D) z ∧ Near z x N := by
  have u := local_active (words (N:=N) (C:=D-14) p (by omega))
  rwa [Nat.sub_add_cancel (by omega : 14≤D)] at u

theorem min_dense (C : Nat) : DenseIn (Good (Minimal (C+14))) (Cap C) :=
  fun _ p n => local_active (by_prefix.mp p n)

theorem distinct_approximants (p : Cap C x) (l : C+14≤D) :
    derive (Good (Minimal D)) x := by
  intro n
  have a := p
  obtain ⟨f,_,e⟩ := p
  have u : Physical x := ⟨f.toState,e⟩
  have c := (by_prefix.mp a n).realize.2.1
  obtain ⟨z,m,y⟩ := any_price (N:=n) (D:=D) u (by omega)
  exact ⟨z,m,y,fun q => m.1.2 C (by omega) (q.symm ▸ a)⟩

theorem upper (p : derive (Good (Minimal (C+1))) x) : Cap C x := by
  rw [←derivative]
  intro n
  obtain ⟨y,a,e,d⟩ := p n
  exact ⟨y,a.1.1,e,d⟩

theorem cofinal (p : Physical x) (N k : Nat) :
    ∃ z, Good (Minimal (price x N+14+k)) z ∧ Near z x N :=
  any_price p (Nat.le_add_right _ _)

#print axioms local_active
#print axioms any_price
#print axioms min_dense
#print axioms distinct_approximants
#print axioms upper
#print axioms cofinal
end LangtonsAnt.Pigment.Graft
