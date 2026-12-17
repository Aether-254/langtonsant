import NoisyLatch

/-!
# A stable block is literally a prefix of one periodic limit word
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel

variable {s : State} {p : Box} {U P t n : Nat}

theorem frozen_project (s : State) (p : Box) (U t : Nat) :
    Projection s (anchor s) t (frozen s p U t) := by
  intro i
  constructor
  · intro e
    have g := e
    rw [frozen,Bool.and_eq_true] at g
    exact ⟨g.1,i,e,rfl⟩
  rintro ⟨hb,j,hj,he⟩
  rw [frozen,Bool.and_eq_true] at hj ⊢
  rw [show (t+i)%2=(t+j)%2 by omega]
  exact ⟨hb,hj.2⟩

theorem frozen_period (p : Box) (h : Locked s (anchor s) U P) (ht : U≤t) :
    Cycle (frozen s p U t) (2*P) := by
  intro i
  rw [frozen,frozen,←Nat.add_assoc,
    show (t+i+2*P)%2=(t+i)%2 by omega,
    show 2*P=P*2 by omega,h.mul (by omega)]

theorem frozen_member (p : Box) (h : Locked s (anchor s) U P) (ht : U≤t) :
    Member s (frozen s p U t) :=
  ⟨(frozen_project _ _ _ _).limit,2*P,Nat.mul_pos (by decide) h.positive,
    frozen_period p h ht⟩

theorem stable (h : Locked s (anchor s) U P) (ht : U≤t)
    (he : rank s p U t=rank s p U (t+n)) :
    ∃ u, Member s u ∧ Reads s p t u n :=
  ⟨_,frozen_member p h ht,stable_reads h ht he⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.frozen_project
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.frozen_period
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.frozen_member
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.stable
