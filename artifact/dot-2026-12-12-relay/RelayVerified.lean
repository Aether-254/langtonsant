import RelayUnbounded
import GuideVerified

/-!
# Sharp minimax revision count for learning a standard entrance

The task with known exact C and scoring start K still takes C
changes. A single read-only program, independent of C and K, attains
the bound and learns the earliest positive clock entrance.
-/
namespace LangtonsAnt.Pigment.Relay
open Ledger Guide

def predict : Observer := fun xs => (promised xs).1

theorem optimal (C K : Nat) : Exact predict C ∧ Budget predict C K C :=
  ⟨solve (r:=Ledger.fixed) accurate C,bounded (r:=Ledger.fixed) accurate (Nat.le_refl _) K⟩

theorem sharp (C K B : Nat) :
    (∃ a, Exact a C ∧ Budget a C K B) ↔ C≤B :=
  minimax_exact (r:=Ledger.fixed) accurate C K B

theorem even_nonminimal (C K B : Nat) :
    (∃ a, Learns a C ∧ Budget a C K B) ↔ C≤B :=
  minimax (r:=Ledger.fixed) accurate C K B

#print axioms optimal
#print axioms sharp
#print axioms even_nonminimal
end LangtonsAnt.Pigment.Relay
