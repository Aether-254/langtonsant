import GraftRing
import StrataDensity

/-!
# Fourteen marks of slack suffice for standard extensions

The target prefix may have been produced on an arbitrary board.
Only its own realizability at the indicated finite cost matters.
-/
namespace LangtonsAnt.Pigment.Graft
open Ledger Strata
set_option maxHeartbeats 700000
variable {x : Stream} {C N R : Nat} {f g : FiniteState}

theorem Extension.exact (u : Extension f g N R) (a : frame f) (d : f.black.Nodup)
    (e : f.black.length=C) : Good (Exact (C+14)) (trace g) := by
  refine ⟨⟨g,⟨u.agreement.pos.trans a.1,u.agreement.dir.trans a.2⟩,
    u.cleanList d,?_,rfl⟩,standard_trace.mpr u.result⟩
  rw [u.exactPrice,e]

theorem Extension.near (u : Extension f g N R) (h : Near (trace f) x N) :
    Near (trace g) x N :=
  Near.trans (y:=trace f) u.agreement.reads h

theorem minimal_patch (h : Local x N C) (R : Nat) :
    ∃ g, Extension (board x N) g N R ∧ Good (Exact (price x N+14)) (trace g) ∧
      Near (trace g) x N := by
  obtain ⟨g,p⟩ := distant (board x N) N R
  exact ⟨g,p,p.exact ⟨rfl,rfl⟩ (Ledger.distinct _) rfl,p.near h.realize.1⟩

theorem local_extension (h : Local x N C) :
    ∃ z, Good (Exact (C+14)) z ∧ Near z x N := by
  obtain ⟨_,⟨f,a,d,e,rfl⟩,t⟩ := local_exact.mp h
  obtain ⟨g,p⟩ := distant f N 0
  exact ⟨trace g,p.exact a d e,p.near t⟩

theorem exact_density (C : Nat) : DenseIn (Good (Exact (C+14))) (Cap C) :=
  fun _ a n => local_extension (by_prefix.mp a n)

theorem cap_density (C : Nat) : DenseIn (Good (Cap (C+14))) (Cap C) := by
  intro x a n
  obtain ⟨z,⟨⟨g,_,_,e,v⟩,p⟩,u⟩ := exact_density C x a n
  exact ⟨z,⟨⟨g,Nat.le_of_eq e,v⟩,p⟩,u⟩

#print axioms minimal_patch
#print axioms local_extension
#print axioms exact_density
#print axioms cap_density
end LangtonsAnt.Pigment.Graft
