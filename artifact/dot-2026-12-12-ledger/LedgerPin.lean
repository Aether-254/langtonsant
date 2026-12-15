import FuseTrace

/-!
# Read predicates pinned by finite prefixes

A predicate is pinned when each read stream has a finite prefix such
that any positive extension of that prefix has exactly the original
infinite stream. The original stream need not itself be positive.
Finite unions preserve pinning. In particular a fixed onset and a
fixed positive period work, without a bound on the initial ink.
-/
namespace LangtonsAnt.Pigment.Ledger
open Fuse
set_option maxHeartbeats 0
variable {s t : State} {P Q : State → Prop} {n m k : Nat}

def EqualReads (s t : State) : Prop := ∀ k, readColor s k=readColor t k

def Invariant (P : State → Prop) : Prop :=
  ∀ {s t : State}, EqualReads s t → P s → P t

def Pinned (P : State → Prop) : Prop :=
  ∀ s : State, ∃ n, ∀ t : State, Same t s n → P t → EqualReads t s

def Separates (P : State → Prop) (n : Nat) : Prop :=
  ∀ {s t : State}, Same t s n → P t → P s → EqualReads t s

theorem shorten (h : Same s t n) (a : m≤n) : Same s t m :=
  fun k l => h k (by omega)

theorem EqualReads.symm (h : EqualReads s t) : EqualReads t s := fun k => (h k).symm

theorem Separates.pinned (h : Separates P n) : Pinned P := by
  intro s
  by_cases a : ∃ u, Same u s n ∧ P u
  · obtain ⟨u,b,p⟩ := a
    have unique (t : State) (w : Same t s n) (q : P t) : EqualReads t u :=
      h (fun k l => (w k l).trans (b k l).symm) q p
    by_cases e : EqualReads u s
    · exact ⟨n,fun t w q k => (unique t w q k).trans (e k)⟩
    obtain ⟨k,d⟩ : ∃ k, readColor u k≠readColor s k := by
      apply Classical.byContradiction
      intro fail
      exact e (fun k => Classical.byContradiction (fun ne => fail ⟨k,ne⟩))
    refine ⟨n+k+1,?_⟩
    intro t w q
    exact (d ((unique t (shorten w (by omega)) q k).symm.trans (w k (by omega)))).elim
  exact ⟨n,fun t w q => (a ⟨t,w,q⟩).elim⟩

theorem Pinned.sub (h : Pinned P) (a : ∀ s, Q s → P s) : Pinned Q := by
  intro s
  obtain ⟨n,u⟩ := h s
  exact ⟨n,fun t w q => u t w (a t q)⟩

theorem Pinned.or (h : Pinned P) (a : Pinned Q) : Pinned (fun s => P s ∨ Q s) := by
  intro s
  obtain ⟨n,u⟩ := h s
  obtain ⟨m,v⟩ := a s
  refine ⟨n+m,?_⟩
  rintro t w (x|y)
  · exact u t (shorten w (by omega)) x
  exact v t (shorten w (by omega)) y

theorem Pinned.reject (h : Pinned P) (a : Invariant P) (neg : ¬P s) :
    ∃ n, ∀ t : State, Same t s n → ¬P t := by
  obtain ⟨n,u⟩ := h s
  exact ⟨n,fun t w q => neg (a (u t w q) q)⟩

#print axioms Separates.pinned
#print axioms Pinned.or
#print axioms Pinned.reject
end LangtonsAnt.Pigment.Ledger
