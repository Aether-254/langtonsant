import ReedTail

/-!
# No finite-graph tail presentation, even between the two trace sets

A word on any arbitrary board is also a prefix on a finite-support
board. The infinite tapes may of course differ after this prefix.
-/
namespace LangtonsAnt.Pigment.Reed
open Strata Chronicle Calyx
set_option maxHeartbeats 1000000
variable {α : Type} {xs : List Bool} {n : Nat}

def Bounded : Family := fun x =>
  ∃ s : State, FiniteSupport s.board ∧ readColor s=x

theorem restrict {x : Stream} (h : Bounded x) : Physical x := by
  obtain ⟨s,_,e⟩ := h
  exact ⟨s,e⟩

theorem small_prefix : Prefix Bounded xs ↔ Real xs := by
  constructor
  · rintro ⟨x,⟨s,_,rfl⟩,v⟩
    exact Prism.tree_iff.mpr ⟨s,v⟩
  intro h
  exact ⟨_,⟨_,(Ledger.model xs).finiteSupport,rfl⟩,(Gloss.sound h).1⟩

theorem all_prefix : Prefix Physical xs ↔ Real xs := by
  constructor
  · rintro ⟨x,⟨s,rfl⟩,v⟩
    exact Prism.tree_iff.mpr ⟨s,v⟩
  intro h
  obtain ⟨x,t,v⟩ := small_prefix.mpr h
  exact ⟨x,restrict t,v⟩

namespace Observer
variable (m : Observer α)

def Error (xs : List Bool) :=
  (Prefix m.accepts xs ∧ ¬Prefix Physical xs) ∨
    (Prefix Bounded xs ∧ ¬Prefix m.accepts xs)

theorem match_at (t : m.Tail) (h : ¬m.Error xs) : m.auto.accepts xs ↔ Real xs := by
  rw [m.prefixes t]
  constructor
  · intro a
    by_cases e : Real xs
    · exact e
    exact (h (.inl ⟨a,fun p => e (all_prefix.mp p)⟩)).elim
  intro a
  by_cases e : Prefix m.accepts xs
  · exact e
  exact (h (.inr ⟨small_prefix.mpr a,e⟩)).elim

theorem horizon (t : m.Tail) (pool : List α) (cover : ∀ u, u∈pool)
    (b : pool.length<2^n) :
    ∃ xs : List Bool, xs.length=16*n+12 ∧ m.Error xs := by
  by_cases h : ∃ xs : List Bool, xs.length=16*n+12 ∧ m.Error xs
  · exact h
  exact (Nat.not_lt_of_le (m.auto.unrestricted (n:=n)
    (fun _ w => m.match_at t (fun e => h ⟨_,w,e⟩)) pool cover) b).elim

theorem witness (t : m.Tail) (pool : List α) (cover : ∀ u, u∈pool) :
    ∃ xs : List Bool, xs.length=16*(pool.length.log2+1)+12 ∧ m.Error xs :=
  m.horizon t pool cover Nat.lt_log2_self

theorem obstruction (t : m.Tail) (pool : List α) (cover : ∀ u, u∈pool)
    (all : ∀ x, Bounded x → m.accepts x) (only : ∀ x, m.accepts x → Physical x) :
    False := by
  obtain ⟨_,_,e⟩ := m.witness t pool cover
  rcases e with ⟨⟨x,a,w⟩,v⟩|⟨⟨x,a,w⟩,v⟩
  · exact v ⟨x,only _ a,w⟩
  exact v ⟨x,all _ a,w⟩

theorem not_physical (t : m.Tail) (pool : List α) (cover : ∀ u, u∈pool) :
    m.accepts≠Physical := by
  intro e
  exact m.obstruction t pool cover (by rw [e];exact fun _ => restrict) (by rw [e];exact fun _ => id)

theorem not_bounded (t : m.Tail) (pool : List α) (cover : ∀ u, u∈pool) :
    m.accepts≠Bounded := by
  intro e
  exact m.obstruction t pool cover (by rw [e];exact fun _ => id) (by rw [e];exact fun _ => restrict)

#print axioms small_prefix
#print axioms all_prefix
#print axioms horizon
#print axioms witness
#print axioms obstruction
#print axioms not_physical
#print axioms not_bounded
end Observer
end LangtonsAnt.Pigment.Reed
