import QuiltMachine

/-!
# Finite prefixes of infinite paths with tail acceptance

The winning predicate may depend on the whole state sequence and
the whole edge-label tape. We need invariance under deleting the
first state and first label. No effective liveness test is required.
-/
namespace LangtonsAnt.Pigment.Reed
open Strata Quilt
set_option maxHeartbeats 1000000

def cut {α : Type} (u : Nat → α) := fun i => u (i+1)

def push {α : Type} (a : α) (u : Nat → α) : Nat → α
  | 0 => a
  | i+1 => u i

theorem pop (x : Stream) (n : Nat) : word x (n+1)=x 0::word (cut x) n := by
  unfold word cut
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  rfl

def Prefix (A : Family) (xs : List Bool) := ∃ x, A x ∧ word x xs.length=xs

structure Observer (α : Type) where
  start : α → Prop
  edge : α → Bool → α → Prop
  win : (Nat → α) → Stream → Prop

namespace Observer
variable {α : Type} (m : Observer α)

def Tail := ∀ u x, m.win u x ↔ m.win (cut u) (cut x)

def Trace (u : Nat → α) (x : Stream) :=
  (∀ i, m.edge (u i) (x i) (u (i+1))) ∧ m.win u x

def accepts : Family := fun x => ∃ u, m.start (u 0) ∧ m.Trace u x

def live (p : α) := ∃ u x, u 0=p ∧ m.Trace u x

def auto : NFA α := ⟨m.start,m.edge,m.live⟩

theorem shift (t : m.Tail) {u : Nat → α} {x : Stream} (h : m.Trace u x) :
    m.Trace (cut u) (cut x) := ⟨fun i => h.1 (i+1),(t u x).mp h.2⟩

theorem prepend (t : m.Tail) {u : Nat → α} {x : Stream} {p : α} {b : Bool}
    (h : m.Trace u x) (e : m.edge p b (u 0)) :
    m.Trace (push p u) (push b x) := by
  refine ⟨?_,(t _ _).mpr h.2⟩
  intro i
  cases i with
  | zero => exact e
  | succ i => exact h.1 i

theorem paths (t : m.Tail) (p : α) (xs : List Bool) :
    (∃ q, m.auto.path p xs q ∧ m.live q) ↔
    ∃ u x, u 0=p ∧ m.Trace u x ∧ word x xs.length=xs := by
  induction xs generalizing p with
  | nil =>
    constructor
    · rintro ⟨q,h,u,x,e,v⟩
      exact ⟨u,x,e.trans (show p=q from h).symm,v,rfl⟩
    rintro ⟨u,x,e,v,_⟩
    exact ⟨p,rfl,u,x,e,v⟩
  | cons b xs ih =>
    rw [List.length_cons]
    constructor
    · rintro ⟨q,h,d⟩
      obtain ⟨r,e,v⟩ := h
      obtain ⟨u,x,k,z,f⟩ := (ih r).mp ⟨q,v,d⟩
      have edge : m.edge p b (u 0) := by rw [k];exact e
      refine ⟨push p u,push b x,rfl,m.prepend t z edge,?_⟩
      rw [pop]
      exact congrArg (b::·) f
    rintro ⟨u,x,e,h,z⟩
    rw [pop] at z
    obtain ⟨a,w⟩ := List.cons.inj z
    obtain ⟨q,f,g⟩ := (ih (u 1)).mpr ⟨cut u,cut x,rfl,m.shift t h,w⟩
    subst p b
    exact ⟨q,⟨u 1,h.1 0,f⟩,g⟩

theorem prefixes (t : m.Tail) (xs : List Bool) :
    m.auto.accepts xs ↔ Prefix m.accepts xs := by
  constructor
  · rintro ⟨p,q,w,a,b⟩
    obtain ⟨u,x,e,v,r⟩ := (m.paths t p xs).mp ⟨q,a,b⟩
    exact ⟨x,⟨u,e.symm ▸ w,v⟩,r⟩
  rintro ⟨x,⟨u,a,b⟩,h⟩
  obtain ⟨q,p,l⟩ := (m.paths t (u 0) xs).mpr ⟨u,x,rfl,b,h⟩
  exact ⟨u 0,q,a,p,l⟩

#print axioms shift
#print axioms prepend
#print axioms paths
#print axioms prefixes
end Observer
end LangtonsAnt.Pigment.Reed
