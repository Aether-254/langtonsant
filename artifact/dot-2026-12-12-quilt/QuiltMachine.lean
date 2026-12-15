import QuiltRank

/-!
# Nondeterministic automata and the full read language

States at the cut are witnesses for a Boolean rectangle cover.
A different automaton may be chosen for each n and C.
-/
namespace LangtonsAnt.Pigment.Quilt
open Calyx
set_option maxHeartbeats 1000000

structure NFA (α : Type) where
  start : α → Prop
  edge : α → Bool → α → Prop
  final : α → Prop

namespace NFA
variable {α : Type} (m : NFA α) {n C : Nat}

def path : α → List Bool → α → Prop
  | p, [], q => p=q
  | p, b::xs, q => ∃ r, m.edge p b r ∧ path r xs q

def accepts (xs : List Bool) :=
  ∃ p q, m.start p ∧ m.path p xs q ∧ m.final q

def enter (xs : List Bool) (u : α) :=
  ∃ p, m.start p ∧ m.path p (left xs) u

def leave (u : α) (ys : List Bool) :=
  ∃ q, m.path u (right ys) q ∧ m.final q

theorem split_path (p q : α) (xs ys : List Bool) :
    m.path p (xs++ys) q ↔ ∃ u, m.path p xs u ∧ m.path u ys q := by
  induction xs generalizing p with
  | nil => simp [path]
  | cons b xs ih =>
    rw [List.cons_append,path]
    constructor
    · rintro ⟨r,a,v⟩
      obtain ⟨u,g,t⟩ := (ih r).mp v
      exact ⟨u,⟨r,a,g⟩,t⟩
    rintro ⟨u,h,t⟩
    obtain ⟨r,a,v⟩ := h
    exact ⟨r,a,(ih r).mpr ⟨u,v,t⟩⟩

theorem join_paths (xs ys : List Bool) :
    m.accepts (pair xs ys) ↔ ∃ u, m.enter xs u ∧ m.leave u ys := by
  constructor
  · rintro ⟨p,q,a,v,b⟩
    obtain ⟨u,g,t⟩ := (m.split_path p q _ _).mp v
    exact ⟨u,⟨p,a,g⟩,q,t,b⟩
  rintro ⟨u,⟨p,a,g⟩,q,t,b⟩
  exact ⟨p,q,a,(m.split_path p q _ _).mpr ⟨u,g,t⟩,b⟩

/-- Only states occurring at the *cut* of accepted encoded words
need be listed. The split is after 8n queries, with 8n+12 left. -/
theorem at_cut (ok : ∀ xs ys : List Bool, xs.length=n → ys.length=n →
    (m.accepts (pair xs ys) ↔ Fits xs ys))
    (pool : List α) (cover : ∀ xs ys : List Bool, xs.length=n → ys.length=n →
      ∀ u, m.enter xs u → m.leave u ys → u∈pool) : 2^n≤pool.length := by
  apply rectangles (n:=n) (A:=m.enter) (B:=m.leave)
  intro xs ys x y
  rw [←ok _ _ x y,join_paths]
  constructor
  · rintro ⟨u,a,b⟩
    exact ⟨u,cover _ _ x y _ a b,a,b⟩
  rintro ⟨u,_,a,b⟩
  exact ⟨u,a,b⟩

theorem horizon (ok : ∀ s : List Bool, s.length=16*n+12 → (m.accepts s ↔ May n C s))
    (w : 8*n+7≤C) (pool : List α) (cover : ∀ u, u∈pool) : 2^n≤pool.length := by
  apply m.at_cut (n:=n) _ pool (fun _ _ _ _ _ _ _ => cover _)
  intro xs ys x y
  rw [ok _ (by rw [(size (x.trans y.symm)).1,x]),priced x y,and_iff_left w]

theorem unrestricted (ok : ∀ s : List Bool, s.length=16*n+12 →
    (m.accepts s ↔ Real s)) (pool : List α) (cover : ∀ u, u∈pool) : 2^n≤pool.length := by
  apply m.at_cut (n:=n) _ pool (fun _ _ _ _ _ _ _ => cover _)
  intro xs ys x y
  rw [ok _ (by rw [(size (x.trans y.symm)).1,x]),containment (x.trans y.symm)]

theorem nonregular (pool : List α) (cover : ∀ u, u∈pool) :
    ¬∀ xs, m.accepts xs ↔ Real xs := by
  intro ok
  have b := m.unrestricted (n:=pool.length) (fun _ _ => ok _) pool cover
  exact Nat.not_lt_of_le b (Nat.lt_pow_self (by decide : 1<2))

#print axioms split_path
#print axioms join_paths
#print axioms at_cut
#print axioms horizon
#print axioms unrestricted
#print axioms nonregular
end NFA
end LangtonsAnt.Pigment.Quilt
