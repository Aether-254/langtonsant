import QuillMemory

/-!
# Consequences for deterministic streaming recognizers

At fixed total length 8n+10 even a nonuniform recognizer for the
exact C-mark dictionary, C≥4n+6, needs at least 2^n states after
4n letters. For the full language no finite state space suffices.
-/
namespace LangtonsAnt.Pigment.Quill
open Calyx
set_option maxHeartbeats 1000000

structure Machine (α : Type) where
  start : α
  update : α → Bool → α
  final : α → Prop

namespace Machine
variable {α : Type} (m : Machine α) {n C : Nat} {xs : List Bool}

def memory (xs : List Bool) := xs.foldl m.update m.start
def accepts (xs : List Bool) := m.final (m.memory xs)

theorem same {ys : List Bool} (h : m.memory xs=m.memory ys) (zs : List Bool) :
    m.accepts (xs++zs) ↔ m.accepts (ys++zs) := by
  unfold memory at h
  rw [accepts,accepts,memory,memory,List.foldl_append,List.foldl_append,h]

theorem enough (ok : ∀ s : List Bool, s.length=8*n+10 → (m.accepts s ↔ May n C s)) :
    Sufficient n C m.memory := by
  intro a b v u e z l
  rw [←ok _ (by rw [List.length_append,v.1,l];omega),
      ←ok _ (by rw [List.length_append,u.1,l];omega)]
  exact m.same e z

theorem horizon (ok : ∀ s : List Bool, s.length=8*n+10 → (m.accepts s ↔ May n C s))
    (w : 4*n+6≤C) (pool : List α) (cover : ∀ z, z∈pool) :
    2^n≤pool.length :=
  states (m.enough ok) w pool (fun _ _ => cover _)

theorem unrestricted (ok : ∀ s : List Bool, s.length=8*n+10 → (m.accepts s ↔ Real s))
    (pool : List α) (cover : ∀ z, z∈pool) : 2^n≤pool.length := by
  apply m.horizon (n:=n) (C:=8*n+10) _ (by omega) pool cover
  intro s e
  rw [ok s e,Real,e]
  rfl

theorem nonregular (pool : List α) (cover : ∀ z, z∈pool) :
    ¬∀ xs, m.accepts xs ↔ Real xs := by
  intro ok
  have b := m.unrestricted (n:=pool.length) (fun _ _ => ok _) pool cover
  exact Nat.not_lt_of_le b (Nat.lt_pow_self (by decide : 1<2))

#print axioms same
#print axioms enough
#print axioms horizon
#print axioms unrestricted
#print axioms nonregular
end Machine
end LangtonsAnt.Pigment.Quill
