import ChartWork

namespace LangtonsAnt.RankPorts.ChartWork
open Packed

theorem cursor_snapshot {a b : Cursor}
    (h₀ : a.depth=b.depth) (h₁ : a.even=b.even) (h₂ : a.oddCost=b.oddCost)
    (h : ∀ s p, a.front s p = b.front s p) : a=b := by
  cases a
  cases b
  dsimp only at *
  subst_vars
  congr
  funext s p
  exact h s p

def asTuple (c : Cursor) :
    Nat × Nat × Nat × List Slot × List Slot × List Slot × List Slot :=
  (c.depth,c.even,c.oddCost,c.front false false,c.front false true,
    c.front true false,c.front true true)

theorem asTuple_injective {a b : Cursor} (h : asTuple a=asTuple b) : a=b := by
  simp only [asTuple,Prod.mk.injEq] at h
  obtain ⟨hd,he,ho,h00,h01,h10,h11⟩ := h
  apply cursor_snapshot hd he ho
  intro s p
  cases s <;> cases p <;> assumption

#print axioms asTuple_injective
#print axioms cursor_snapshot
end LangtonsAnt.RankPorts.ChartWork
