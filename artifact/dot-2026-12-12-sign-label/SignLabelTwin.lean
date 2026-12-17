import SignLabelPhase

/-!
# Exactly one adjacent coincidence per old cord

With identical incoming headings the preceding sites agree, not the
following ones. With opposite incoming headings the following sites
agree, not the preceding ones. No assertion that these adjacent
coincidences are themselves consecutive visits.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels

open Bilateral Bilateral.Active Age

variable {α β : Type} {s : State} {P D T A B H G M n r k i j c : Nat}
  {xs ys zs : List (Nat × Nat)} {x y : Nat × Nat}
  {f : Nat × Nat → α} {L : List α} {u v : α}

def Twin (s : State) (w : Tag) (x : Nat × Nat) :=
  ((run s (x.1-1)).pos=(run s (x.2-1)).pos ↔ w.1.2=w.2.2) ∧
  ((run s (x.1+1)).pos=(run s (x.2+1)).pos ↔ w.1.2≠w.2.2)

theorem undo (p : Point) (d : Direction) : move (move p d) d.right.right=p := by
  cases d <;> simp [Direction.right,move]

theorem behind (s : State) (hi : 0<i) :
    (run s (i-1)).pos=move (run s i).pos (run s i).dir.right.right := by
  cases i with
  | zero => omega
  | succ i => exact (undo (run s i).pos (run s (i+1)).dir).symm

theorem arrive (p : Point) (d e : Direction) :
    move p d.right.right=move p e.right.right ↔ d=e := by
  cases d <;> cases e <;> simp [move,Direction.right] <;> omega

theorem leave (p : Point) (d e : Direction) (h : d.horizontal=e.horizontal) :
    move p (turn false d)=move p (turn true e) ↔ d≠e := by
  cases d <;> cases e <;>
    simp_all [move,turn,Direction.left,Direction.right,Direction.horizontal] <;> omega

theorem neighbor (h : Cord s P T A n M x) (hi : 0<x.1) : Twin s (tag s P x) x := by
  have hj := h.visit.order
  have step_at (i : Nat) :
      (run s (i+1)).pos=move (run s i).pos (turn (readColor s i) (run s i).dir) := rfl
  constructor
  · rw [behind s hi,behind s (show 0<x.2 by omega),h.visit.same]
    exact arrive _ _ _
  rw [step_at,step_at,h.white,h.black,h.visit.same]
  exact leave _ _ _ (same_cell_same_axis s h.visit.same)

theorem twins {l r' : Tag} (h : Painted s P T A H G n M k (tag s P) l r' xs ys)
    (ht : 0<T) :
    (∀ x∈xs, Twin s l x) ∧ (∀ y∈ys, Twin s r' y) := by
  constructor
  · intro x hx
    have hc := h.left.each x hx
    rw [←h.first x hx]
    exact neighbor hc (Nat.lt_of_lt_of_le ht hc.start)
  intro y hy
  have hc := h.right.each y hy
  rw [←h.second y hy]
  exact neighbor hc (Nat.lt_of_lt_of_le ht hc.start)

end LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels
