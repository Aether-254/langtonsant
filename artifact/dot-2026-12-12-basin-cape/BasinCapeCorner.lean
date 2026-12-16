import BasinConeCorner
import BasinGapCorner
import BasinGridHot

/-!
# An exposed corner can be hit only once

A repeated visit would have the same entrance axis, hence the
same read, as every visit there. This is incompatible with toggling.
No restriction on the initial coloring is needed. The initial site
itself is excluded, since that query need not have an incoming edge.
-/
namespace LangtonsAnt.Basin.Cape
open Grid

def Once (s : State) (q : Bool) (x y : Int) :=
  ∀ i j, (run s i).pos=(x,sign q y) → (run s j).pos=(x,sign q y) → i=j

variable {s : State} {x y : Int} {q : Bool} {i j : Nat} {p u : Point}

theorem color_low {d : Direction} {c : Bool}
    (hm : move u d=p) (hi : height q p≤height q u)
    (ho : height q p≤height q (move p (turn c d))) :
    c=(if q then d.horizontal else !d.horizontal) := by
  subst p
  cases q <;> cases c <;> cases d <;>
    simp [height,sign,move,turn,Direction.horizontal,Direction.left,Direction.right] at hi ho ⊢ <;>
    omega

theorem low_level (hl : ¬At s q x (y-1)) (hw : ¬At s q (x-1) y)
    (h : (run s i).pos∈adjacent (x,sign q y)) :
    height q (x,sign q y)≤height q (run s i).pos := by
  have h0 : (run s i).pos≠(x-1,sign q y) := fun e => hw ⟨_,e⟩
  have h1 : (run s i).pos≠(x,sign q (y-1)) := fun e => hl ⟨_,e⟩
  simp only [adjacent,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h <;> rw [h] at h0 h1 ⊢ <;> cases q <;>
    simp [sign,height,move] at h0 h1 ⊢ <;> omega

theorem low_read (hs : s.pos≠(x,sign q y)) (hl : ¬At s q x (y-1))
    (hw : ¬At s q (x-1) y) (he : (run s i).pos=(x,sign q y)) :
    readColor s i=(if q then (run s i).dir.horizontal else !(run s i).dir.horizontal) := by
  cases i with
  | zero => exact False.elim (hs he)
  | succ t =>
    let v := (x,sign q y)
    have hin : move (run s t).pos (run s (t+1)).dir=v := he
    have hout : (run s (t+1+1)).pos=
        move v (turn (readColor s (t+1)) (run s (t+1)).dir) := by
      change move (run s (t+1)).pos _=_
      exact congrArg (fun p => move p (turn (readColor s (t+1)) (run s (t+1)).dir)) he
    have h1 := low_level (i:=t) hl hw (neighbors _ _ _ (.inl hin))
    have h2 := low_level (i:=t+1+1) hl hw (neighbors _ _ _ (.inr hout.symm))
    rw [hout] at h2
    exact color_low hin h1 h2

theorem low_once (hs : s.pos≠(x,sign q y)) (hl : ¬At s q x (y-1))
    (hw : ¬At s q (x-1) y) : Once s q x y := by
  have aux (a b : Nat) (ha : (run s a).pos=(x,sign q y))
      (hb : (run s b).pos=(x,sign q y)) (hlt : a<b) : False := by
    apply Gap.unique _ ha hb hlt
    intro k hk
    rw [low_read hs hl hw hk,low_read hs hl hw ha,same_cell_same_axis s (hk.trans ha.symm)]
  intro i j hi hj
  exact Nat.le_antisymm (Nat.le_of_not_gt (aux j i hj hi)) (Nat.le_of_not_gt (aux i j hi hj))

theorem repeated (h : ¬Once s q x y) :
    ∃ i j, i<j ∧ (run s i).pos=(x,sign q y) ∧ (run s j).pos=(x,sign q y) := by
  simp only [Once,Classical.not_forall] at h
  obtain ⟨i,j,hi,hj,hn⟩ := h
  by_cases ha : i<j
  · exact ⟨i,j,ha,hi,hj⟩
  exact ⟨j,i,by omega,hj,hi⟩

end LangtonsAnt.Basin.Cape
