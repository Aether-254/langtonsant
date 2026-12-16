import BasinLoopPin

/-!
# Reconstructing an entrance, and the exact four-step color flip

Both the sign and the visit time matter: a square whose last
position equals its first must exclude intermediate contacts with
that site to infer the read at the end.
-/
namespace LangtonsAnt.Basin.Loop
open Grid Cape

variable {s : State} {i : Nat} {X y : Int} {p : Point} {d : Direction}

theorem facing (h : (run s i).pos=p) (h' : (run s (i+1)).pos=move p d) :
    (run s (i+1)).dir=d := by
  apply Gap.fixed_move (q:=p)
  rw [←h] at h' ⊢
  exact h'

theorem stride (h : (run s i).pos=p) (hd : (run s i).dir=d)
    {b : Bool} (hb : readColor s i=b) :
    (run s (i+1)).pos=move p (turn b d) := by
  change move (run s i).pos (turn (readColor s i) (run s i).dir)=_
  rw [h,hd,hb]

theorem west (hi : 0<i) (h : Pose s i X y) (h' : Pose s (i+1) (X-1) y) :
    (readColor s i=false ∧ Pose s (i-1) X (y+1)) ∨
    (readColor s i=true ∧ Pose s (i-1) X (y-1)) := by
  have hd : turn (readColor s i) (run s i).dir=.west := facing (d:=.west) h h'
  have hh := (Gap.came s hi).symm.trans h
  cases he : (run s i).dir <;> cases hb : readColor s i <;>
    simp [he,hb,turn,Direction.left,Direction.right,move,Prod.ext_iff,Pose] at hd hh ⊢ <;> omega

theorem south (hi : 0<i) (h : Pose s i X y) (h' : Pose s (i+1) X (y-1)) :
    (readColor s i=false ∧ Pose s (i-1) (X-1) y) ∨
    (readColor s i=true ∧ Pose s (i-1) (X+1) y) := by
  have hd : turn (readColor s i) (run s i).dir=.south := facing (d:=.south) h h'
  have hh := (Gap.came s hi).symm.trans h
  cases he : (run s i).dir <;> cases hb : readColor s i <;>
    simp [he,hb,turn,Direction.left,Direction.right,move,Prod.ext_iff,Pose] at hd hh ⊢ <;> omega

theorem unchanged (h : (run s i).pos≠p) : (run s (i+1)).board p=(run s i).board p :=
  flip_other _ (Ne.symm h)

theorem changed (h : (run s i).pos=p) : (run s (i+1)).board p=(!readColor s i) := by
  change flip (run s i).board (run s i).pos p=(!readColor s i)
  simp [flip,readColor,h]

theorem square (h : (run s i).pos=p) (hh : (run s (i+4)).pos=p)
    (h₁ : (run s (i+1)).pos≠p) (h₂ : (run s (i+2)).pos≠p)
    (h₃ : (run s (i+3)).pos≠p) : readColor s (i+4)=(!readColor s i) := by
  unfold readColor
  rw [hh,unchanged h₃,unchanged h₂,unchanged h₁,changed h]
  rfl

end LangtonsAnt.Basin.Loop
