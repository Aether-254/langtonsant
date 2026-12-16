import BasinLoopPath

/-!
# Lower sign: a forced seven-move path and both eastern contacts

Suppose no visit below y is possible in X+1. This hypothesis is
automatic if both ends are realized under the nine-unit cap. The
east neighbor of the lowest point is first approached from above.
Following the two corner turns returns to the same square, forcing
the next two moves by the flipped colors.
-/
namespace LangtonsAnt.Basin.Loop
open Grid Cape

structure Lower (s : State) (X y : Int) (k : Nat) : Prop where
  outer : Pose s k (X+2) (y+1)
  inner : Pose s (k+1) (X+1) (y+1)
  down : Pose s (k+2) (X+1) y
  hit : Pose s (k+3) X y
  up : Pose s (k+4) X (y+1)
  again : Pose s (k+5) (X+1) (y+1)
  south : Pose s (k+6) (X+1) y
  exit : Pose s (k+7) (X+2) y
  reads : readColor s (k+1)=true ∧ readColor s (k+2)=false ∧
    readColor s (k+3)=false ∧ readColor s (k+4)=false ∧
    readColor s (k+5)=false ∧ readColor s (k+6)=true

variable {s : State} {i k : Nat} {X y : Int}

theorem lower_origin (e : Single s false X y) (p : Pin s false X y i)
    (hl : ¬At s false (X+1) (y-1)) : 3≤i ∧ readColor s (i-1)=false ∧
    Pose s (i-2) (X+1) (y+1) := by
  have hs := e.edge.side
  have h₂ := p.surrounded e
  have hh : Pose s (i-1) (X+1) y := p.east
  have hu : Pose s (i-1+1) (X+1-1) y := by
    rw [show i-1+1=i by omega,show X+1-1=X by omega]
    exact p.here
  rcases west (by omega) hh hu with ⟨hw,hp⟩|⟨_,hp⟩
  · have := hp.pos (by omega)
    exact ⟨by omega,hw,hp⟩
  exact False.elim (hl ⟨_,hp⟩)

theorem lower_trace (p : Pin s false X y (k+3))
    (hw : readColor s (k+2)=false) (hr : Pose s (k+1) (X+1) (y+1)) :
    Lower s X y k := by
  have h₁ : (run s (k+1)).pos=(X+1,y+1) := hr
  have h₂ : (run s (k+2)).pos=(X+1,y) := p.east
  have h₃ : (run s (k+3)).pos=(X,y) := p.here
  have h₄ : (run s (k+4)).pos=(X,y+1) := p.upper
  have h₅ : (run s (k+5)).pos=(X+1,y+1) := p.back
  have h₀ : Pose s (k+2) (X+1) (y+1-1) := by rw [show y+1-1=y by omega];exact h₂
  have ha : readColor s (k+1)=true ∧ Pose s k (X+2) (y+1) := by
    rcases south (by omega) hr h₀ with ⟨_,hp⟩|h
    · rw [show X+1-1=X by omega] at hp
      have := p.early _ hp
      simp [leg] at this;omega
    rwa [show X+1+1=X+2 by omega] at h
  have h₆ : readColor s (k+5)=false := by
    rw [square h₁ h₅ (by rw [h₂];simp <;> omega) (by rw [h₃];simp <;> omega)
      (by rw [h₄];simp <;> omega),ha.1]
    rfl
  have h₇ : (run s (k+6)).pos=(X+1,y) := by
    have hh := stride h₅ (facing (d:=.east) h₄ h₅) h₆
    simpa [turn,Direction.right,move] using hh
  have h₈ : readColor s (k+6)=true := by
    rw [square h₂ h₇ (by rw [h₃];simp <;> omega) (by rw [h₄];simp <;> omega)
      (by rw [h₅];simp <;> omega),hw]
    rfl
  have hd : (run s (k+6)).dir=.south := by
    apply facing (d:=.south) h₅
    simpa [move] using h₇
  have h₉ : (run s (k+7)).pos=(X+2,y) := by
    simpa [turn,Direction.left,move,Int.add_assoc] using stride h₇ hd h₈
  exact ⟨ha.2,h₁,h₂,h₃,h₄,h₅,h₇,h₉,ha.1,hw,p.white,p.bright,h₆,h₈⟩

theorem lower (e : Single s false X y) (hl : ¬At s false (X+1) (y-1)) :
    ∃ k, Lower s X y k := by
  obtain ⟨i,p⟩ := low_hit e
  obtain ⟨hi,hw,hr⟩ := lower_origin e p hl
  obtain ⟨k,hk⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  subst i
  exact ⟨k,lower_trace p hw hr⟩

end LangtonsAnt.Basin.Loop
