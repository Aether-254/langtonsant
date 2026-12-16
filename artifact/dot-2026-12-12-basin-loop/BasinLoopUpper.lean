import BasinLoopHead

/-!
# Upper sign: two repeated contacts and one forced black read

The return turns west, not east. The final western contact is black
because the white alternative would reach a forbidden point. All
eight moves in the displayed return are forced.
-/
namespace LangtonsAnt.Basin.Loop
open Grid Cape

structure Upper (s : State) (X y : Int) (k : Nat) : Prop where
  origin : Pose s k (X+1) (-(y+2))
  inner : Pose s (k+1) (X+1) (-(y+1))
  upper : Pose s (k+2) X (-(y+1))
  hit : Pose s (k+3) X (-y)
  east : Pose s (k+4) (X+1) (-y)
  again : Pose s (k+5) (X+1) (-(y+1))
  back : Pose s (k+6) X (-(y+1))
  down : Pose s (k+7) X (-(y+2))
  exit : Pose s (k+8) (X+1) (-(y+2))
  reads : readColor s (k+1)=true ∧ readColor s (k+2)=false ∧
    readColor s (k+3)=false ∧ readColor s (k+4)=false ∧
    readColor s (k+5)=false ∧ readColor s (k+6)=true ∧ readColor s (k+7)=true

variable {s : State} {i k : Nat} {X y : Int}

theorem upper_trace (e : Single s true X y) (p : Pin s true X y (k+3))
    (hl : ¬At s true (X+1) (y-1)) : Upper s X y k := by
  obtain ⟨hb,h₀⟩ := upper_origin e p hl
  have h₁ : (run s (k+1)).pos=(X+1,-(y+1)) := p.back
  have h₂ : (run s (k+2)).pos=(X,-(y+1)) := p.upper
  have h₃ : (run s (k+3)).pos=(X,-y) := p.here
  have h₄ : (run s (k+4)).pos=(X+1,-y) := p.east
  have hw : readColor s (k+4)=false := head_white e p hl
  have h₅ : (run s (k+5)).pos=(X+1,-(y+1)) := by
    have hh := stride h₄ (facing (d:=.east) h₃ h₄) hw
    rwa [show move (X+1,-y) (turn false .east)=(X+1,-(y+1)) by
      simp [turn,Direction.right,move];omega] at hh
  have h₆ : readColor s (k+5)=false := by
    rw [square h₁ h₅ (by rw [h₂];simp <;> omega) (by rw [h₃];simp <;> omega)
      (by rw [h₄];simp <;> omega),hb]
    rfl
  have hd : (run s (k+5)).dir=.south := by
    apply facing (d:=.south) h₄
    rw [h₅]
    simp [move];omega
  have h₇ : (run s (k+6)).pos=(X,-(y+1)) := by
    simpa [turn,Direction.right,move] using stride h₅ hd h₆
  have hw' : readColor s (k+2)=false := p.bright
  have h₈ : readColor s (k+6)=true := by
    rw [square h₂ h₇ (by rw [h₃];simp <;> omega) (by rw [h₄];simp <;> omega)
      (by rw [h₅];simp <;> omega),hw']
    rfl
  have he : (run s (k+6)).dir=.west := by
    apply facing (d:=.west) h₅
    simpa [move] using h₇
  have h₉ : (run s (k+7)).pos=(X,-(y+2)) := by
    have hh := stride h₇ he h₈
    rwa [show move (X,-(y+1)) (turn true .west)=(X,-(y+2)) by
      simp [turn,Direction.left,move];omega] at hh
  have hs : (run s (k+7)).dir=.south := by
    apply facing (d:=.south) h₇
    rw [h₉]
    simp [move];omega
  have hh : readColor s (k+7)=true := by
    cases hc : readColor s (k+7)
    · have hf : At s true (X-1) (y+2) := ⟨k+8,stride h₉ hs hc⟩
      have := e.previous hf
      omega
    rfl
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₇,h₉,stride h₉ hs hh,hb,hw',p.white,hw,h₆,h₈,hh⟩

theorem upper (e : Single s true X y) (hl : ¬At s true (X+1) (y-1)) :
    ∃ k, Upper s X y k := by
  obtain ⟨i,p⟩ := low_hit e
  have hs := e.edge.side
  have h : Pose s (i-2) (X+1) (-(y+1)) := p.back
  have := h.pos (by omega)
  obtain ⟨k,hk⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  subst i
  exact ⟨k,upper_trace e p hl⟩

end LangtonsAnt.Basin.Loop
