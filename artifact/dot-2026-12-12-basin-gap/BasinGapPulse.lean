import BasinGapPunch

/-! The exact eight-step mechanics, including the two repeated sites. -/
namespace LangtonsAnt.Basin.Gap.Punch

def phase : Nat → Point × Direction
  | 0 => ((0,0),.east)
  | 1 => ((0,-1),.south)
  | 2 => ((-1,-1),.west)
  | 3 => ((-1,0),.north)
  | 4 => ((0,0),.east)
  | 5 => ((0,1),.north)
  | 6 => ((1,1),.east)
  | 7 => ((1,0),.south)
  | _ => ((2,0),.east)

theorem visit {s : State} {t : Nat} {X : Int} (h : Entry s t X) :
    Entry s (t+8) (X+2) ∧ ∀ i, i<8 →
      (run s (t+i)).pos=vec X 0 (phase i).1 ∧ (run s (t+i)).dir=(phase i).2 := by
  let b0 := view (run s t).board X 0
  have hg : Good b0 := h.board
  have h0 : Log s (t+8) X 0 t (0,0) .east b0 := start (by omega) h.pos h.heading
  let b1 := flip b0 (0,0)
  have r0 : b0 (0,0)=false := by simp [hg.front,ink]
  have h1 := tick h0 (by omega)
  rw [r0] at h1
  change Log s (t+8) X 0 (t+1) (0,-1) .south b1 at h1
  let b2 := flip b1 (0,-1)
  have r1 : b1 (0,-1)=false := by simp [b1,hg.front,ink]
  have h2 := tick h1 (by omega)
  rw [r1] at h2
  change Log s (t+8) X 0 (t+2) (-1,-1) .west b2 at h2
  let b3 := flip b2 (-1,-1)
  have r2 : b2 (-1,-1)=false := by simp [b2,b1,flip,hg.back]
  have h3 := tick h2 (by omega)
  rw [r2] at h3
  change Log s (t+8) X 0 (t+3) (-1,0) .north b3 at h3
  let b4 := flip b3 (-1,0)
  have r3 : b3 (-1,0)=false := by simp [b3,b2,b1,flip,hg.low]
  have h4 := tick h3 (by omega)
  rw [r3] at h4
  change Log s (t+8) X 0 (t+4) (0,0) .east b4 at h4
  let b5 := flip b4 (0,0)
  have r4 : b4 (0,0)=true := by simp [b4,b3,b2,b1,flip,hg.front,ink]
  have h5 := tick h4 (by omega)
  rw [r4] at h5
  change Log s (t+8) X 0 (t+5) (0,1) .north b5 at h5
  let b6 := flip b5 (0,1)
  have r5 : b5 (0,1)=false := by simp [b5,b4,b3,b2,b1,flip,hg.front,ink]
  have h6 := tick h5 (by omega)
  rw [r5] at h6
  change Log s (t+8) X 0 (t+6) (1,1) .east b6 at h6
  let b7 := flip b6 (1,1)
  have r6 : b6 (1,1)=false := by simp [b6,b5,b4,b3,b2,b1,flip,hg.front,ink]
  have h7 := tick h6 (by omega)
  rw [r6] at h7
  change Log s (t+8) X 0 (t+7) (1,0) .south b7 at h7
  let b8 := flip b7 (1,0)
  have r7 : b7 (1,0)=true := by simp [b7,b6,b5,b4,b3,b2,b1,flip,hg.front,ink]
  have h8 := tick h7 (by omega)
  rw [r7] at h8
  change Log s (t+8) X 0 (t+8) (2,0) .east b8 at h8
  refine ⟨forward h8 hg,?_⟩
  intro i hi
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨h0.here,h0.face⟩
  · exact ⟨h1.here,h1.face⟩
  · exact ⟨h2.here,h2.face⟩
  · exact ⟨h3.here,h3.face⟩
  · exact ⟨h4.here,h4.face⟩
  · exact ⟨h5.here,h5.face⟩
  · exact ⟨h6.here,h6.face⟩
  · exact ⟨h7.here,h7.face⟩

end LangtonsAnt.Basin.Gap.Punch
