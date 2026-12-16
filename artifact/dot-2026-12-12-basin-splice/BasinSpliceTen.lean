import BasinSpliceUnit

/-! Exact repeated ten-step trace for unit displacement. -/
namespace LangtonsAnt.Basin.Splice.Unit

theorem visit {s : State} {t : Nat} {X : Int} (h : Entry s t X) :
    Entry s (t+10) (X+1) ∧ ∀ i, i<10 →
      (run s (t+i)).pos=vec X X (phase i).1 ∧ (run s (t+i)).dir=(phase i).2 := by
  let b0 := view (run s t).board X X
  have hg : Good b0 := h.board
  have h0 : Log s (t+10) X X t (0,0) .east b0 := start (by omega) h.pos h.heading
  let b1 := flip b0 (0,0)
  have r0 : b0 (0,0)=false := by
    simp [hg (0,0) (by decide) (by decide),ink]
  have h1 := tick h0 (by omega)
  rw [r0] at h1
  change Log s (t+10) X X (t+1) (0,-1) .south b1 at h1
  let b2 := flip b1 (0,-1)
  have r1 : b1 (0,-1)=false := by
    simp [b1,hg (0,-1) (by decide) (by decide),ink]
  have h2 := tick h1 (by omega)
  rw [r1] at h2
  change Log s (t+10) X X (t+2) (-1,-1) .west b2 at h2
  let b3 := flip b2 (-1,-1)
  have r2 : b2 (-1,-1)=false := by
    simp [b2,b1,flip,hg (-1,-1) (by decide) (by decide),ink]
  have h3 := tick h2 (by omega)
  rw [r2] at h3
  change Log s (t+10) X X (t+3) (-1,0) .north b3 at h3
  let b4 := flip b3 (-1,0)
  have r3 : b3 (-1,0)=true := by
    simp [b3,b2,b1,flip,hg (-1,0) (by decide) (by decide),ink]
  have h4 := tick h3 (by omega)
  rw [r3] at h4
  change Log s (t+10) X X (t+4) (-2,0) .west b4 at h4
  let b5 := flip b4 (-2,0)
  have r4 : b4 (-2,0)=true := by
    simp [b4,b3,b2,b1,flip,hg (-2,0) (by decide) (by decide),ink]
  have h5 := tick h4 (by omega)
  rw [r4] at h5
  change Log s (t+10) X X (t+5) (-2,-1) .south b5 at h5
  let b6 := flip b5 (-2,-1)
  have r5 : b5 (-2,-1)=true := by
    simp [b5,b4,b3,b2,b1,flip,hg (-2,-1) (by decide) (by decide),ink]
  have h6 := tick h5 (by omega)
  rw [r5] at h6
  change Log s (t+10) X X (t+6) (-1,-1) .east b6 at h6
  let b7 := flip b6 (-1,-1)
  have r6 : b6 (-1,-1)=true := by
    simp [b6,b5,b4,b3,b2,b1,flip,hg (-1,-1) (by decide) (by decide),ink]
  have h7 := tick h6 (by omega)
  rw [r6] at h7
  change Log s (t+10) X X (t+7) (-1,0) .north b7 at h7
  let b8 := flip b7 (-1,0)
  have r7 : b7 (-1,0)=false := by
    simp [b7,b6,b5,b4,b3,b2,b1,flip,hg (-1,0) (by decide) (by decide),ink]
  have h8 := tick h7 (by omega)
  rw [r7] at h8
  change Log s (t+10) X X (t+8) (0,0) .east b8 at h8
  let b9 := flip b8 (0,0)
  have r8 : b8 (0,0)=true := by
    simp [b8,b7,b6,b5,b4,b3,b2,b1,flip,hg (0,0) (by decide) (by decide),ink]
  have h9 := tick h8 (by omega)
  rw [r8] at h9
  change Log s (t+10) X X (t+9) (0,1) .north b9 at h9
  let b10 := flip b9 (0,1)
  have r9 : b9 (0,1)=false := by
    simp [b9,b8,b7,b6,b5,b4,b3,b2,b1,flip,hg (0,1) (by decide) (by decide),ink]
  have h10 := tick h9 (by omega)
  rw [r9] at h10
  change Log s (t+10) X X (t+10) (1,1) .east b10 at h10
  refine ⟨forward h10 hg,?_⟩
  intro i hi
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨h0.here,h0.face⟩
  · exact ⟨h1.here,h1.face⟩
  · exact ⟨h2.here,h2.face⟩
  · exact ⟨h3.here,h3.face⟩
  · exact ⟨h4.here,h4.face⟩
  · exact ⟨h5.here,h5.face⟩
  · exact ⟨h6.here,h6.face⟩
  · exact ⟨h7.here,h7.face⟩
  · exact ⟨h8.here,h8.face⟩
  · exact ⟨h9.here,h9.face⟩

theorem entries (k : Nat) : Entry seed (10*k) k := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    rw [Nat.mul_succ,Int.natCast_succ]
    exact (visit ih).1

theorem moves : HighwayFrom seed 0 10 (1,1) := by
  intro n _
  obtain ⟨k,i,hi,rfl⟩ : ∃ k i : Nat, i<10 ∧ n=10*k+i := ⟨n/10,n%10,by omega,by omega⟩
  obtain ⟨p₁,d₁⟩ := (visit (entries k)).2 i hi
  obtain ⟨p₂,d₂⟩ := (visit (entries (k+1))).2 i hi
  rw [show 10*k+i+10=10*(k+1)+i by omega,p₁,d₁,p₂,d₂]
  refine ⟨Prod.ext ?_ ?_,rfl⟩ <;> simp only [vec,Int.natCast_succ] <;> omega

end LangtonsAnt.Basin.Splice.Unit
