import VentState

/-! A north launch from the first column may turn east through the
second cap. The six moves are N,E,S,W,N,W. Each of the two cells in
the leading column is flipped twice; the two eastern flips are above
the tape. The western episode restarts at the top with the same mask. -/
namespace LangtonsAnt.Twelve.Energy.Vent
open Sill

variable {s : State} {X D B : Int} {n i a t u : Nat} {rows : Nat → Item}

theorem top_progress (hi : i<n) (g : Zone s D X B (rows i) u) (f : Frame s X B u)
    (ht : t<u) (ha : a<8192) (hc : ColMask X B (run s u).board a)
    (hz : Tape (X+1) B (run s u).board (rows i).z)
    (hx : (run s u).pos.1=X-1) (hh : weight (run s u).pos-B=12)
    (hd : (run s u).dir=.west) (hb : (rows i).top.testBit a=true) :
    Progress s D B rows n t := by
  refine ⟨X,i,u,ht,hi,f,g,⟨a,Or.inr ⟨ha,hc,hz,.inl (by omega),_,
    f.arrive (Nat.le_refl _) hx hd,?_⟩⟩,by omega⟩
  rw [hh]
  exact hb

theorem tape_high (hz : Tape (X+1) B (run s t).board a)
    (hh : B+12 < weight (run s t).pos) :
    Tape (X+1) B (run s (t+1)).board a := by
  intro p xp yl yu
  change flip (run s t).board (run s t).pos p = _
  rw [flip_other _ (by intro e;subst p;omega)]
  exact hz _ xp yl yu

theorem col_high (hc : ColMask X B (run s t).board a)
    (hh : B+12 < weight (run s t).pos) : ColMask X B (run s (t+1)).board a := by
  intro p xp yl yu
  change flip (run s t).board (run s t).pos p = _
  rw [flip_other _ (by intro e;subst p;omega)]
  exact hc _ xp yl yu

private theorem frame_step {r : Item} (g : Zone s D X B r t) (f : Frame s X B u)
    (ht : t ≤ u) (hx : (run s (u+1)).pos.1 ≤ D+1) : Frame s X B (u+1) :=
  (g.later ht).step_to f hx

theorem loop (hi : i<n) (g : Zone s D X B (rows i) t) (f₁ : Frame s X B (t+1))
    (ha : a<8192) (hc : ColMask X B (run s t).board a)
    (hz : Tape (X+1) B (run s t).board (rows i).z)
    (hx : (run s t).pos.1=X) (hh : weight (run s t).pos-B=12)
    (hx₁ : (run s (t+1)).pos.1=X) (hy₁ : weight (run s (t+1)).pos=B+13)
    (hn : (run s (t+1)).dir=.north) (he : (run s (t+2)).dir=.east)
    (hok : TopOK n rows i a) : Progress s D B rows n t := by
  have r := g.rim
  have hm₂ : (run s (t+2)).pos=move (run s (t+1)).pos .east := by rw [←he];rfl
  have hx₂ : (run s (t+2)).pos.1=X+1 := by rw [hm₂];simp only [move];omega
  have hy₂ : weight (run s (t+2)).pos=B+14 := by
    rw [hm₂];simp only [move,weight] at hy₁ ⊢;omega
  have hp : phase (rows i)=0 := by
    have := g.high (u:=t+2) (by omega)
    unfold roof at this
    split at this <;> omega
  have hX : X=D := by have := g.align; simp [reach,hp] at this;omega
  obtain ⟨hbit,hrest⟩ := hok.1 hp
  have hb := (r.crest (t:=t+2) (by omega) hy₂).2
  have hd₃ : (run s (t+3)).dir=.south := by
    change turn ((run s (t+2)).board (run s (t+2)).pos) (run s (t+2)).dir = _
    rw [hb,he];rfl
  have hm₃ : (run s (t+3)).pos=move (run s (t+2)).pos .south := by rw [←hd₃];rfl
  have hx₃ : (run s (t+3)).pos.1=X+1 := by rw [hm₃];exact hx₂
  have hy₃ : weight (run s (t+3)).pos=B+13 := by
    rw [hm₃];simp only [move,weight] at hy₂ ⊢;omega
  have hw := r.down (by omega) hy₃ hd₃
  have hd₄ : (run s (t+4)).dir=.west := by
    change turn ((run s (t+3)).board (run s (t+3)).pos) (run s (t+3)).dir = _
    rw [hw,hd₃];rfl
  have hm₄ : (run s (t+4)).pos=move (run s (t+3)).pos .west := by rw [←hd₄];rfl
  have hx₄ : (run s (t+4)).pos.1=X := by rw [hm₄];simp only [move];omega
  have hy₄ : weight (run s (t+4)).pos-B=12 := by
    rw [hm₄];simp only [move,weight] at hy₃ ⊢;omega
  have hc₁ : ColMask X B (run s (t+1)).board (a ^^^ 2^12) := by
    have h := hc.flip_here hx (by omega) (by omega)
    rw [hh] at h;exact h
  have hc₂ := col_high hc₁ (by omega)
  have hc₃ := col_high (t:=t+2) hc₂ (by omega)
  have hc₄ := col_high (t:=t+3) hc₃ (by omega)
  have hc₄' := hc₄ _ hx₄ (by omega) (by omega)
  rw [hy₄] at hc₄'
  change (run s (t+4)).board (run s (t+4)).pos=(a ^^^ 2^12).testBit 12 at hc₄'
  rw [Nat.testBit_xor,hbit,Nat.testBit_two_pow] at hc₄'
  change (run s (t+4)).board (run s (t+4)).pos=false at hc₄'
  have hd₅ : (run s (t+5)).dir=.north := by
    change turn ((run s (t+4)).board (run s (t+4)).pos) (run s (t+4)).dir = _
    rw [hc₄',hd₄];rfl
  have hm₅ : (run s (t+5)).pos=move (run s (t+4)).pos .north := by rw [←hd₅];rfl
  have same : (run s (t+5)).pos=(run s (t+1)).pos := by
    rw [hm₅]
    unfold weight at hy₁ hy₄
    apply Prod.ext <;> simp only [move] <;> omega
  have hx₅ : (run s (t+5)).pos.1=X := by rw [same];exact hx₁
  have hy₅ : weight (run s (t+5)).pos=B+13 := by rw [same];exact hy₁
  have white : (run s (t+1)).board (run s (t+1)).pos=false := by
    change turn ((run s (t+1)).board (run s (t+1)).pos) (run s (t+1)).dir = .east at he
    rw [hn] at he
    cases h : (run s (t+1)).board (run s (t+1)).pos <;> rw [h] at he <;> first | rfl | contradiction
  have black : (run s (t+5)).board (run s (t+5)).pos=true := by
    rw [same]
    change flip (flip (flip (flip (run s (t+1)).board (run s (t+1)).pos)
      (run s (t+2)).pos) (run s (t+3)).pos) (run s (t+4)).pos (run s (t+1)).pos=true
    have h₄ : (run s (t+1)).pos ≠ (run s (t+4)).pos := by
      intro h;rw [h] at hy₁;omega
    have h₃ : (run s (t+1)).pos ≠ (run s (t+3)).pos := by
      intro h;rw [h] at hx₁;omega
    have h₂ : (run s (t+1)).pos ≠ (run s (t+2)).pos := by
      intro h;rw [h] at hx₁;omega
    rw [flip_other _ h₄,flip_other _ h₃,flip_other _ h₂]
    simp only [flip,ite_true,white,Bool.not_false]
  have hd₆ : (run s (t+6)).dir=.west := by
    change turn ((run s (t+5)).board (run s (t+5)).pos) (run s (t+5)).dir = _
    rw [black,hd₅];rfl
  have hm₆ : (run s (t+6)).pos=move (run s (t+5)).pos .west := by rw [←hd₆];rfl
  have hx₆ : (run s (t+6)).pos.1=X-1 := by rw [hm₆];simp only [move];omega
  have hy₆ : weight (run s (t+6)).pos-B=12 := by
    rw [hm₆];simp only [move,weight] at hy₅ ⊢;omega
  have hc₅ : ColMask X B (run s (t+5)).board a := by
    have h := hc₄.flip_here hx₄ (by omega) (by omega)
    rw [hy₄,show (12:Int).toNat=12 by rfl,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at h
    exact h
  have hc₆ := col_high hc₅ (by omega)
  have hz₁ : Tape (X+1) B (run s (t+1)).board (rows i).z := hz.west (by omega)
  have hz₂ := tape_high hz₁ (by omega)
  have hz₃ := tape_high (t:=t+2) hz₂ (by omega)
  have hz₄ := tape_high (t:=t+3) hz₃ (by omega)
  have hz₅ : Tape (X+1) B (run s (t+5)).board (rows i).z :=
    hz₄.west (p:=(run s (t+4)).pos) (by omega)
  have hz₆ := tape_high hz₅ (by omega)
  have f₂ : Frame s X B (t+2) := frame_step (u:=t+1) g f₁ (by omega)
    (by change (run s (t+2)).pos.1 ≤ D+1;omega)
  have f₃ : Frame s X B (t+3) := frame_step (u:=t+2) g f₂ (by omega)
    (by change (run s (t+3)).pos.1 ≤ D+1;omega)
  have f₄ : Frame s X B (t+4) := frame_step (u:=t+3) g f₃ (by omega)
    (by change (run s (t+4)).pos.1 ≤ D+1;omega)
  have f₅ : Frame s X B (t+5) := frame_step (u:=t+4) g f₄ (by omega)
    (by change (run s (t+5)).pos.1 ≤ D+1;omega)
  have f₆ : Frame s X B (t+6) := frame_step (u:=t+5) g f₅ (by omega)
    (by change (run s (t+6)).pos.1 ≤ D+1;omega)
  exact top_progress hi (g.later (u:=t+6) (by omega)) f₆ (by omega) ha hc₆ hz₆ hx₆ hy₆ hd₆ hrest

#print axioms loop
end LangtonsAnt.Twelve.Energy.Vent
