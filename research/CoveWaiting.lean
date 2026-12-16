import CoveReplay

namespace LangtonsAnt.Twelve.Energy.Cove
open Sill DiagonalStrip EastExcursionReplay

variable {s : State} {X B : Int} {q t a : Nat} {r : Item}

/-- A point immediately above the recorded column is exterior to
the western triangle. It need not be a horizontal port. -/
def Behind (X B : Int) (s : State) : Prop :=
  s.pos.1 < X ∨ (s.pos.1=X ∧ (s.dir=.east ∨ B+12 < weight s.pos))

structure Waiting (s : State) (X B : Int) (r : Item) (t a : Nat) : Prop where
  small : a < 8192
  col : ColMask X B (run s t).board a
  tape : Tape (X+1) B (run s t).board r.z
  xpos : Behind X B (run s t)
  bit : ∃ k, Flag k X B (run s t) ∧ (r.west k).testBit a = true

def Here (s : State) (X B : Int) (r : Item) (t : Nat) : Prop :=
  ∃ a, AtRight s X B ⟨r.z,r.l⟩ t a ∨ Waiting s X B r t a

theorem Here.bound (h : Here s X B r t) : (run s t).pos.1 ≤ X+1 := by
  obtain ⟨_,h|h⟩ := h
  · have := h.xpos; omega
  · have := h.xpos; unfold Behind at this; omega

private theorem outer {p : Point} {d : Direction} {T : Western.Table}
    (h : B+5 ≤ weight p) :
    inside (localPt X B p) = false ∧ T.permit (localPt X B p) d = T.top := by
  have ho : inside (localPt X B p) = false := by
    apply decide_eq_false
    simp only [localPt,weight] at h ⊢
    omega
  have h₂ : localPt X B p ≠ (0,2) := by
    intro he
    simp only [localPt,Prod.mk.injEq,weight] at h he
    omega
  have h₄ : localPt X B p ≠ (0,4) := by
    intro he
    simp only [localPt,Prod.mk.injEq,weight] at h he
    omega
  exact ⟨ho,by simp [Western.Table.permit,ho,h₂,h₄]⟩

theorem highFlag {k : Kind} (hf : Flag k X B (run s t)) (hh : B+12 < weight (run s t).pos) :
    Flag k X B (run s (t+1)) := by
  rcases hf with hf|⟨m,hm,ht,hp⟩
  · exact .inl hf
  have hh' : B+5 ≤ weight (run s (t+1)).pos := by
    change B+5 ≤ weight (move (run s t).pos (run s (t+1)).dir)
    unfold weight at hh ⊢
    cases (run s (t+1)).dir <;> simp only [move] <;> omega
  obtain ⟨ho,he⟩ := outer (X:=X) (B:=B) (p:=(run s t).pos) (d:=(run s t).dir)
    (T:=k.table) (by omega)
  refine Or.inr ⟨m,hm,Western.triangle_outside ht ho,?_⟩
  rw [he] at hp
  rw [(outer (X:=X) (T:=k.table) (d:=(run s (t+1)).dir) hh').2]
  exact hp

private theorem after_high (g : Zone s X B q) (f : Frame s X B t)
    (hx : (run s t).pos.1 = X) (hh : B+12 < weight (run s t).pos) :
    Behind X B (run s (t+1)) := by
  have hp := f.axis.trans (axisParity_run s (t+1)).symm
  have hu := g.high (t+1)
  have := g.cap
  have hm : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
  unfold axisParity at hp
  unfold Behind
  rw [hm] at hp hu ⊢
  cases hd : (run s (t+1)).dir <;> rw [hd] at hp hu <;>
    simp only [move,weight,Direction.horizontal,Bool.false_eq_true,↓reduceIte] at hh hp hu ⊢ <;>
    omega

theorem Waiting.step (w : Waiting s X B r t a) (g : Zone s X B r.q) (f : Frame s X B t)
    (h : (run s t).pos.1 < X ∨ B+12 < weight (run s t).pos) :
    Frame s X B (t+1) ∧ Here s X B r (t+1) := by
  obtain ⟨k,hf,hbit⟩ := w.bit
  have hpos : Behind X B (run s (t+1)) := by
    rcases w.xpos with hw | ⟨hx,_⟩
    · by_cases he : (run s (t+1)).pos.1 < X
      · exact .inl he
      have h' := eastEntry_positions (cut:=X-1) (s:=s) (t:=t) ⟨by omega,by omega⟩
      exact .inr ⟨by omega,.inl h'.2.2⟩
    · exact after_high g f hx (by omega)
  have f' := g.step_to f (by unfold Behind at hpos;omega)
  have hc : ColMask X B (run s (t+1)).board a := by
    intro z hz h₁ h₂
    change flip (run s t).board (run s t).pos z = _
    rw [flip_other _ (by intro he;subst z;omega)]
    exact w.col _ hz h₁ h₂
  have hw : (run s t).pos.1 < X+1 := by have := w.xpos;unfold Behind at this;omega
  refine ⟨f',a,Or.inr ⟨w.small,hc,w.tape.west hw,hpos,k,?_,hbit⟩⟩
  rcases h with h|h
  · exact flagAdvance hf f' (Nat.le_refl _) h
  · exact highFlag hf h

theorem port (f : Frame s X B t) (hx : (run s t).pos.1 = X) (he : (run s t).dir=.east)
    (hu : weight (run s t).pos ≤ B+12) : weight (run s t).pos-B ∈ ports := by
  cases t with
  | zero => rw [run_zero] at hx; have := f.west; omega
  | succ t =>
    have hm : (run s (t+1)).pos = move (run s t).pos .east := by rw [←he];rfl
    have hw : weight (run s (t+1)).pos = weight (run s t).pos+1 := by
      rw [hm]; simp [weight,move]; omega
    have hp := f.axis.trans (axisParity_run s (t+1)).symm
    simp only [axisParity,he,Direction.horizontal,ite_true] at hp
    have hx' : (run s (t+1)).pos.1 = (run s t).pos.1+1 := by rw [hm];rfl
    have hl := f.guard t (by omega) (by omega)
    simp only [ports,List.mem_cons,List.not_mem_nil,or_false]
    omega

#print axioms Waiting.step
end LangtonsAnt.Twelve.Energy.Cove
