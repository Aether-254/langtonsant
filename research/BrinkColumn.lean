import BrinkReplay

/-! One step in the western half-plane, or one pair on the leading column.
Only the past ribbon is available to the phase gate. -/
namespace LangtonsAnt.Twelve.Energy.Brink
open WidthTen (pairStep)
open Sloped DiagonalStrip EastExcursionReplay

variable {s : State} {upper : Bool} {X B : Int} {q t a A : Nat} {r : Item}

structure Waiting (s : State) (X B : Int) (r : Item) (t a : Nat) : Prop where
  small : a < 8192
  col : ColMask X B (run s t).board a
  tape : Tape (X+1) B (run s t).board r.z
  xpos : (run s t).pos.1 < X ∨ ((run s t).pos.1=X ∧ (run s t).dir=.east)
  bit : ∃ k, Flag k X B (run s t) ∧ (r.west k).testBit a = true

def Here (s : State) (X B : Int) (r : Item) (t : Nat) : Prop :=
  ∃ a, AtRight s X B ⟨r.z,r.l⟩ t a ∨ Waiting s X B r t a

theorem Here.bound (h : Here s X B r t) : (run s t).pos.1 ≤ X+1 := by
  obtain ⟨_,h|h⟩ := h
  · have := h.xpos; omega
  · have := h.xpos; omega

theorem Boundary.step_to (g : Boundary upper s X B q) (hq : 0 < q) (f : Frame s X B t)
    (hx : (run s (t+1)).pos.1 ≤ X) : Frame s X B (t+1) := by
  refine ⟨f.west,f.fresh,f.axis,?_⟩
  intro j hj hw
  by_cases he : j=t+1
  · subst j
    have past : Clean s B (t+1) := fun i hi hp => (f.guard i (by omega) (by omega)).1
    exact ⟨g.low _ hw (.inr (by omega)) past,fun hx' => g.high _ hx' (.inr (by omega))⟩
  exact f.guard j (by omega) hw

/-- The intermediate vertical point has odd height relative to B.
Therefore the last step of the pair is bounded even if it is just
outside the observed window. -/
theorem Boundary.pair (g : Boundary upper s X B q) (hq : 0 < q) (f : Frame s X B t)
    (hx : (run s t).pos.1 = X) (hd : (run s t).dir.horizontal = true) :
    Frame s X B (t+2) ∧ B ≤ weight (run s (t+2)).pos ∧ weight (run s (t+2)).pos ≤ B+12 := by
  have hx' : (run s (t+1)).pos.1=X := (same_x_after_turn hd).trans hx
  have f' := g.step_to hq f (Int.le_of_eq hx')
  have hv : (run s (t+1)).dir.horizontal = false := by
    change (turn ((run s t).board (run s t).pos) (run s t).dir).horizontal = false
    cases he : (run s t).dir <;> rw [he] at hd <;>
      first | contradiction | cases (run s t).board (run s t).pos <;> rfl
  have hi := f'.guard.right (Nat.le_refl _) (by omega)
  have hp := f.axis.trans (axisParity_run s (t+1)).symm
  simp only [axisParity,hv,Bool.false_eq_true,ite_false,Int.add_zero] at hp
  have hi' : B ≤ weight (run s (t+2)).pos ∧ weight (run s (t+2)).pos ≤ B+12 := by
    change B ≤ weight (move (run s (t+1)).pos (run s (t+2)).dir) ∧
      weight (move (run s (t+1)).pos (run s (t+2)).dir) ≤ B+12
    unfold weight at hp hi ⊢
    cases (run s (t+2)).dir <;> simp only [move] <;> omega
  have prev : Before s X B (t+2) := fun i hi => f'.guard i (by omega)
  exact ⟨⟨f.west,f.fresh,f.axis,prev.add hi'⟩,hi'⟩

theorem across (g : Boundary upper s X B q) (hq : 0 < q) (f : Frame s X B t)
    (ha : a < 8192) (hA : A.testBit a = true)
    (hc : ColMask X B (run s t).board a) (hz : Tape (X+1) B (run s t).board r.z)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir.horizontal = true)
    (ht : transfer A r (weight (run s t).pos-B) (run s t).dir = true) :
    Frame s X B (t+2) ∧ Here s X B r (t+2) := by
  obtain ⟨f',h₂⟩ := g.pair hq f hx hd
  have h := f.guard.right (Nat.le_refl _) (by omega)
  have hx' : (run s (t+1)).pos.1 = X := (same_x_after_turn hd).trans hx
  have h₁ := f'.guard.right (i:=t+1) (by omega) (by omega)
  obtain ⟨hv,hc',hx',hy',hd',hh,hz',hg⟩ := pair_step hc hz hx hd h h₁ h₂
  obtain ⟨ha',hA'⟩ := transfer_sound ht hA ha (by omega) hv hg
  let out := pairStep a (weight (run s t).pos-B) (run s t).dir
  refine ⟨f',out.1,?_⟩
  change (run s (t+2)).pos.1=X+WidthTen.dx out.2.2 at hx'
  change (run s (t+2)).dir=out.2.2 at hd'
  change out.2.2.horizontal=true at hh
  change weight (run s (t+2)).pos-B=out.2.1 at hy'
  change (r.target out.2.2 out.2.1).testBit out.1=true at hA'
  cases he : out.2.2 <;> rw [he] at hh hx' hd' hA'
  · contradiction
  · exact Or.inl ⟨ha',hc',hz',hx',hd',by rw [hy']; exact hA'⟩
  · contradiction
  · change (run s (t+2)).pos.1=X+(-1) at hx'
    refine Or.inr ⟨ha',hc',hz',Or.inl (by omega),_,f'.arrive (Nat.le_refl _) (by omega) hd',?_⟩
    rw [hy']; exact hA'

private theorem port (f : Frame s X B t) (hx : (run s t).pos.1 = X) (he : (run s t).dir=.east) :
    weight (run s t).pos-B ∈ ports := by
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
    have hh := f.guard.right (Nat.le_refl _) (by omega)
    simp only [ports,List.mem_cons,List.not_mem_nil,or_false]
    omega

theorem Waiting.advance (w : Waiting s X B r t a)
    (g : Boundary upper s X B r.q) (hq : 0 < r.q) (f : Frame s X B t) (hl : leftCheck r = true) :
    ∃ v, t < v ∧ Frame s X B v ∧ Here s X B r v := by
  obtain ⟨k,hf,hbit⟩ := w.bit
  rcases w.xpos with hw | ⟨hx,hd⟩
  · have hpos : (run s (t+1)).pos.1 < X ∨
        ((run s (t+1)).pos.1=X ∧ (run s (t+1)).dir=.east) := by
      by_cases he : (run s (t+1)).pos.1 < X
      · exact .inl he
      have h := eastEntry_positions (cut:=X-1) (s:=s) (t:=t) ⟨by omega,by omega⟩
      exact .inr ⟨by omega,h.2.2⟩
    have f' := g.step_to hq f (by omega)
    have hc : ColMask X B (run s (t+1)).board a := by
      intro z hz h₁ h₂
      change flip (run s t).board (run s t).pos z = _
      rw [flip_other _ (by intro he;subst z;omega)]
      exact w.col _ hz h₁ h₂
    exact ⟨t+1,by omega,f',a,Or.inr ⟨w.small,hc,w.tape.west (by omega),hpos,
      k,flagAdvance hf f' (Nat.le_refl _) hw,hbit⟩⟩
  · have hp := port f hx hd
    have hg := flagExit hf f (Nat.le_refl _) hd hx hp (w.col.join w.tape w.small)
    obtain ⟨S,hS,htr⟩ := leftCheck_sound hl w.small hbit hp hg
    rw [←hd] at htr
    exact ⟨t+2,by omega,across g hq f w.small hS w.col w.tape hx (by rw [hd]; rfl) htr⟩

#print axioms across
#print axioms Waiting.advance
end LangtonsAnt.Twelve.Energy.Brink
