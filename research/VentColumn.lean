import VentLoop

namespace LangtonsAnt.Twelve.Energy.Vent
open Sill DiagonalStrip EastExcursionReplay

variable {s : State} {X D B : Int} {n i a t A : Nat} {rows : Nat → Item}

/-- Resolve a leading high pair. If this is the second overhanging
column, changing rows on the same tape records the seal. -/
theorem overhang (hi : i<n) (g : Zone s D X B (rows i) t) (f₁ : Frame s X B (t+1))
    (ha : a < 8192) (hc : ColMask X B (run s t).board a)
    (hz : Tape (X+1) B (run s t).board (rows i).z)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir.horizontal = true)
    (hu : weight (run s t).pos ≤ B+12) (hh : B+12 < weight (run s (t+1)).pos)
    (extra : weight (run s t).pos-B=12 →
      a.testBit 12 = ((run s t).dir == .east) → TopOK n rows i a) :
    Progress s D B rows n t := by
  have hx₁ : (run s (t+1)).pos.1=X := (same_x_after_turn hd).trans hx
  have hm : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
  have hn : (run s (t+1)).dir=.north ∧ weight (run s t).pos-B=12 ∧
      weight (run s (t+1)).pos=B+13 := by
    rw [hm] at hh hx₁ ⊢
    cases he : (run s (t+1)).dir <;> rw [he] at hh hx₁ <;>
      simp [move,weight] at hu hh hx₁ ⊢ <;> omega
  obtain ⟨hn,hy,hy₁⟩ := hn
  have hbit : a.testBit 12 = ((run s t).dir == .east) := by
    change turn ((run s t).board (run s t).pos) (run s t).dir=.north at hn
    rw [hc _ hx (by omega) hu,hy] at hn
    change turn (a.testBit 12) (run s t).dir=.north at hn
    cases d : (run s t).dir <;> rw [d] at hn hd <;>
      cases e : a.testBit 12 <;> rw [e] at hn <;> first | contradiction | rfl
  have ha' : a ^^^ 2^12 < 8192 := Nat.xor_lt_two_pow (n:=13) ha (by decide)
  have hc' : ColMask X B (run s (t+2)).board (a ^^^ 2^12) := by
    have h := hc.flip_here hx (by omega) hu
    rw [hy] at h
    intro z h₀ h₁ h₂
    change flip (run s (t+1)).board (run s (t+1)).pos z = _
    rw [flip_other _ (by intro he;subst z;omega)]
    exact h z h₀ h₁ h₂
  have hok := extra hy hbit
  have he : (run s (t+2)).dir=.west ∨ (run s (t+2)).dir=.east := by
    change turn ((run s (t+1)).board (run s (t+1)).pos) (run s (t+1)).dir = .west ∨
      turn ((run s (t+1)).board (run s (t+1)).pos) (run s (t+1)).dir = .east
    rw [hn]
    cases (run s (t+1)).board (run s (t+1)).pos <;> decide
  rcases he with hd₂ | hd₂
  case inr => exact loop hi g f₁ ha hc hz hx hy hx₁ hy₁ hn hd₂ hok
  have hm₂ : (run s (t+2)).pos = move (run s (t+1)).pos .west := by rw [←hd₂];rfl
  have hx₂ : (run s (t+2)).pos.1=X-1 := by rw [hm₂];simp only [move,hx₁]
  have hy₂ : weight (run s (t+2)).pos-B=12 := by
    rw [hm₂];simp only [weight,move] at hy₁ ⊢;omega
  have hz' : Tape (X+1) B (run s (t+2)).board (rows i).z :=
    (hz.west (p:=(run s t).pos) (by omega)).west (p:=(run s (t+1)).pos) (by omega)
  have := g.range
  have f₂ : Frame s X B (t+2) := (g.later (Nat.le_succ _)).step_to f₁ (by
    change (run s (t+2)).pos.1 ≤ D+1;omega)
  by_cases hp : phase (rows i)=0 ∨ phase (rows i)=3
  · exact top_progress hi (g.later (u:=t+2) (by omega)) f₂ (by omega)
      ha' hc' hz' hx₂ hy₂ hd₂ (hok.2.1 hp)
  have hX : X=D+1 := by
    have := g.align
    rw [reach,ite_eq_right hp] at this
    omega
  have hp' : phase (rows i)=1 := by
    have := phase_cases (rows i)
    by_cases he : phase (rows i)=2
    · have := g.closed (by unfold spent;omega) (t+1) (by omega) (by omega)
      omega
    omega
  obtain ⟨j,hj,hph,hzj,hbj⟩ := hok.2.2 hp'
  have hseal := g.rim.seal (by omega) hy₁ hn
  have g' : Zone s D X B (rows j) (t+2) :=
    ⟨g.rim,by simp [reach,hph];omega,fun _ => hseal.later (by omega)⟩
  rw [←hzj] at hz'
  exact top_progress hj g' f₂ (by omega) ha' hc' hz' hx₂ hy₂ hd₂ hbj

theorem across (hi : i<n) (g : Zone s D X B (rows i) t) (f : Frame s X B t)
    (ha : a < 8192) (hA : A.testBit a = true)
    (hc : ColMask X B (run s t).board a) (hz : Tape (X+1) B (run s t).board (rows i).z)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir.horizontal = true)
    (hu : weight (run s t).pos ≤ B+12)
    (ht : transfer A (rows i) (weight (run s t).pos-B) (run s t).dir = true)
    (extra : weight (run s t).pos-B=12 →
      a.testBit 12 = ((run s t).dir == .east) → TopOK n rows i a) :
    Progress s D B rows n t := by
  have hx' : (run s (t+1)).pos.1=X := (same_x_after_turn hd).trans hx
  have f₁ := g.step_to f (by have := g.range;omega)
  by_cases hh : B+12 < weight (run s (t+1)).pos
  · exact overhang hi g f₁ ha hc hz hx hd hu hh extra
  obtain ⟨f',h,he⟩ := Cove.ordinary f₁ f ha hA hc hz hx hd hu ht hh
  exact ⟨X,i,t+2,by omega,hi,f',g.later (by omega),h,fun v => (he v).elim⟩

theorem At.west (h : At s D X B rows n i t) (w : Cove.Waiting s X B (rows i) t a)
    (hl : left n rows (rows i) = true) : Progress s D B rows n t := by
  by_cases h' : (run s t).pos.1 < X ∨ B+12 < weight (run s t).pos
  · exact h.wait w h'
  obtain ⟨hx,hd⟩ := w.xpos.resolve_left (by omega)
  have hd := hd.resolve_right (by omega)
  obtain ⟨k,hf,hbit⟩ := w.bit
  have hp := Cove.port h.frame hx hd (by omega)
  have hg := flagExit hf h.frame (Nat.le_refl _) hd hx hp (w.col.join w.tape w.small)
  have hc := (Bool.and_eq_true_iff.mp hl).1
  obtain ⟨hS,htr⟩ := Cove.left_sound hc w.small hbit hp hg
  rw [←hd] at htr
  refine across h.index h.region h.frame w.small hS w.col w.tape hx (by rw [hd];rfl)
    (by omega) htr ?_
  intro hy hb
  rw [hy] at hS
  rw [hd] at hb
  exact left_top hl w.small hS hb

#print axioms At.west
end LangtonsAnt.Twelve.Energy.Vent
