import RippleLattice
import RippleCross

/-!
# Consequences of the standard first-visit pattern on a translating orbit

This is a partial inverse only. Both the observed schedule and an
independently certified translating tail are hypotheses. The band
can have either sign and can use an arbitrary integer origin.
-/
namespace LangtonsAnt.Ripple.Fibre

variable {a : State} {U T P W d : Nat} {v : Point} {L : Int} {F : Frame}

theorem Profile.prices (h : Profile a U) (hr : HighwayFrom a T P v) (hp : 0<P)
    (hd : 0<d) (hv : v=F.shift d) (hh : Inside a T P F L W) :
    12*(P/104)≤d*((W+2)/2) ∧ 10*(P/104)≤d*((W+1)/2) ∧
    24*(P/104)≤d*(W+2) ∧ 22*(P/104)≤d*(W+1) := by
  have := h.lanes_even hr hv
  obtain ⟨s,h₃,rfl⟩ : ∃ s, 0<s ∧ d=2*s := ⟨d/2,by omega,by omega⟩
  obtain ⟨h₁,h₂,_⟩ := h.frame_price hr hp h₃ hv hh
  have hg := Nat.mul_le_mul_left s (show 2*((W+2)/2)≤W+2 by omega)
  have he := congrArg (fun r => s*r) (show (W+2)/2+(W+1)/2=W+1 by omega)
  rw [Nat.mul_add] at he
  rw [Nat.mul_left_comm] at hg
  simp only [Nat.mul_assoc 2 s]
  omega

theorem Profile.rigid (h : Profile a U) (hf : FiniteSupport a.board)
    (hr : HighwayFrom a T P v) (hp : 0<P) (hd : 0<d)
    (hv : v=F.shift d) (hh : Inside a T P F L W) (hw : d*((W+2)/2)<24) :
    P=104 ∧ DiagonalDrift v ∧ EventuallyStandard a := by
  have := (h.prices hr hp hd hv hh).1
  have := h.physical hr
  have hp₁ : P=104 := by omega
  subst P
  exact ⟨rfl,hr.period104_diagonal hf,h.short hf hp (by decide) (U:=T)
    (fun _ hj => hr.reads_periodic hj)⟩

def eastFrame : Frame := ⟨0,1,1,0,by decide⟩

theorem Profile.axial (h : Profile a U) (hf : FiniteSupport a.board)
    (hr : HighwayFrom a T P ((d:Int),0)) (hp : 0<P) (hd : 0<d)
    (hh : ∀ i, i<P → L≤(run a (T+i)).pos.2 ∧ (run a (T+i)).pos.2≤L+W) :
    208≤P ∧ 12*(P/104)≤d*((W+1)/2) ∧ 48≤d*(W+1) := by
  have hv : ((d:Int),0)=eastFrame.shift d := by simp [Frame.shift,eastFrame]
  have hs : Inside a T P eastFrame L W := by
    simpa [Inside,eastFrame,Frame.height,plane] using hh
  exact h.mixed hf hr hp hd hv (by decide) hs

theorem Profile.axial_two (h : Profile a U) (hf : FiniteSupport a.board)
    (hr : HighwayFrom a T P (2,0)) (hp : 0<P)
    (hh : ∀ i, i<P → L≤(run a (T+i)).pos.2 ∧ (run a (T+i)).pos.2≤L+W) :
    23≤W := by
  have := h.axial hf (d:=2) hr hp (by decide) hh
  omega

end LangtonsAnt.Ripple.Fibre
