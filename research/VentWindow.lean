import VentRim
import VentCheck
import CoveWaiting

namespace LangtonsAnt.Twelve.Energy.Vent
open Sill

theorem phase_cases (r : Item) : phase r=0 ∨ phase r=1 ∨ phase r=2 ∨ phase r=3 := by
  unfold phase
  omega

theorem reach_bound (r : Item) : 1 ≤ reach r ∧ reach r ≤ 2 := by
  unfold reach
  split <;> decide

/-- D is the original cut, X the current one. No past upper bound
at D+1 is needed: the seal, when present, is prospective only. -/
structure Zone (s : State) (D X B : Int) (r : Item) (t : Nat) : Prop where
  rim : Rim s D B
  align : X+reach r=D+2
  closed : spent r → Sealed s D B t

variable {s : State} {D X B : Int} {t u : Nat} {r v : Item}

theorem Zone.range (g : Zone s D X B r t) : D ≤ X ∧ X ≤ D+1 := by
  have := g.align
  have := reach_bound r
  omega

theorem Zone.later (g : Zone s D X B r t) (hu : t ≤ u) : Zone s D X B r u :=
  ⟨g.rim,g.align,fun h => (g.closed h).later hu⟩

theorem Zone.replace (g : Zone s D X B r t) (h : phase v=phase r) (hu : t ≤ u) :
    Zone s D X B v u := by
  refine ⟨g.rim,?_,?_⟩
  · have hh := g.align; unfold reach at hh ⊢;rw [h];exact hh
  · unfold spent;rw [h];exact (g.later hu).closed

theorem Zone.step_to (g : Zone s D X B r t) (f : Frame s X B t)
    (hx : (run s (t+1)).pos.1 ≤ D+1) : Frame s X B (t+1) := by
  have := g.range
  refine ⟨f.west,f.fresh,f.axis,?_⟩
  intro j hj hw
  by_cases he : j=t+1
  · subst j
    have past : Brink.Clean s B (t+1) := fun i hi hp => (f.guard i (by omega) (by omega)).1
    exact ⟨g.rim.low _ (by omega) (by omega) past, fun _ => by omega⟩
  exact f.guard j (by omega) hw

theorem Zone.high (g : Zone s D X B r t) (hu : t ≤ u)
    (hx : X+roof r ≤ (run s u).pos.1) : weight (run s u).pos ≤ B+12 := by
  have ha := g.align
  have := phase_cases r
  unfold roof at hx
  unfold reach at ha
  by_cases h : phase r=3
  · apply g.closed (by unfold spent;omega) u hu
    simp [h] at hx ha
    omega
  apply g.rim.roof
  split at hx <;> split at ha <;> omega

theorem Zone.west (g : Zone s D X B r t) (f : Frame s X B t)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir=.west) :
    weight (run s t).pos ≤ B+12 := by
  have := g.range
  have hp := f.axis.trans (axisParity_run s t).symm
  simp only [axisParity,hd,Direction.horizontal,ite_true] at hp
  cases t with
  | zero => rw [run_zero] at hx;have := f.west;omega
  | succ t =>
    have hm : (run s (t+1)).pos = move (run s t).pos .west := by rw [←hd];rfl
    have h := g.rim.cap t (by rw [hm] at hx;simp only [move] at hx;omega)
    rw [hm] at hp ⊢
    simp only [move,weight] at h hp ⊢
    omega

#print axioms Zone.high
end LangtonsAnt.Twelve.Energy.Vent
