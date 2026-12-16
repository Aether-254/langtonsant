import TipSeed

/-!
# Coupling the actual queries to a finite triangular restart
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

variable {m d n : Nat} {s : State} {X Y : Int}

theorem crop_agrees (h : Interval m false s X Y) (hd : s.pos=(X,Y+↑d)) :
    AgreesBelow (↑m) (rotateState .east (seed m d (crop m s X Y)).s)
      (rotateState .east (translate (-X,-Y) s)) := by
  constructor
  · simp only [seed,rotateState,rotatePoint,translate,addPoint,hd,Prod.mk.injEq]
    omega
  · exact congrArg (rotateDir .east) h.heading.symm
  intro p hp
  simp only [weight,seed,rotateState,rotatePoint,inverseRotation,translate,subPoint] at hp ⊢
  rw [pixel_exact h _ (by dsimp only;omega)]
  dsimp only
  rw [show X+ -p.2= -p.2- -X by omega,show Y+p.1=p.1- -Y by omega]

/-- The comparison uses only the actual queried positions in the old run.
In particular, the last arrival (not necessarily its color) is recovered. -/
theorem crop_positions (p : Trail m false s X Y n) (hn : 0<n)
    (hd : s.pos=(X,Y+↑d)) (j : Nat) (hj : j≤delay m*n) :
    (run (seed m d (crop m s X Y)).s j).pos =
      ((run s j).pos.1-X,(run s j).pos.2-Y) := by
  have hg := (crop_agrees (first p hn) hd).run j (by
    intro i hi
    have hh := query p i (Nat.lt_of_lt_of_le hi hj)
    rw [rotate_run,translate_run]
    simp only [weight,rotateState,rotatePoint,translate,addPoint]
    omega)
  have he := hg.1
  rw [rotate_run,rotate_run,translate_run] at he
  simp only [rotateState,rotatePoint,translate,addPoint,Prod.mk.injEq] at he
  exact Prod.ext (by dsimp only;omega) (by dsimp only;omega)

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.crop_agrees
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.crop_positions
