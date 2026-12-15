import EchoPhase

/-!
# Compute the drift in the normalized frame

After T+P observations the candidate drift is already fixed. Only
T + J(P−L) colors need to be synthesized to recover a translating
representative. For a genuine drift of Manhattan length L = 4 and
period P = 104, this gives 1,300 colors after T, not 10,816.
-/
namespace LangtonsAnt.Pigment.Echo
open Ledger Fuse
set_option maxHeartbeats 0
variable {T P n : Nat} {v : Point} {f : FiniteState}

def drift (T P : Nat) (xs : List Bool) :=
  let g := model xs
  subPoint (g.run (T+P)).pos (g.run T).pos

def deadline (T P : Nat) (xs : List Bool) := T + cutoff P (stride (drift T P xs))

theorem estimate (a : frame f) (h : HighwayFrom f.toState T P v) (l : T+P≤n) :
    drift T P (tape f.toState n)=v := by
  let m := model (tape f.toState n)
  have x : m.toState.pos=f.toState.pos := a.1.symm
  have d : m.toState.dir=f.toState.dir := a.2.symm
  have e (k : Nat) (b : k≤n) : (m.run k).pos=(run f.toState k).pos := by
    have y := (route x d (shorten (framed a n).1 b)).1
    rw [←FiniteState.toState_run] at y
    exact y
  change subPoint (m.run (T+P)).pos (m.run T).pos=v
  rw [e _ l,e _ (by omega),(h T (Nat.le_refl _)).1]
  apply Prod.ext <;> simp only [subPoint] <;> omega

theorem recover (p : 0<P) (c : Clock T P f.toState) (l : T+P≤n) :
    EqualReads (model (tape f.toState (deadline T P (tape f.toState n)))).toState f.toState := by
  obtain ⟨g,u,_,e⟩ := place f
  obtain ⟨v,h⟩ := Clock.invariant _ _ e.symm c
  have eq (m : Nat) : tape g.toState m=tape f.toState m := tape_eq.mpr (fun k _ => e k)
  rw [←eq,←eq,deadline,estimate u h l]
  have y := trim_frame u h p (Nat.le_refl _)
  exact fun k => (y k).trans (e k)

#print axioms estimate
#print axioms recover
end LangtonsAnt.Pigment.Echo
