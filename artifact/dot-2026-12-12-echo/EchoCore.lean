import LedgerActive
import LedgerModel

/-!
# Recovering a translating stream before every mark has been seen

For a positive start, trimming to the marks read in a sufficiently
long prefix already preserves every read. Unused initial marks have
no effect. The result concerns the reconstructed representative;
it does not assume that the original support was exhausted.
-/
namespace LangtonsAnt.Pigment.Echo
open Ledger Fuse
set_option maxHeartbeats 0
variable {f : FiniteState} {T P n : Nat} {v : Point}

theorem trim_frame (frame : Ledger.frame f) (h : HighwayFrom f.toState T P v)
    (p : 0<P) (l : T+cutoff P (stride v)≤n) :
    EqualReads (model (tape f.toState n)).toState f.toState := by
  let m := model (tape f.toState n)
  have x : m.toState.pos=f.toState.pos := frame.1.symm
  have d : m.toState.dir=f.toState.dir := frame.2.symm
  intro j
  suffices w : Same m.toState f.toState (j+1) from w j (by omega)
  apply (cylinder x d).mpr
  intro k _
  apply decide_eq_decide.mpr
  rw [on_frame frame]
  apply and_iff_right_of_imp
  intro b
  obtain ⟨q,e,y⟩ := active h p f.finiteSupport (decide_eq_true b) ⟨k,rfl⟩
  exact ⟨q,by omega,y⟩

theorem trim (c : Clock T P f.toState) (p : 0<P) (l : T+P*P≤n) :
    EqualReads (model (tape f.toState n)).toState f.toState := by
  obtain ⟨g,u,_,e⟩ := place f
  obtain ⟨v,h⟩ := Clock.invariant _ _ e.symm c
  have a := cutoff_le P (stride v) (stride_bounds (advance h) p).1
  have y := trim_frame u h p (show T+cutoff P (stride v)≤n by omega)
  have eq : tape g.toState n=tape f.toState n := tape_eq.mpr (fun k _ => e k)
  rw [eq] at y
  exact fun k => (y k).trans (e k)

#print axioms trim_frame
#print axioms trim
end LangtonsAnt.Pigment.Echo
