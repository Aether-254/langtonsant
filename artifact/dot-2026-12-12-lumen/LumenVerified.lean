import LumenReduce
import LumenData

/-!
# One distant edit under a local record receipt

No claim is made that the receipt occurs on every trajectory. The
equivalences characterize this fixed launch tape, not all ways to
reach a highway. The times below need not be earliest onset times.
-/
namespace LangtonsAnt.Pigment.Lumen
open Palette Inlet Bight
open Buoy (place)
set_option maxHeartbeats 800000
variable {f : FiniteState} {r : Direction} {o : Point} {t N R : Nat}

theorem same_iff (a : High f t r o) :
    Echo (Local f t r o) ↔ Ready f t r o := a.iff checked

theorem short_iff (a : High f t r o) :
    Ready f t r o ↔ Fuse.Same (Local f t r o) starter.toState 53 := a.short checked

theorem path_iff (z : Record f.toState t r o) (b : 2*(radius f:Int)+3<Bight.level r o) :
    Fuse.Same (Local f t r o) starter.toState 53 ↔
      Seen f.toState t r o ∧ Extras (view r o f.toState t).board :=
  (short_iff ⟨z,by omega⟩).symm.trans (reduce z b)

theorem launch (a : High f t r o) (c : Ready f t r o)
    (n : N≤t) (w : 2*(R:Int)<Bight.level r o) :
    Dock.Extension f (add f o) N R 1 ∧
    Fuse.Same (add f o).toState f.toState t ∧
    readColor f.toState t=false ∧ readColor (add f o).toState t=true ∧
    (run (add f o).toState (t+247)).pos=place r o (5,2) ∧
    rotateDir (inverseRotation r) (run (add f o).toState (t+247)).dir=.north ∧
    (∃ v, DiagonalDrift v ∧ HighwayFrom (add f o).toState (t+247) 104 v ∧
      StandardHighwayFrom (add f o).toState (t+349) v) := by
  obtain ⟨p,d⟩ := land checked a c
  exact ⟨install checked a c n w,a.invisible.reads,a.changed.1,a.changed.2,p,d,phase checked a c⟩

theorem Repeated.direct (a : Repeated f.toState) : Quay.Direct f 1 :=
  (repeat_iff.mp a).direct checked

theorem Repeated.crest (a : Repeated f.toState) (l : Quay.Live f) :
    Tide.crest (Strata.trace f)≤f.black.length+1 :=
  a.direct.bound l

theorem obstructed (a : ¬Quay.Direct f 1) :
    ∃ K : Nat, ∀ t r o, (K:Int)<Bight.level r o → Record f.toState t r o →
      Seen f.toState t r o → ¬Extras (view r o f.toState t).board := by
  apply Classical.byContradiction
  intro q
  apply a
  apply Repeated.direct
  intro K
  apply Classical.byContradiction
  intro v
  exact q ⟨K,fun t r o h e p x => v ⟨t,r,o,h,e,p,x⟩⟩

#print axioms same_iff
#print axioms short_iff
#print axioms path_iff
#print axioms launch
#print axioms Repeated.direct
#print axioms Repeated.crest
#print axioms obstructed
end LangtonsAnt.Pigment.Lumen
