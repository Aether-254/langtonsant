import TackSweep
import SluiceLink
import CairnGap

/-!
# The original high record starts each symbolic sweep

The first four steps do not depend on q₂. The longer sweep uses
q₂=3 and only fresh forward sites plus the forced rear colors.
-/
namespace LangtonsAnt.Pigment.Tack
open Inlet Sluice Palette
open Buoy (place)
set_option maxHeartbeats 790000
variable {s : State} {f : FiniteState} {r : Direction} {p o : Point} {n t j : Nat}

theorem front (e : Arrival s (n+3)) : Four (run s (n+3)) :=
  ⟨⟨e.origin,e.east⟩,(Cairn.automatic e).1,e.automatic.1,e.automatic.2.1,e.automatic.2.2⟩

theorem long (e : Fresh s n) (u : histogram s n 2=3) : Sweep (run s (n+3)) := by
  refine ⟨front e.toArrival,?_,?_,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro b
    have v : 0<count s (A 2) (n+1) := positive.mpr (e.neighbor.mp b)
    have h : count s (A 2) (n+1)=0 := e.three.mp u
    exact Nat.ne_of_gt v h
  · rw [board_unchanged_of_avoids]
    · exact e.clean _ (by decide)
    intro i l h
    by_cases b : i=n+2
    · rw [b,e.back_one.1] at h;contradiction
    have a := e.one (i:=i) (by omega)
    rw [h,show weight (-2,1)= -1 by rfl] at a;omega
  · rw [board_unchanged_of_avoids]
    · exact e.clean _ (by decide)
    intro i l h
    have a := e.past i l
    rw [h,show weight (-1,1)=0 by rfl] at a;omega
  exact (central_bit e).mpr (by omega)

def viewed (s : State) (t : Nat) (r : Direction) (o : Point) :=
  run (normalize r o s) t

structure High (f : FiniteState) (t : Nat) (r : Direction) (o : Point) : Prop where
  site : Record f.toState t r o
  high : 2*(radius f:Int)+3<Bight.level r o

def Ready (s : State) (t : Nat) (r : Direction) (o : Point) := profile s t r o 2=3

theorem High.first (z : High f t r o) : Four (viewed f.toState t r o) := by
  obtain ⟨m,rfl,a⟩ := fresh z.site z.high
  exact front a.toArrival

theorem High.second (z : High f t r o) (u : Ready f.toState t r o) :
    Rhythm (viewed f.toState t r o) := by
  obtain ⟨m,rfl,a⟩ := fresh z.site z.high
  rw [Ready,normalized] at u
  exact (long a u).rhythm

theorem step_back (h : (run (viewed s t r o) j).pos=p) :
    (run s (t+j)).pos=place r o p := by
  rw [Inlet.here,run_add]
  exact h

#print axioms front
#print axioms long
#print axioms High.first
#print axioms High.second
#print axioms step_back
end LangtonsAnt.Pigment.Tack
