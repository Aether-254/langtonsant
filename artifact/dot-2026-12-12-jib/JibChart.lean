import JibVacancy
import SparReceipt

/-!
# The launch conditions used by the 30-step obstruction

Only three counts at one high first record are needed.
There is no requirement on the duration of the preceding gap.
-/
namespace LangtonsAnt.Pigment.Jib
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

def Bare (s : State) (t : Nat) (r : Direction) (o : Point) :=
  Ready s t r o ∧ profile s t r o 3=0 ∧ profile s t r o 4=0

theorem bare (z : Span f r t u o p) (l : u≤t+24) : Bare f.toState u r p := by
  obtain ⟨h,w⟩ := all z l
  exact ⟨h,w 3 (by decide),w 4 (by decide)⟩

theorem chart (v : High f u r p) (b : Bare f.toState u r p) :
    Spar.Chart (viewed f.toState u r p) := by
  obtain ⟨n,rfl,e⟩ := fresh v.site v.high
  obtain ⟨h,m,j⟩ := b
  rw [Ready,normalized] at h
  rw [normalized] at m j
  have x : (run (normalize r p f.toState) (n+3)).board (-3,1)=false := by
    rcases Yard.receipt e h with ⟨_,x⟩|⟨k,_⟩|⟨k,_⟩
    · exact x
    · omega
    omega
  have y := (e.hole (by decide : (4:Int)≠2)).mp j
  exact Spar.chart (Tack.long e h) x (Rudder.clean e m)
    (Lumen.first_lane e.toArrival (by decide) (by decide)) (Yard.white e.toArrival (by decide))
    (Skiff.white.mp ((Skiff.upper e (by decide : (4:Int)≠1)).trans y.1))
    (Lumen.first_lane e.toArrival (by decide) (by decide))


#print axioms bare
#print axioms chart
end LangtonsAnt.Pigment.Jib
