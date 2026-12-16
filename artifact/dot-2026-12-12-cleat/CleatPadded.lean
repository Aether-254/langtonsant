import CleatTrain
import CleatFee

/-!
# Transferring a terminal debit to a later inspection time

Six extra units are available only if a ten-step occurrence
ends among the last six inspected times. Its ordinary four-unit
charge is still included, just as for all other occurrences.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

theorem padded (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) (l : u≤v) :
    13*(Bight.level r p-Bight.level r o)≤(v:Int)-t+cost f r t v := by
  have h := train z b
  have m := paid_mono (f:=f) (r:=r) (t:=t) l
  unfold cost
  split at h
  next x =>
    by_cases c : v<u+6
    · rw [ite_eq_left (show Late f r t v from ⟨u,l,c,x⟩)]
      omega
    split <;> omega
  split <;> omega

theorem aligned (z : High f t r o) (n : Nat)
    (h : Bight.level r o+2*(n:Int)≤Bight.level r (run f.toState u).pos)
    (l : u≤v) : t+26*n≤v+cost f r t v := by
  obtain ⟨j,p,w,b,a,e⟩ := FinReach.through z n h
  have y := padded a z.high (Nat.le_trans b l)
  omega

#print axioms padded
#print axioms aligned
end LangtonsAnt.Pigment.Cleat
