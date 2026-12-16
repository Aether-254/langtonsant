import SparLedger
import FinFront

/-!
# The rate from a single high record to any later endpoint

If the endpoint is on the opposite parity, its first arrival
buys one more eastward update at a net saving of eleven. In that
case the terminal correction is only three updates.
-/
namespace LangtonsAnt.Pigment.SparRate
open Palette Inlet Tack
set_option maxHeartbeats 800000
variable {f : FiniteState} {r : Direction} {o : Point} {t v : Nat}

theorem aligned (z : High f t r o) (n : Nat)
    (h : Bight.level r o+2*(n:Int)≤Bight.level r (run f.toState v).pos) :
    t+24*n≤v+14 := by
  obtain ⟨u,p,w,l,a,e⟩ := FinReach.through z n h
  exact Nat.le_trans (steps a z.high n e) (by omega)

theorem window (z : High f t r o) (l : t≤v) :
    12*(Bight.level r (run f.toState v).pos-Bight.level r o) ≤ (v:Int)-t+
      (if (Bight.level r (run f.toState v).pos-Bight.level r o)%2=0 then 14 else 3) := by
  let H := Bight.level r (run f.toState v).pos
  let y := H-Bight.level r o
  change 12*y ≤ (v:Int)-t+(if y%2=0 then 14 else 3)
  by_cases w : y≤0
  · split <;> omega
  let n := (y/2).toNat
  have jump : H=Bight.level r o+y := by unfold y;omega
  split
  next he =>
    have a := aligned (v:=v) z n (by change _ ≤ H;unfold n;omega)
    unfold n at a
    omega
  next he =>
    have high := z.high
    have h := FinReach.aligned z
    obtain ⟨k,u,g⟩ := FinReach.forward (f:=f) (r:=r) (v:=v) (H:=H)
      (by omega) (by omega) (Int.le_refl _)
    have q := aligned (v:=k) z (n+1) (by unfold n;omega)
    unfold n at q
    omega

theorem any (z : High f t r o) (l : t≤v) :
    12*(Bight.level r (run f.toState v).pos-Bight.level r o)≤(v:Int)-t+14 := by
  have h := window z l
  split at h <;> omega

#print axioms aligned
#print axioms window
#print axioms any
end LangtonsAnt.Pigment.SparRate
