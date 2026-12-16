import SkegScore
import FinDelay

/-!
# Full-time diagonal progress or a gate within one extra update

On an odd level difference we may need to inspect through v+1:
the very first arrival at that unaligned level turns east on white.
-/
namespace LangtonsAnt.Pigment.Skeg
open Inlet Tack Palette
set_option maxHeartbeats 800000
variable {f : FiniteState} {r : Direction} {o : Point} {t v : Nat}

theorem aligned (z : High f t r o) (n : Nat)
    (h : Bight.level r o+2*(n:Int)≤Bight.level r (run f.toState v).pos) :
    Opening f r t v ∨ t+24*n≤v+4 := by
  obtain ⟨u,p,w,l,a,e⟩ := FinReach.through z n h
  rcases train a z.high with g|g
  · exact .inl (g.more l)
  exact .inr (by omega)

theorem window (z : High f t r o) (l : t≤v) :
    let y := Bight.level r (run f.toState v).pos-Bight.level r o
    Opening f r t (v+y.toNat%2) ∨
      12*y ≤ (v:Int)-t+(if y%2=0 then 4 else -7) := by
  let H := Bight.level r (run f.toState v).pos
  let y := H-Bight.level r o
  change Opening f r t (v+y.toNat%2) ∨ 12*y ≤ (v:Int)-t+(if y%2=0 then 4 else -7)
  by_cases w : y≤0
  · right;split <;> omega
  let n := (y/2).toNat
  have jump : H=Bight.level r o+y := by unfold y;omega
  split
  next he =>
    rcases aligned (v:=v) z n (by change _ ≤ H;unfold n;omega) with a|b
    · exact .inl (a.more (by omega))
    unfold n at b
    exact .inr (by omega)
  next he =>
    have high := z.high
    have h := FinReach.aligned z
    obtain ⟨k,u,g⟩ := FinReach.forward (f:=f) (r:=r) (v:=v) (H:=H)
      (by omega) (by omega) (Int.le_refl _)
    rcases aligned (v:=k) z (n+1) (by unfold n;omega) with a|b
    · exact .inl (a.more (by omega))
    unfold n at b
    exact .inr (by omega)

theorem release (z : High f t r o) (l : t≤v)
    (fast : (v:Int)-t+4<12*(Bight.level r (run f.toState v).pos-Bight.level r o)) :
    Opening f r t (v+1) := by
  rcases window z l with a|h
  · exact a.more (by omega)
  split at h <;> omega

#print axioms aligned
#print axioms window
#print axioms release
end LangtonsAnt.Pigment.Skeg
