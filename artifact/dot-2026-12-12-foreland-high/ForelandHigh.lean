import ForelandDiagonal
import LanyardWindow

/-!
# The signed frontier theorem applied to high first-east records

This optional bridge is independent of the local trajectory
analysis used to derive the previous 28-step bound.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

open Pigment Palette Pigment.Tack
variable {f : FiniteState} {r : Direction}

theorem high (u : EastClock) (z : High f i r p) (l : i≤N) :
    21*(Bight.level r (run f.toState N).pos-Bight.level r p)≤(N:Int)-i+cost 21 := by
  apply diagonal u r (Bight.level r p) l
  · intro t e
    change Bight.level r (run f.toState t).pos≤_
    by_cases w : t=i
    · rw [w,z.site.endAt];omega
    exact Int.le_of_lt (z.site.past t (by omega))
  intro t _ x
  change Bight.level r (run f.toState t).pos≤_
  apply Int.le_of_not_gt
  intro y
  have a := z.high
  have b : f.toState.board (run f.toState t).pos=false :=
    decide_eq_false (Bight.absent (f:=f) (o:=p) (r:=r) (by omega) (Int.le_of_lt y))
  rw [b] at x
  contradiction

theorem train (u : EastClock) {τ : Nat → Nat} {x : Nat → Point}
    (z : Lanyard.Block f r τ x N) :
    τ 0+42*N≤τ N+cost 21 := by
  by_cases h : N=0
  · subst N;omega
  have b := z 0 (by omega)
  have d := z (N-1) (by omega)
  rw [show N-1+1=N by omega] at d
  have v := z.level (Nat.le_refl N)
  have l : τ 0≤τ N := by
    apply Nat.le_of_not_lt
    intro k
    have w := b.first.site.past (τ N) k
    rw [d.last.endAt] at w;omega
  have k := high u b.first l
  rw [d.last.endAt] at k;omega

#print axioms high
#print axioms train
end LangtonsAnt.Foreland
