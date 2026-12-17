import OutriggerFront
import CairnShift

/-!
# Unrestricted observation times and a positional lag

No record existence assumption is needed. The threshold
in the frontier estimate can be taken to be K+1 already
at time zero, and the horizontal initial coordinate survives
with its sign, not replaced by a norm bound.
-/
namespace LangtonsAnt.Pigment.Ballast
open Palette Inlet Tack
open Cairn (chart)
open Wake (tax)
set_option maxHeartbeats 820000
variable {f : FiniteState} {s : State} {r : Direction} {o p q : Point}
  {K n i j t u v d : Nat} {H : Int}

theorem Law.origin (a : Law f K) (r : Direction) (v : Nat) :
    score r (run f.toState v).pos≤(v:Int)+14*K+37+2*X r f.toState.pos := by
  have h := a.frontier (H:=(K:Int)+1) (r:=r) (by omega) (fun i l => by omega) (Nat.zero_le v)
  have b := (toll f.toState r 0).2
  rw [run_zero] at b
  have w := (toll f.toState r v).1
  dsimp only at h
  unfold score
  split at h
  · omega
  split at h <;> omega

theorem score_add (r : Direction) (p q : Point) :
    score r (addPoint p q)=score r p+score r q := by
  simp only [score,Cairn.level_add,(shifted ..).1];omega

theorem Law.shift (a : Law f K) {T P : Nat} (h : Cairn.Shift f.toState T P p)
    (r : Direction) : score r p≤(P:Int) := by
  apply Int.le_of_not_gt
  intro c
  have b (k : Nat) : ∃ i≥T, score r (run f.toState T).pos-(T:Int)+k ≤
      score r (run f.toState i).pos-(i:Int) := by
    induction k with
    | zero => exact ⟨T,by omega,by omega⟩
    | succ k ih =>
      obtain ⟨i,l,m⟩ := ih
      exact ⟨i+P,by omega,by rw [h i l,score_add];omega⟩
  obtain ⟨i,_,w⟩ := b (14*(K:Int)+38+2*X r f.toState.pos+T-score r (run f.toState T).pos).toNat
  have z := a.origin r i
  omega

#print axioms Law.origin
#print axioms score_add
#print axioms Law.shift
end LangtonsAnt.Pigment.Ballast
