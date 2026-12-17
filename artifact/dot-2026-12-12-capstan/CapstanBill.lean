import CapstanFlux
import FreshFees

/-!
# Embed the pre-existing consecutive-cut bill

All cut entries counted at a step are included in the
half-line flux. The unit horizontal step length prevents
two adjacent cuts from both charging the same update.
-/
namespace LangtonsAnt.Foreland.Capstan
open Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

open EastExcursionReplay FreshPieces

theorem slice (s : State) (U : Int) (N n : Nat) :
    total s (N+1) U n≤total s N U n+tick s (U-n) N := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h : (eastEntries (U-n) s (N+1)).length =
        (eastEntries (U-n) s N).length +
          if x s N<U-n ∧ U-n≤x s (N+1) then 1 else 0 := by
      unfold x
      by_cases b : (run s N).pos.1<U-n ∧ U-n≤(run s (N+1)).pos.1 <;>
        simp [-run_succ,eastEntries,List.range_succ,b]
    have a : x s (N+1)≤x s N+1 := by
      simp only [x,run_succ,step]
      cases turn ((run s N).board (run s N).pos) (run s N).dir <;>
        simp only [move] <;> omega
    rw [total,total,h]
    unfold tick press at ih ⊢
    split at ih <;> split <;> split <;> omega

theorem cuts (s : State) (U : Int) (n N : Nat) :
    total s N U n≤flux s (U-n) N := by
  induction N with
  | zero =>
    rw [flux]
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => simpa [total,eastEntries] using ih
  | succ N ih =>
    rw [flux]
    exact Nat.le_trans (slice s U N n) (Nat.add_le_add ih (Nat.le_refl _))

def FreshBill : Prop :=
  ∀ (s : State), (∀ p : Point, s.pos.1<p.1 → s.board p=false) →
    ∀ N n : Nat, s.pos.1+n=x s N →
      due n+4*(n-13)≤total s N (x s N) n

theorem FreshBill.recover (a : FreshBill) (b d : Nat) (h : ∀ n, b*n≤due n+4*(n-13)+d) :
    Rate b d := by
  intro s w N
  by_cases l : s.pos.1≤x s N
  · let n := (x s N-s.pos.1).toNat
    have e : s.pos.1+n=x s N := by unfold n;omega
    have k := cuts s (x s N) n N
    rw [show x s N-n=s.pos.1 by omega] at k
    exact Nat.le_trans (h n) (Nat.add_le_add (Nat.le_trans (a s w N n e) k) (Nat.le_refl _))
  rw [show (x s N-s.pos.1).toNat=0 by omega,Nat.mul_zero]
  exact Nat.zero_le _

#print axioms slice
#print axioms cuts
#print axioms FreshBill.recover
end LangtonsAnt.Foreland.Capstan
