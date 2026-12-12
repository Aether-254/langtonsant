import MouthCharge
import AxialEscape

/-!
# Controlling the sides of an arbitrary pocket

Only the left and upper boundary rays matter for the estimate on one
side layer. The translated axial current uses these local walls; the
whole path need not be confined between global coordinate bounds.
-/

namespace LangtonsAnt.Mouth

open AxialCurrent (Walls)
open DiagonalStrip (visitTimes)
open StripRow (view view_run)

noncomputable section
open scoped Classical

variable {X Y : Int} {s : State} {n W H d K : Nat}

theorem visits_eq (s : State) (p : Point) (n : Nat) :
    (visitTimes s p n).length = tally (fun q => q=p) s n := by
  unfold visitTimes tally times
  congr 2
  funext i
  simp

theorem miss_visits {p : Point} (hm : miss X Y W H p) (s : State) (n : Nat) :
    (visitTimes s p n).length ≤ spill X Y W H s n := by
  rw [visits_eq]
  exact tally_mono (fun q he => he ▸ hm) s n

private theorem quarter (s : State) (p : Point) (n : Nat) :
    visitTimes (rotateState .east s) (rotatePoint .east p) n = visitTimes s p n := by
  unfold visitTimes
  apply congrArg (fun f : Nat → Bool => (List.range n).filter f)
  funext j
  rw [rotate_run]
  simp [rotateState,rotatePoint,Prod.ext_iff,And.comm]

theorem near_left (hK : spill X Y W H s n ≤ K)
    (p : Point) (hx : p.1<X+d) (hy : Y≤p.2) :
    (visitTimes s p n).length+4 ≤ (2*K+4)*(4*H+1)^d := by
  have h (q : Point) (hq : miss X Y W H (-q.2,q.1)) :
      (visitTimes (rotateState .east s) q n).length ≤ K := by
    have hh := Nat.le_trans (miss_visits hq s n) hK
    rw [←quarter,show rotatePoint .east (-q.2,q.1)=q by simp [rotatePoint]] at hh
    exact hh
  have hw : Walls (rotateState .east s) n (rotatePoint .east p) H d K := by
    constructor
    · intro q he _ _
      simp only [rotatePoint] at he
      apply h
      simp only [miss]
      omega
    · intro q he h₀ _
      simp only [rotatePoint] at he h₀
      apply h
      simp only [miss]
      omega
  rw [←quarter]
  exact hw.polynomial (Nat.le_refl _)

def column (x Y : Int) (h : Nat) (p : Point) : Prop :=
  p.1=x ∧ Y≤p.2 ∧ p.2<Y+h

def shelf (X Y : Int) (d H : Nat) (p : Point) : Prop :=
  X≤p.1 ∧ p.1<X+d ∧ Y≤p.2 ∧ p.2<Y+H

theorem tally_empty {f : Point → Prop} (h : ∀ p, ¬f p) (s : State) (n : Nat) :
    tally f s n=0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [tally_step,ite_eq_right (h _),ih]

theorem left_column (hK : spill X Y W H s n ≤ K)
    (x : Int) (hx : x<X+d) (r : Nat) :
    tally (column x Y r) s n + 4*r ≤ r*((2*K+4)*(4*H+1)^d) := by
  induction r with
  | zero =>
    rw [tally_empty (f:=column x Y 0) (by intro p; unfold column; omega)]
    omega
  | succ r ih =>
    have ht := tally_le (f:=column x Y (r+1)) (g:=column x Y r)
      (h:=fun p => p=(x,Y+r))
      (by intro p; simp only [column,Prod.ext_iff]; omega) s n
    rw [←visits_eq] at ht
    have hu := near_left (d:=d) hK (x,Y+r) hx (by simp; omega)
    rw [Nat.succ_mul r]
    omega

theorem left_series (hK : spill X Y W H s n ≤ K) (d : Nat) :
    4*tally (shelf X Y d H) s n + (2*K+4)*(4*H+1) + 16*H*d ≤
      (2*K+4)*(4*H+1)^(d+1) := by
  induction d with
  | zero =>
    rw [tally_empty (f:=shelf X Y 0 H) (by intro p; unfold shelf; omega)]
    simp
  | succ d ih =>
    have ht := tally_le (f:=shelf X Y (d+1) H) (g:=shelf X Y d H)
      (h:=column (X+d) Y H) (by intro p; unfold shelf column; omega) s n
    have hc := left_column (d:=d+1) hK (X+d) (by omega) H
    rw [Nat.pow_succ _ (d+1),←Nat.mul_assoc (2*K+4),Nat.mul_add ((2*K+4)*(4*H+1)^(d+1)) (4*H) 1,
      Nat.mul_one,Nat.mul_succ (16*H)]
    rw [Nat.mul_comm ((2*K+4)*(4*H+1)^(d+1)) (4*H),Nat.mul_assoc 4 H]
    omega

end
end LangtonsAnt.Mouth
