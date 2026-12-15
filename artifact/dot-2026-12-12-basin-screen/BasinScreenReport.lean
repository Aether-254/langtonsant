import BasinScreenOrient

/-!
# Physical steady pressure with the exact dark shadow

K is the steady increase in the number of distinct visited sites over
the positive period P. Neither the initial support nor the background
ahead of the translating motion needs to be finite.
-/
namespace LangtonsAnt.Basin.Screen
open Tier Spray Ripple.Fibre

def East (R : Nat) :=
  ∀ {s : State} {P : Nat} {v : Point}, HighwayFrom s 0 P v → 0<P → 0<v.1 →
    (5+R)*v.1.natAbs≤(rankZeroReps P (readColor s)).length+cost v.1 (residues s P v) R

variable {s : State} {P T K C R : Nat} {v : Point}

theorem East.classes_bound (he : East R) (h : HighwayFrom s T P v) (hp : 0<P) :
    (5+R)*peak v≤(rankZeroReps P (readColor (run s T))).length+
      cost (peak v) (mask s T P v) R := by
  by_cases hz : peak v=0
  · rw [hz,Nat.mul_zero];exact Nat.zero_le _
  have hh := he ((onset h).rotate (facing v)) hp (by rw [face];omega)
  rw [face,show readColor (rotateState (facing v) (run s T))=readColor (run s T) from
    funext (rotate_readColor _ _)] at hh
  rw [mask,ite_eq_right hz]
  simpa using hh

theorem East.exact_cost (he : East R) (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) :
    (5+R)*peak v≤K+cost (peak v) (mask s T P v) R := by
  rw [←(occupied h hp).mp hk]
  exact he.classes_bound h hp

theorem East.clustered (he : East R) (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) :
    (5+R)*peak v≤K+price (peak v) (q s T P v) (f s T P v) R := by
  apply Nat.le_trans (he.exact_cost h hp hk)
  apply Nat.add_le_add_left
  simpa only [q,f,Int.natAbs_natCast] using
    cost_le (mask_normal s T P v) (Int.natCast_nonneg _) (mask_distinct s T P v) R

theorem six : East 1 := east

theorem exact_cost (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K) :
    6*peak v≤K+cost (peak v) (mask s T P v) 1 := six.exact_cost h hp hk

theorem clustered (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K) :
    6*peak v≤K+price (peak v) (q s T P v) (f s T P v) 1 := six.clustered h hp hk

theorem layers (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K) :
    2*peak v≤K ∧ 3*peak v≤K+q s T P v ∧ 5*peak v≤K+3*q s T P v+4*f s T P v ∧
      6*peak v≤K+4*q s T P v+12*f s T P v := by
  have hh := clustered h hp hk
  have := q_le s T P v
  unfold price at hh
  omega

theorem discovery (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K)
    (hc : Grows (initiallyBlack s) P C) :
    2*peak v≤K ∧ 3*peak v≤K+C ∧ 5*peak v≤K+7*C ∧ 6*peak v≤K+16*C := by
  obtain ⟨ha,hb,hc',hd⟩ := layers h hp hk
  have := q_gain h hp hc
  have := f_le s T P v
  omega

end LangtonsAnt.Basin.Screen
