import BasinTierRate
import BasinSprayWindows

/-!
# Arbitrary first-visit windows and steady gains

The piecewise formula counts the actual partial columns near the
endpoint; the linear version is valid also on the shortest windows.
No assumption on support or inaccessible initial colors is needed.
-/
namespace LangtonsAnt.Basin.Tier
open Spray Ripple.Fibre Oblique.Clock

variable {s : State} {T P K C : Nat} {v : Point}

theorem orient_cost (R : Nat) (s : State) (n : Nat)
    (east : ∀ u : State, total ((run u n).pos.1-u.pos.1).toNat R≤
      volume u n+(7+R*9)*initiallyBlack u n) :
    total (travel s n) R≤volume s n+(7+R*9)*initiallyBlack s n := by
  obtain ⟨r,hr⟩ := align_range s n
  have he := east (rotateState r s)
  have hv : volume (rotateState r s) n=volume s n := by
    rw [volume,volume,show readColor (rotateState r s)=readColor s from
      funext (rotate_readColor r s)]
  rw [hv,black_turn,hr,Int.toNat_natCast] at he
  exact he

theorem exact_cost (s : State) (n : Nat) :
    total (travel s n) 1≤volume s n+16*initiallyBlack s n := by
  apply orient_cost 1
  intro u
  rw [←reach_volume]
  exact endpoints (all_points u n) (drawn u n)

theorem window (s : State) (i n : Nat) :
    6*peak (subPoint (run s (i+n)).pos (run s i).pos)≤
      volume (run s i) n+16*initiallyBlack (run s i) n+17 := by
  rw [run_add]
  have hh := exact_cost (run s i) n
  unfold total travel at hh
  omega

theorem beyond_nine (d : Nat) (h : 9≤d) : total d 1+17=6*d := by
  unfold total;omega

theorem budget (s : State) (L : List Point) (h : ∀ p, s.board p=true → p∈L) (n : Nat) :
    6*travel s n≤volume s n+16*L.length+17 := by
  have hm : initiallyBlack s n≤L.length :=
    (Survey.unique s s.board n).length_le_of_subset
      (fun _ hp => h _ (Survey.arrivals_iff.mp hp).2)
  have hh := exact_cost s n
  unfold total at hh;omega

theorem identify (h : HighwayFrom s T P v) (hp : 0<P)
    (hc : Grows (initiallyBlack s) P C) :
    (dark P (readColor (run s T))).length=C := by
  obtain ⟨A,hA⟩ := hc
  obtain ⟨B,hB⟩ := black_growth h hp
  have hh := hA (A+B) (by omega)
  rw [hB _ (by omega)] at hh
  exact Nat.add_left_cancel hh

theorem limit (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) (hc : Grows (initiallyBlack s) P C) :
    6*peak v≤K+(min 1 (peak v)+2*min 3 (peak v)+min 9 (peak v))*C := by
  have hh := quotient h hp
  rw [(occupied h hp).mp hk,identify h hp hc,weight,Nat.one_mul] at hh
  exact hh

theorem limit_uniform (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) (hc : Grows (initiallyBlack s) P C) :
    6*peak v≤K+16*C := by
  apply Nat.le_trans (limit h hp hk hc)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right C (by omega)) _

end LangtonsAnt.Basin.Tier
