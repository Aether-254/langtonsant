import BasinLaceCycle

/-!
# Projected steady costs

A dense cluster of marked residues sharing an affected interval
pays once for that interval, even across residue zero. The resulting
coefficient for f starts of marked runs is 25 instead of 31.
-/
namespace LangtonsAnt.Basin.Lace
open Screen Spray Ripple.Fibre

def clustered (m q f : Nat) :=
  q+2*min m (q+2*f)+min m (q+4*f)+min m (q+6*f)+min m (q+11*f)

def weight (m : Nat) := min 1 m+2*min 3 m+min 5 m+min 7 m+min 12 m

variable {s : State} {T P K C : Nat} {v : Point}

theorem costs {m : Int} {xs : List Int} (hn : Normal m xs) (hm : 0≤m)
    (hu : xs.Nodup) : price m xs≤clustered m.natAbs xs.length (fronts m xs).length := by
  unfold price clustered
  dsimp only
  rw [shadow_one hn hu]
  have := count hn hm 3
  have := count hn hm 5
  have := count hn hm 7
  have := count hn hm 12
  omega

theorem Checked.clusters (a : Checked) (o : Oct.Checked) (h : HighwayFrom s T P v)
    (hp : 0<P) (hk : Grows (volume s) P K) :
    8*peak v≤K+clustered (peak v) (q s T P v) (f s T P v) := by
  apply Nat.le_trans (a.exact_cost o h hp hk)
  apply Nat.add_le_add_left
  simpa only [q,f,Int.natAbs_natCast] using
    costs (mask_normal s T P v) (Int.natCast_nonneg _) (mask_distinct s T P v)

theorem Checked.layer (a : Checked) (o : Oct.Checked) (h : HighwayFrom s T P v)
    (hp : 0<P) (hk : Grows (volume s) P K) :
    8*peak v≤K+6*q s T P v+25*f s T P v := by
  have := a.clusters o h hp hk
  unfold clustered at this
  omega

theorem weight_bound {m q f c : Nat} (hq : q≤m) (hf : f≤q) (hc : q≤c) :
    clustered m q f≤weight m*c := by
  have hh (w : Nat) : min m (w*q)≤min w m*c := by
    by_cases ho : w≤m
    · rw [Nat.min_eq_left ho]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left _ hc)
    rw [Nat.min_eq_right (by omega : m≤w)]
    by_cases hz : c=0
    · rw [show q=0 by omega,Nat.mul_zero];omega
    · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_mul_of_pos_right m (by omega))
  have := hh 1
  have := hh 3
  have := hh 5
  have := hh 7
  have := hh 12
  simp only [clustered,weight,Nat.add_mul,Nat.mul_assoc]
  omega

theorem Checked.limit (a : Checked) (o : Oct.Checked) (h : HighwayFrom s T P v)
    (hp : 0<P) (hk : Grows (volume s) P K) (hc : Grows (initiallyBlack s) P C) :
    8*peak v≤K+weight (peak v)*C :=
  Nat.le_trans (a.clusters o h hp hk) (Nat.add_le_add_left
    (weight_bound (q_le _ _ _ _) (f_le _ _ _ _) (q_gain h hp hc)) K)

theorem Checked.discovery (a : Checked) (o : Oct.Checked) (h : HighwayFrom s T P v)
    (hp : 0<P) (hk : Grows (volume s) P K) (hc : Grows (initiallyBlack s) P C) :
    8*peak v≤K+31*C := by
  have := a.layer o h hp hk
  have := q_gain h hp hc
  have := f_le s T P v
  omega

end LangtonsAnt.Basin.Lace
