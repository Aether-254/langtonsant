import QuietEdgeTent

/-!
# Clipping at arbitrary snapshots on either side

The profile is allowed to have a plateau at the peak. On each
side any remaining height w at distance d from the center forces
an additive surcharge w·max(0,d−(m−w)) over the triangular bill.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankEdge
open RankClip (profile past future clipped)
open RankArea (cost)
open Tubes (area)

def delay (m d w : Nat) := w*(d-(m-w))

variable {s : State} {xs : List Point} {n a z i j : Nat}

theorem elapsed (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    xs.length≤n := by
  have := triangle hd hb 0
  rw [start_zero hd hb] at this
  unfold tent at this
  omega

theorem prior_toll (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (hi : i≤n) :
    delay xs.length (n-i) (profile s n xs i)≤area (idle (profile s n xs)) 0 n := by
  have hh := toll (up hd hb hi (Nat.le_refl _))
  simp only [low,high,ite_true,peak hd hb] at hh
  exact Nat.le_trans hh
    (Tubes.subwindow _ (Nat.zero_le i) hi (Nat.le_refl _))

theorem later_toll (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (hj : n≤j) :
    delay xs.length (j-n) (profile s n xs j)≤area (idle (profile s n xs)) n (2*n+3) := by
  by_cases he : j≤2*n+3
  · have hh := toll (down hd hb (Nat.le_refl _) hj)
    simp only [low,high,Bool.false_eq_true,ite_false,peak hd hb] at hh
    exact Nat.le_trans hh (Tubes.subwindow _ (Nat.le_refl _) hj he)
  simp [end_zero hd hb (by omega : 2*n+3≤j),delay]

theorem surcharge (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (hi : i≤n) (hj : n≤j) :
    xs.length*xs.length+delay xs.length (n-i) (profile s n xs i)+
      delay xs.length (j-n) (profile s n xs j)≤4*cost s n xs := by
  rw [identity hd hb,Tubes.append _ (Nat.zero_le n) (by omega)]
  have := prior_toll hd hb hi
  have := later_toll hd hb hj
  omega

theorem cut_prior (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) (hi : i≤n) :
    xs.length*xs.length+2*delay xs.length (n-i) (profile s n xs i)≤
      profile s n xs i*profile s n xs i+clipped s n xs i n+clipped s n xs (i+1) (n+1) := by
  have hh := trapezoid (up hd hb hi (Nat.le_refl _))
  simp only [low,high,ite_true,peak hd hb,RankClip.sum] at hh
  exact hh

theorem cut_later (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) (hj : n≤j) :
    xs.length*xs.length+2*delay xs.length (j-n) (profile s n xs j)≤
      profile s n xs j*profile s n xs j+clipped s n xs n j+clipped s n xs (n+1) (j+1) := by
  have hh := trapezoid (down hd hb (Nat.le_refl _) hj)
  simp only [low,high,Bool.false_eq_true,ite_false,peak hd hb,RankClip.sum] at hh
  exact hh

end LangtonsAnt.BlackCountBound.Sluice.RankEdge
