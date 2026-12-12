import AxialRailExtraction
import AxialRailTop
import AxialRailBottom
import TwoAxialFrame

/-!
# No short two-cell axial highways

The five bottom cuts and three top cuts are disjoint by axial spread.
For each end independently, the timed-row certificates require at least
thirteen northbound crossings. With P ≡ 4 mod 8, this forces P ≥ 108.
-/

namespace LangtonsAnt

namespace AxialRails

open TwoCellAxial Search

/-- A pair of independent end certificates bounds the total vertical
traffic. No upper bound on the period is assumed. -/
theorem east_cut_bound {P a b : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (hbot : Closed (.choose true root 4 a 1))
    (htop : Closed (.choose false root 2 b 1)) : a+b+2 ≤ P/4 := by
  have hp := pos_period_of_drift_two_zero hd
  have hmod := (drift_two_zero_mod_eight h hd).1
  have h32 := AxialWindow.Eight.horizontal_period_ge_32
      (wordRealization_finite P w) hp
      (show HighwayFrom (wordRealization P w) 0 P (2,0) by
        rw [← hd]; exact h.realization_highway hp)
  obtain ⟨l,u,hs,hl,hu,hpos,htotal⟩ := cut_frame h hd
  let m : Int := P / 8
  have hm : (P:Int) = 8*m+4 := by unfold m; omega
  have hm' : 4 ≤ m := by omega
  have hb := chain_from_bottom h hd hm (y:=l) (n:=5)
      (fun j hj hk => hpos j hj (by omega))
  have ht := chain_from_top h hd hm (y:=u) (n:=3)
      (fun j hj hk => hpos j (by omega) hk)
  rw [cut_zero h hd m _ hl] at hb
  rw [cut_zero h hd m _ hu] at ht
  have h₁ := traffic_bound hm' hbot hb
  have h₂ := traffic_bound hm' htop ht
  rw [show List.range 5 = [0,1,2,3,4] by decide,
      show List.range 3 = [0,1,2] by decide] at htotal
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.natCast_zero,
    Int.natCast_one,Int.add_zero,Int.sub_zero] at htotal
  norm_cast at htotal
  simp only [traffic,↓reduceIte,Bool.false_eq_true] at h₁ h₂
  rw [show l+1+1+1+1=l+4 by omega,show l+1+1+1=l+3 by omega,
      show l+1+1=l+2 by omega] at h₁
  rw [show u-1-1-1=u-1-2 by omega] at h₂
  omega

theorem east_period_ge_108 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2,0)) : 108 ≤ P := by
  have := east_cut_bound h hd Search.bottom Search.top
  have := (drift_two_zero_mod_eight h hd).1
  omega

end AxialRails

open AxialRails.Search

theorem ConsistentWord.twoCellAxial_cut_bound {P a b : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : TwoCellAxialDrift (wordDrift P w))
    (hbot : Closed (.choose true root 4 a 1))
    (htop : Closed (.choose false root 2 b 1)) : a+b+2 ≤ P/4 := by
  obtain ⟨r,hr⟩ := TwoCellAxial.exists_rotate_of_twoCellAxial hd
  obtain ⟨a,ha,hdir⟩ := UnitDiagonal.ConsistentWord.exists_phase_dir h h.pos_period r
  obtain ⟨hc,_,he⟩ := h.growth_shift a
  refine AxialRails.east_cut_bound hc ?_ hbot htop
  rw [he,repeatWord_trace w (Nat.le_of_lt ha),hdir,← hr,rotatePoint_inverse]

/-- Every consistent word with a two-cell axial translation has
period at least 108, independently of its growth. -/
theorem ConsistentWord.twoCellAxial_period_ge_108 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : TwoCellAxialDrift (wordDrift P w)) : 108 ≤ P := by
  have := h.twoCellAxial_cut_bound hd bottom top
  have := (h.twoCellAxial_period_and_growth_mod_eight hd).1
  omega

/-- No finite-support periodic tail up to period 104 has a two-cell
axial translation. This does not assume primitivity or a fixed growth. -/
theorem periodic_tail_twoCellAxial_period_ge_108 {s : State} {T P : Nat} {v : Point}
    (hs : FiniteSupport s.board) (hP : 0 < P) (hv : TwoCellAxialDrift v)
    (h : HighwayFrom s T P v) : 108 ≤ P := by
  apply (periodic_tail_consistent_at_start hs hP h).twoCellAxial_period_ge_108
  rw [UnitDiagonal.wordDrift_of_highway h]
  exact TwoCellAxial.twoCellAxial_rotatePoint _ hv

end LangtonsAnt
