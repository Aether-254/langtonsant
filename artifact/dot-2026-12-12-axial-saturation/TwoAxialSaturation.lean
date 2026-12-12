import AxialRailWidth
import AxialRailBottomThirteen
import TwoAxialFrameNine

/-!
# Excluding the saturated height-nine two-cell axial case

At period 140, a width-nine frame could afford exactly 13 crossings
at the lower end, 21 at the upper end and one between them. The extra
lower certificate excludes precisely this remaining budget. The parity
of total north traffic then forces at least 37 crossings.
-/

namespace LangtonsAnt

namespace AxialRails
open TwoCellAxial Search

theorem frame_width_cost_tight {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    {l u : Int} (hlen : u-l ≥ 8) (hl : nCnt P w (l-1) = 0) (hu : nCnt P w u = 0)
    (hp : ∀ y, l ≤ y → y < u → 0 < nCnt P w y) :
    8*(u-l)+76 ≤ (P:Int) := by
  have hmod := (drift_two_zero_mod_eight h hd).1
  have h108 := east_period_ge_108 h hd
  let m : Int := P/8
  have hm : (P:Int) = 8*m+4 := by unfold m; omega
  have hm' : 4 ≤ m := by omega
  have hb := chain_from_bottom h hd hm (y:=l) (n:=5)
      (fun j hj hk => hp j hj (by omega))
  have ht := chain_from_top h hd hm (y:=u) (n:=3)
      (fun j hj hk => hp j (by omega) hk)
  rw [cut_zero h hd m _ hl] at hb
  rw [cut_zero h hd m _ hu] at ht
  have h₁ := traffic_bound hm' (Stream.close_start Stream.bottomThirteen) hb
  have h₂ := traffic_bound hm' (Stream.close_start Stream.topTwenty) ht
  let k := (u-l-8).toNat
  have hh : u-l=8+(k:Int) := by unfold k; omega
  have h₃ := traffic_density h hd (l+5) k (fun j hj hk => hp j (by omega) (by omega))
  have hall := traffic_le_total h hd l (5+k+3)
    (fun j hj hk => hp j hj (by omega))
  rw [traffic_append,traffic_append P w l 5 k,
      ← traffic_reverse P w (l+↑(5+k : Nat)) 3,
      show l+↑(5+k : Nat)+↑(3:Nat)=u by omega,
      show l+↑(5:Nat)=l+5 by omega] at hall
  omega

theorem east_period_ge_148 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2,0)) : 148 ≤ P := by
  obtain ⟨l,u,hs,hl,hu,hp,_⟩ := cut_frame_nine h hd
  have := frame_width_cost_tight h hd (l:=l) (u:=u) (by omega) hl hu hp
  omega

end AxialRails

theorem ConsistentWord.twoCellAxial_period_ge_148 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : TwoCellAxialDrift (wordDrift P w)) : 148 ≤ P := by
  obtain ⟨r,hr⟩ := TwoCellAxial.exists_rotate_of_twoCellAxial hd
  obtain ⟨a,ha,hdir⟩ := UnitDiagonal.ConsistentWord.exists_phase_dir h h.pos_period r
  obtain ⟨hc,_,he⟩ := h.growth_shift a
  apply AxialRails.east_period_ge_148 hc
  rw [he,repeatWord_trace w (Nat.le_of_lt ha),hdir,← hr,rotatePoint_inverse]

theorem periodic_tail_twoCellAxial_period_ge_148 {s : State} {T P : Nat} {v : Point}
    (hs : FiniteSupport s.board) (hP : 0 < P) (hv : TwoCellAxialDrift v)
    (h : HighwayFrom s T P v) : 148 ≤ P := by
  apply (periodic_tail_consistent_at_start hs hP h).twoCellAxial_period_ge_148
  rw [UnitDiagonal.wordDrift_of_highway h]
  exact TwoCellAxial.twoCellAxial_rotatePoint _ hv

end LangtonsAnt
