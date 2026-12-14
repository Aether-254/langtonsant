import WideExact128
import WideDualSpanBridge
import Dawn128Verified

namespace LangtonsAnt.RankPorts

open Packed WideSight

theorem wide_top_only_dead (ha : Cover) {s : Bool}
    (ht : (Query.mk s false).verify 13 start=true)
    (w : WideWord) (hH : w.horizon=horizon) (hw : 14≤w.span)
    (f : Bool) (hk : w.CutAway s) (hord : Ordered w f s)
    (hm : w.mass s 7≤quota s) : False := by
  let q := Query.mk s false
  have hrun (d : Nat) (hd : d≤13) : ∃ c, Tracks w f s d c ∧ q.verify (13-d) c=true := by
    induction d with
    | zero => exact ⟨start,tracks_start w f s,ht⟩
    | succ d ih =>
      obtain ⟨c,hc,hv⟩ := ih (by omega)
      rw [show 13-d=(13-(d+1))+1 by omega] at hv
      have hb := Tracks.cap_long (q:=q) hc rfl hH hw (by omega) hm
      obtain ⟨c',hc',hv',_⟩ := Tracks.follow (q:=q) hc hv hH hw hk (by omega) hb
        (fun _ => ⟨ha,hord,hm⟩)
      exact ⟨c',hc',hv'⟩
  obtain ⟨_,_,hv⟩ := hrun 13 (by decide)
  have := Query.accept hv
  omega

theorem short_side128 (w : WideWord)
    (hP : w.P=128) (hw : 14≤w.span) :
    (w.mass true 7≤34) ∨ (w.mass false 7≤29) := by
  have h₁ := w.cost_split true (d:=7) (n:=w.span-7) (by omega) true
  have h₂ := w.cost_split true (d:=7) (n:=w.span-7) (by omega) false
  simp only [Bool.not_true, Bool.not_false] at h₁ h₂
  rw [hP] at h₁ h₂
  have hg := w.mass_gap false (d:=7) (n:=w.span-7) (by omega) (by omega)
  simp only [WideWord.mass] at *
  have h₃ : WideWord.money 128 true true=31 := rfl
  have h₄ : WideWord.money 128 true false=33 := rfl
  omega

theorem width128_of_checks {t : Atlas}
    (hcheap : ∀ s, (Query.mk s true).verify 7 start=true)
    (htop : (Query.mk true false).verify 13 start=true)
    (hchart : WideChart.TopCover t)
    (hbot : WideExact128.verify t 13 start=true)
    {w : Nat→Bool} (hc : ConsistentWord 128 w) (hd : wordDrift 128 w=(2,-2)) :
    layerWidth 128 w≤13 := by
  let u : WideWord := ⟨128,w,hc,hd,horizon,by decide,0,hc.period_pos⟩
  have hs : u.span≤13 := by
    by_cases hw : 14≤u.span
    · have ha : Cover := by
        apply verified_cover _ hcheap
        intro s; cases s <;> decide +kernel
      rcases short_side128 u rfl hw with ht|hb
      · obtain ⟨j,hj,hcut⟩ := WideBand.seam u true
        obtain ⟨f,hor⟩ := (WideBand.recut u j hj).view_order true
        exact False.elim (wide_top_only_dead ha htop (WideBand.recut u j hj) rfl hw f hcut hor ht)
      · obtain ⟨j,hj,hcut⟩ := WideBand.seam u false
        obtain ⟨f,hor⟩ := (WideBand.recut u j hj).view_order false
        exact False.elim (WideExact128.dead ha hchart hbot
          (WideBand.recut u j hj) rfl rfl hw f hcut hor hb)
    · omega
  change (layerWidth 128 w).toNat≤13 at hs
  omega

#print axioms short_side128
#print axioms width128_of_checks

end LangtonsAnt.RankPorts

namespace LangtonsAnt.MidPeriod

theorem physical_period_below_132_of_exact128
    (span128 : DriftSpanBound 128 2) {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<132)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  rcases translation_roster_below_138_checked hf hp (by omega) h with h₀|⟨hd,hm⟩
  · exact h₀
  · have he : P=128 := by omega
    subst P
    obtain ⟨U,w,hw,hU⟩ := diagonal_captured span128 (by omega) (by omega) hd hf h
    have hdiv := hU.1.period_dvd_of_diagonal104 hw h
    exact ⟨by omega,⟨U,w,hw,hU⟩⟩

#print axioms physical_period_below_132_of_exact128
end LangtonsAnt.MidPeriod
