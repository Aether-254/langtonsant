import ChartWork

namespace LangtonsAnt.RankPorts
open Packed WideSight

private theorem one_side_dead (ha : Cover) {s : Bool}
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

theorem checked_dual_span {t : Atlas}
    (hcheap : ∀ s, (Query.mk s true).verify 7 start=true)
    (htop : (Query.mk true false).verify 13 start=true)
    (hroot : marked t true 0 0 0 (shape empty)=true)
    (hchart : WideChart.verify t 9 start=true)
    (hbot : WideFastBottom.verify t 13 start=true)
    (w : WideWord) (hH : w.horizon=horizon) : w.span≤13 := by
  by_cases hw : 14≤w.span
  · have ha : Cover := by
      apply verified_cover _ hcheap
      intro s
      cases s <;> decide +kernel
    obtain ⟨s,hm⟩ := short_side w hH hw
    obtain ⟨k,hk,hs⟩ := WideBand.seam w s
    obtain ⟨f,hord⟩ := (WideBand.recut w k hk).view_order s
    cases s
    · exact False.elim (WideFastBottom.dead ha (WideChart.verified_top hroot hchart) hbot
        (WideBand.recut w k hk) hH hw f hs hord hm)
    · exact False.elim (one_side_dead ha htop (WideBand.recut w k hk) hH hw f hs hord hm)
  · omega

theorem wide_span_of_asym_checks {t : Atlas}
    (hcheap : ∀ s, (Query.mk s true).verify 7 start=true)
    (htop : (Query.mk true false).verify 13 start=true)
    (hroot : marked t true 0 0 0 (shape empty)=true)
    (hchart : WideChart.verify t 9 start=true)
    (hbot : WideFastBottom.verify t 13 start=true)
    {P : Nat} (hP : P≤132) {w : Nat→Bool}
    (hc : ConsistentWord P w) (hd : wordDrift P w=(2,-2)) :
    layerWidth P w≤13 := by
  let u : WideWord := ⟨P,w,hc,hd,horizon,hP,0,hc.period_pos⟩
  have hs := checked_dual_span hcheap htop hroot hchart hbot u rfl
  change (layerWidth P w).toNat≤13 at hs
  omega

#print axioms wide_span_of_asym_checks
end LangtonsAnt.RankPorts
