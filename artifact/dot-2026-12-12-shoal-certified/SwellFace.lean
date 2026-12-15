import SunsetBalance

/-!
# Equality conditions at the two wall faces

A period on the lower parallel 6W+40 leaves no slack after charging
the two ends and telescoping the intervening seams. The upper
eleven-cut price below is one unit sharper before rounding.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Swell
open OddTransit Wall TwoCellDiagonal Sunset
variable (w : Word)

theorem tagged_ticket (t : Int) (s : Bool) (h : Lagoon.tag w t s=1) :
    2 ≤ Lagoon.ticket w t s := by
  by_cases hv : Ray.Low w.P w.read t
  · let q := Classical.choice hv.2
    rw [Lagoon.low_ticket w hv]
    apply (Lagoon.bounds q s).2.2.1
    rw [← Lagoon.low_tag w q]
    exact h
  · rw [Lagoon.high_ticket w hv]
    unfold Lagoon.heavy Lagoon.rate
    simp [h]

theorem crest_gap (hw : 20≤w.span) :
    w.mass true 9 + Lagoon.ticket w (topLayer w.P w.read-10) false +
        (1+(w.mass true 9+1)%2) ≤ w.mass true 11 := by
  let t := topLayer w.P w.read-10
  have hs := w.span_cast
  have hv := w.charge_pair true (by decide : 0<10) (by omega)
  change w.mass true 11 = w.mass true 9 + visits w.P w.read t at hv
  have ho : t%2=1 := by have := TwoCellDiagonal.topLayer_odd w.ok w.drift;unfold t;omega
  have hf := Lagoon.conserved w
    (show botLayer w.P w.read<t by unfold t;omega)
    (show t<topLayer w.P w.read by unfold t;omega) ho
  have hc := w.tag_charge true (d:=8) (by omega) (by decide)
  change Lagoon.tag w (topLayer w.P w.read-8) false = (w.mass true 9+1)%2 at hc
  rw [← show t+2=topLayer w.P w.read-8 by unfold t;omega,← Lagoon.equal w] at hc
  have hm := (Lagoon.range w t true).1
  have hg := tagged_ticket w t true
  change w.mass true 9 + Lagoon.ticket w t false + _ ≤ _
  omega

theorem narrow_ticket (hw : 20≤w.span)
    (hn : w.mass true 9=35) (he : w.mass true 10=40) (hu : w.mass true 11=41) :
    Lagoon.ticket w (topLayer w.P w.read-10) false ≤ 3 := by
  let t := topLayer w.P w.read-10
  have hs := w.span_cast
  have hv := w.charge_pair true (by decide : 0<10) (by omega)
  change w.mass true 11 = w.mass true 9 + visits w.P w.read t at hv
  have ho : t%2=1 := by have := TwoCellDiagonal.topLayer_odd w.ok w.drift;unfold t;omega
  have hlo : Ray.Low w.P w.read t :=
    ⟨by omega,Ray.roster w.ok (by rw [w.drift];rfl)
      (by unfold t;omega) (by unfold t;omega) ho (by omega)⟩
  let q := Classical.choice hlo.2
  have hq := q.total_eq
  have hm := q.count
  have hh := q.limit true
  have hj := w.front_pressure true (d:=10) (by decide) (by omega)
  change w.cross true 9 = Pressure.count w.P w.read t true at hj
  rw [q.charge] at hj
  have hg := w.mass_step true 9
  rw [show 9+1=10 by decide] at hg
  have hf : (q.extra false).length=0 := by omega
  have hb : q.matched false=0 := by omega
  change Lagoon.ticket w t false ≤ 3
  rw [Lagoon.low_ticket w hlo]
  change Lagoon.cost q false ≤ 3
  rw [Lagoon.cost,hf,hb]
  cases q.align <;> decide

theorem upper (hv : upperSweep.work.good) (hw : 20≤w.span) :
    Lagoon.ticket w (topLayer w.P w.read-10) false + 38 ≤ w.mass true 11 := by
  have ht := w.tag_charge true (d:=10) (by omega) (by decide)
  change Lagoon.tag w (topLayer w.P w.read-10) false=(w.mass true 11+1)%2 at ht
  have hb := ticket_bound w (topLayer w.P w.read-10) false
  by_cases ha : 42≤w.mass true 11
  · omega
  have hc := crest_gap w hw
  by_cases hn : 36≤w.mass true 9
  · omega
  have hs := w.span_cast
  have hu : 40≤w.mass true 10 := by
    rw [w.mass_charge]
    rw [w.mass_charge] at hn
    exact upper_of_check hv w.ok w.drift (by unfold layerWidth;omega) (by omega)
  have h₁ := w.mass_step true 9
  have h₂ := w.mass_step true 10
  have hj := w.cross_pos true (by omega : 10<w.span)
  have hr := w.cross_ratio true (by decide : 0<10) (by omega)
  rw [show 9+1=10 by decide] at h₁
  rw [show 10+1=11 by decide] at h₂
  rw [show 10-1=9 by decide] at hr
  have := narrow_ticket w hw (by omega) (by omega) (by omega)
  omega

end LangtonsAnt.RankPorts.TwinWall.Swell
