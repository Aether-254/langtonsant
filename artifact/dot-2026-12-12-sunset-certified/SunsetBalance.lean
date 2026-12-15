import SunsetParity
import SunsetPay

/-!
# End effects of the two-lane six-per-gap ledger

At the lower end an even nine-cut charge leaves an odd tag; its
outgoing ticket is then at most four. At the upper end a small
nine-cut charge forces enough additional traffic to absorb the
opposing ticket. Neither endpoint is assumed to be attained.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open OddTransit Wall TwoCellDiagonal
variable (w : Word)

theorem ticket_bound (t : Int) (s : Bool) :
    Lagoon.ticket w t s + Lagoon.tag w t s ≤ 5 := by
  have ht : Lagoon.tag w t s < 2 := Nat.mod_lt _ (by decide)
  by_cases h : Ray.Low w.P w.read t
  · rw [Lagoon.low_ticket w h]
    have := (Lagoon.bounds (Classical.choice h.2) s).2.1
    omega
  · rw [Lagoon.high_ticket w h]
    unfold Lagoon.heavy Lagoon.rate
    split <;> first | omega | split <;> omega

theorem lower_face (ha : 40 ≤ w.mass false 9) (hw : 8 ≤ w.span) :
    Lagoon.ticket w (botLayer w.P w.read+8) true + 36 ≤ w.mass false 9 := by
  have hl := w.tag_charge false hw (by decide)
  change Lagoon.tag w (botLayer w.P w.read+8) true = (w.mass false 9+1)%2 at hl
  have := ticket_bound w (botLayer w.P w.read+8) true
  omega

theorem upper_face (hv : upperSweep.work.good) (hw : 20 ≤ w.span) :
    Lagoon.ticket w (topLayer w.P w.read-10) false + 37 ≤ w.mass true 11 := by
  let t := topLayer w.P w.read-10
  have hs := w.span_cast
  have hv₀ := w.charge_pair true (by decide : 0<10) (by omega)
  change w.mass true 11 = w.mass true 9 + visits w.P w.read t at hv₀
  have ht := (Lagoon.range w t false).2
  change Lagoon.ticket w t false + 37 ≤ w.mass true 11
  have ho : t%2=1 := by have := TwoCellDiagonal.topLayer_odd w.ok w.drift;unfold t;omega
  have hl : botLayer w.P w.read < t := by unfold t;omega
  have hu : t < topLayer w.P w.read := by unfold t;omega
  by_cases ha : w.mass true 9 ≤ 35
  · have hx : 40 ≤ w.mass true 10 := by
      rw [w.mass_charge]
      rw [w.mass_charge] at ha
      exact upper_of_check hv w.ok w.drift (by unfold layerWidth;omega) ha
    have h₁ := w.mass_step true 9
    have h₂ := w.mass_step true 10
    rw [show 9+1=10 by decide] at h₁
    rw [show 10+1=11 by decide] at h₂
    have hj := w.cross_pos true (by omega : 10<w.span)
    have hr := w.cross_ratio true (by decide : 0<10) (by omega)
    rw [show 10-1=9 by decide] at hr
    by_cases hm : visits w.P w.read t ≤ 7
    · have low : Ray.Low w.P w.read t :=
        ⟨hm,Ray.roster w.ok (by rw [w.drift];rfl) hl hu ho hm⟩
      rw [Lagoon.low_ticket w low]
      have := (Lagoon.bounds (Classical.choice low.2) false).2.1
      omega
    · omega
  · have := Lagoon.conserved w hl hu ho
    have := (Lagoon.range w t true).1
    omega

theorem two_faces (hv : upperSweep.work.good) (ha : 40 ≤ w.mass false 9)
    (hw : 20 ≤ w.span) : 6*w.span+40 ≤ w.P := by
  have he := w.span_even
  have hp := w.period
  have hl := lower_face w ha (by omega)
  have hu := upper_face w hv hw
  have hc := w.split_mass true (d:=11) (n:=w.span-11) (by omega)
  simp only [Bool.not_true] at hc
  have hb := TwoCellDiagonal.botLayer_odd w.ok w.drift
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have ht := (Lagoon.ledger w).telescope hb (FaceLedger.of_incidence w.incidence)
    (d:=9) (n:=w.span-11) (by decide) (by omega) (by omega)
    (by decide) (by omega)
  have hm := Lagoon.seam w (topLayer w.P w.read-12)
  rw [show topLayer w.P w.read-12+2=topLayer w.P w.read-10 by omega] at hm
  unfold layerWidth at hs
  rw [show botLayer w.P w.read+((w.span-11:Nat):Int)-1=topLayer w.P w.read-12 by omega,
    show botLayer w.P w.read+((9:Nat):Int)-1=botLayer w.P w.read+8 by omega] at ht
  simp only [Lagoon.ledger,Nat.one_mul] at ht
  omega

end LangtonsAnt.RankPorts.TwinWall.Sunset
