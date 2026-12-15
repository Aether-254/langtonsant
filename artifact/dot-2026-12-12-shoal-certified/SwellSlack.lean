import SwellPath

/-! # How period excess controls the whole pair of charge profiles -/
namespace LangtonsAnt.RankPorts.TwinWall.Swell
open OddTransit Wall TwoCellDiagonal Sunset
variable (w : Word)

def slack (W P : Nat) := P/2-(3*W+20)

theorem lower_budget (hv : deeper.work.good)
    {d : Nat} (hd : 9≤d) (hn : d≤w.span) (ho : d%2=1) :
    3*d+9+inward w false d ≤ w.mass false d := by
  have hs := w.span_cast
  have ha := forty_of_check hv w.ok w.drift (by unfold layerWidth;omega)
  rw [← w.mass_charge] at ha
  have hb := lower_face w ha (by omega)
  change inward w false 9+36≤w.mass false 9 at hb
  have := propagate w false (by decide) hd hn (by decide) ho
  omega

theorem upper_budget (hv : upperSweep.work.good) (hw : 20≤w.span)
    {n : Nat} (hn : 11≤n) (hu : n≤w.span) (ho : n%2=1) :
    3*n+5+inward w true n ≤ w.mass true n := by
  have hh := upper w hv hw
  change inward w true 11+38≤w.mass true 11 at hh
  have := propagate w true (by decide) hn hu (by decide) ho
  omega

theorem split_slack (tab : Sunset.Checked)
    {d n : Nat} (hd : 9≤d) (hn : 11≤n) (he : d+n=w.span) (ho : d%2=1) :
    (w.mass false d-(3*d+9+inward w false d)) +
    (w.mass true n-(3*n+5+inward w true n)) +
    (inward w false d+inward w true n-6) = slack w.span w.P := by
  have := w.span_even
  have := lower_budget w tab.dusk hd (by omega) ho
  have := upper_budget w tab.upper (by omega) hn (by omega) (by omega)
  have := meet w (by omega) (by omega) he
  have hc := w.split_mass false he
  rw [Bool.not_false] at hc
  unfold slack
  omega

theorem corridor (tab : Sunset.Checked)
    {d n : Nat} (hd : 9≤d) (hn : 11≤n) (he : d+n=w.span) (ho : d%2=1) :
    3*d+10≤w.mass false d ∧ w.mass false d≤3*d+14+slack w.span w.P ∧
    3*n+6≤w.mass true n ∧ w.mass true n≤3*n+10+slack w.span w.P := by
  have := w.span_even
  have := lower_budget w tab.dusk hd (by omega) ho
  have := upper_budget w tab.upper (by omega) hn (by omega) (by omega)
  have := range w false d
  have := range w true n
  have hc := w.split_mass false he
  rw [Bool.not_false] at hc
  unfold slack
  omega

/-- One step pays both the local over-ten excess and the next ticket. -/
theorem over_step {d : Nat} (hd : 1≤d) (hn : d+2≤w.span) (ho : d%2=1) :
    w.mass false d+6+inward w false (d+2) +
      (visits w.P w.read (w.layerAt false (d+1))-10) ≤
      w.mass false (d+2)+inward w false d := by
  have := step w false hd hn ho
  have := range w false d
  have := range w false (d+2)
  have hh := w.charge_pair false (k:=d+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel,show d+1+1=d+2 by omega] at hh
  omega

end LangtonsAnt.RankPorts.TwinWall.Swell
