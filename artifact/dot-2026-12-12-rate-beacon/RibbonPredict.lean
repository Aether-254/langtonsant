import RibbonForecastInk

/-!
# Forecast specification for both record panels
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

/-- A specification on the future trajectory, reads, individual visit times and
board changes. Absolute colors are returned only for sites on the future path. -/
structure Forecasts (s : State) (T : Nat) (beacon : Beacon) : Prop where
  diagonal : DiagonalDrift beacon.velocity
  highway : HighwayFrom s T 104 beacon.velocity
  standard : StandardHighwayFrom s (T+9) beacon.velocity
  trajectory : ∀ n, beacon.forecast n=((run s (T+n)).pos,(run s (T+n)).dir)
  colors : ∀ n, readColor s (T+n)=certifiedColor (95+n)
  updates : ∀ n, (run s (T+n+1)).board (beacon.forecast n).1= !(certifiedColor (95+n))
  visits : ∀ p n, n∈beacon.times p ↔ (run s (T+n)).pos=p
  changes : ∀ p n, (run s (T+n)).board p=((run s T).board p ^^ beacon.oddVisits p n)
  ink : ∀ p n, beacon.ink p n=
    if (beacon.times p).isEmpty then none else some ((run s (T+n)).board p)

variable {s : State} {a b c d : Int} {t : Nat}

theorem EndPanel.predict (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    Forecasts s (t+417) (observe s t) := by
  obtain ⟨hd,hh,ht⟩ := h.velocity proof hs hw
  refine ⟨hd,hh,ht,h.forecast proof hs hw,h.color proof hs hw,?_,
    h.times proof hs hw,h.delta proof hs hw,h.ink proof hs hw⟩
  intro n
  rw [h.forecast proof hs hw,run_succ,←h.color proof hs hw n]
  change flip _ _ (run s (t+417+n)).pos=_
  rw [flip,ite_eq_left rfl]
  rfl

/-- The 96 probes require a broad historical rectangle at the test origin. -/
theorem Probe.compact_predict (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t)
    (h : checkEnd (bits s a b c d t)=true) :
    Forecasts s (t+417) (observe s t) :=
  ((recover_broad hs hw).mp h).predict proof hs hw

/-- The prelude of the 168-probe panel supplies breadth without a start guard. -/
theorem Probe.bare_predict (proof : Plans)
    (hs : InkRectangle s a b c d) (h : bare (bits s a b c d t)=true) :
    Forecasts s (t+2291) (observe s (t+1874)) :=
  compact_predict proof hs (bare_iff.mp h).1.broad (bare_iff.mp h).2

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.predict
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.compact_predict
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.bare_predict
