import ClipClock

/-!
# Removing observer enlargement after one physical period
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

open Cost

variable {s : State} {v : Point} {z p : Box} {T P t : Nat}

theorem saturated_window (hh : HighwayFrom s T P v) (ht : T+P≤t+1)
    (hc : Covers z p) (hz : tally s z t P=mass v) :
    ∀ i<P, bit s p (t+i)=bit s z (t+i) := by
  have he := tally_cap hh ht p
  rw [lose_exact s hc,hz] at he
  have hn : (defects s z p t P).length=0 := by omega
  unfold defects at hn
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff] at hn
  intro i hi
  exact Eq.symm (Classical.byContradiction (fun e =>
    hn i (List.mem_range.mpr hi) (bne_iff_ne.mpr e)))

/-- Applies to arbitrary raw initial thresholds p, including those
outside the initial ink. No new mark of p can be hidden by z once
one full physical period of translated arrivals is available. -/
theorem Clock.includes (h : Clock s z T P) (hh : HighwayFrom s T P v)
    (hp : 0<P) (hc : Covers z p) (ht : T+P≤t+1) :
    bit s p t=bit s z t := by
  have hm := h.saturates hh hp (show T≤t by omega)
  exact saturated_window hh ht hc hm 0 hp

theorem Clock.smaller (h : Clock s z T P) (hh : HighwayFrom s T P v)
    (hp : 0<P) (hc : Covers z p) : Clock s p (T+P-1) P := by
  intro t ht
  rw [h.includes hh hp hc (by omega : T+P≤t+P+1),
    h.includes hh hp hc (by omega : T+P≤t+1),h _ (by omega)]

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.saturated_window
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Clock.includes
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Clock.smaller
