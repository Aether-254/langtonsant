import RibbonSliderPhysical

/-!
# No lag in the period test

A shift is an exact period from a specified time for the sliding
scores precisely when it is such a period for the record signal.
This does not identify all these periods as physical periods.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

open Signal Spectrum Lens

def Cycle (s : State) (a b c d : Int) (t q : Nat) :=
  ∀ u≥t, score s a b c d (u+q)=score s a b c d u

variable {s : State} {a b c d : Int} {m t q : Nat}

theorem window_period (hs : InkRectangle s a b c d) (hm : 209≤m) :
    (∀ j<m, score s a b c d (t+j+q)=score s a b c d (t+j)) ↔
    ∀ i<m+103, record s a b c d (t+i+q)=record s a b c d (t+i) := by
  simpa only [Nat.add_right_comm t q] using
    compare_two (t:=t+q) hs hm s a b c d t

theorem cycle_iff (hs : InkRectangle s a b c d) :
    Cycle s a b c d t q ↔ SignalCycle s a b c d t q := by
  constructor
  · intro hc u hu
    have hh := (window_period (q:=q) (t:=u) hs (Nat.le_refl 209)).mp
      (fun j _ => hc (u+j) (by omega))
    exact hh 0 (by decide)
  intro hc u hu
  have hh := (window_period (q:=q) (t:=u) hs (Nat.le_refl 209)).mpr
    (fun i _ => hc (u+i) (by omega))
  exact hh 0 (by decide)

theorem periodic_iff (hs : InkRectangle s a b c d) :
    (∃ u p, 0<p ∧ Cycle s a b c d u p) ↔ PeriodicTail s := by
  simp only [cycle_iff hs]
  exact repeats_iff hs

theorem standard_iff (hs : InkRectangle s a b c d) {T : Nat} {v : Point}
    (hh : StandardHighwayFrom s T v) (q : Nat) :
    (∃ u, Cycle s a b c d u q) ↔ 104∣q := by
  simp only [cycle_iff hs]
  exact standard_period_iff hh a b c d q

theorem perfect_iff (hs : InkRectangle s a b c d) (hm : 209≤m) (p : Nat) :
    (∀ j<m, score s a b c d (t+j)=loss (fun i => pulse (p+i)) j) ↔
    Perfect s a b c d t p (m+103) := by
  rw [compare hs hm]
  unfold Perfect
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [Bool.eq_iff_iff,pulse,decide_eq_true_eq,beat]

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.window_period
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.cycle_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.periodic_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.standard_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.perfect_iff
