import RibbonArrival

/-!
# One finite historical pulse sample as a sufficient condition

This module is conditional on Eight. It does not require infinitely
many samples, any eventual repeat hypothesis, or observations after
the 521st tick. The converse needs only one sufficiently late sample.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Paint

variable {s : State} {a b c d : Int} {t T : Nat}

theorem locked (proof : Eight) (h : ∀ k<8, Arc s (clock T k) (kind k)) :
    Portal (view (run s (T+416))) := by
  have hb := end_blank (h 7 (by decide))
  rw [show clock T 7+duration (kind 7)=T+416 by simp [clock,kind,duration],
    show (!kind 7)=true by decide] at hb
  exact last_portal hb (fun i hi => proof s T h i (by omega))

theorem Sample.portal (h : Sample s a b c d t) (proof : Eight)
    (hs : InkRectangle s a b c d) (hw : ReadyAt s a b c d t) :
    Portal (view (run s (t+417))) :=
  locked (T:=t+1) proof (h.arcs hs hw)

theorem Sample.physical (h : Sample s a b c d t) (proof : Eight)
    (hs : InkRectangle s a b c d) (hw : ReadyAt s a b c d t) :
    let v := drift (run s (t+417)).dir
    HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v := by
  obtain ⟨ha,hb⟩ := (h.portal proof hs hw).physical
  refine ⟨?_,hb.of_run⟩
  intro n hn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hh := ha r (Nat.zero_le _)
  rw [←run_add,←run_add,Nat.add_assoc (t+417) r 104 |>.symm] at hh
  exact hh

theorem Sample.standard (h : Sample s a b c d t) (proof : Eight)
    (hs : InkRectangle s a b c d) (hw : ReadyAt s a b c d t) :
    ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (t+426) v :=
  ⟨_,drift_ok _,(h.physical proof hs hw).2⟩

theorem sample_of_pulse (h : PulseFrom s a b c d T) :
    Sample s a b c d (T+94) := by
  intro i _
  rw [Nat.add_assoc,h,standardPulse,beat]
  omega

theorem late_samples (h : StandardSignal s a b c d) (N : Nat) :
    ∃ t≥N, ReadyAt s a b c d t ∧ Sample s a b c d t := by
  obtain ⟨U,h⟩ := h
  let k := N+23
  let u := U+104*k
  have he : N≤u+94 := by unfold u k;omega
  have hh : 4≤u+94 := by omega
  obtain ⟨hx,hy⟩ := h.span_after k
  have hu : U+104*k≤u+94 := by unfold u;omega
  have hw : 46≤2*k := by unfold k;omega
  have hf (z : Bool) : floorSize z≤2*k := by unfold floorSize;split <;> omega
  exact ⟨u+94,he,⟨hh,Nat.le_trans (hf _) (Nat.le_trans hx (width_mono _ _ _ hu)),
    Nat.le_trans (hf _) (Nat.le_trans hy (width_mono _ _ _ hu))⟩,
    sample_of_pulse (h.later k)⟩

theorem sample_iff (proof : Eight) (hs : InkRectangle s a b c d) :
    (∃ t, ReadyAt s a b c d t ∧ Sample s a b c d t) ↔
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨t,hw,h⟩
    exact ⟨_,h.standard proof hs hw⟩
  rintro ⟨_,_,_,h⟩
  obtain ⟨t,_,ht⟩ := late_samples (signal_of_standard h a b c d) 0
  exact ⟨t,ht⟩

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.locked
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.portal
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.physical
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.standard
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.sample_of_pulse
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.late_samples
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.sample_iff
