import RibbonJoint

/-!
# Recovering future records without querying the last even sliver

At offset 416 the even axis is already anchored. The first 47 ticks
of the panel were not probed on the odd axis and are not included
in the conclusion.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

variable {s : State} {a b c d : Int} {v : Point} {t j k P T : Nat}

theorem aligned_one (h : HighwayFrom s T P v) (hp : 0<P) (he : P*k%2=0)
    (ht : T≤t+1) (hx : (P+3)/4≤width s a b t+1)
    (hy : (P+3)/4≤width (rotateState .east s) c d t+1)
    (hm : record s a b c d t=true ∧ record s a b c d (t+P*k)=true)
    (hj : t<j) (hu : j%2=t%2) :
    record s a b c d j=record s a b c d (j+P*k) := by
  have hb : arrivalX s (t+P*k)=arrivalX s t := by rw [arrival_shift,ite_eq_left he]
  have hc : arrivalX s j=arrivalX s t := by
    rw [show j=t+(j-t) by omega,arrival_shift,ite_eq_left (by omega)]
  have hd : arrivalX s (j+P*k)=arrivalX s t := by rw [arrival_shift,ite_eq_left he,hc]
  cases h₀ : arrivalX s t
  · have hv := column_matches (a:=c) (b:=d) (h.rotate .east) hp ht hy (k:=k)
      (by rw [(record_axes s a b c d _).2,hm.1,h₀];decide)
      (by rw [(record_axes s a b c d _).2,hm.2,hb,h₀];decide) hj
    rwa [(record_axes s a b c d _).2,(record_axes s a b c d _).2,hc,hd,h₀,
      Bool.not_false,Bool.and_true,Bool.and_true] at hv
  have hv := column_matches h hp ht hx (k:=k)
    (by rw [(record_axes s a b c d _).1,hm.1,h₀];decide)
    (by rw [(record_axes s a b c d _).1,hm.2,hb,h₀];decide) hj
  rwa [(record_axes s a b c d _).1,(record_axes s a b c d _).1,hc,hd,h₀,
    Bool.and_true,Bool.and_true] at hv

theorem Stagger.future (h : Stagger s a b c d t) (proof : Routes)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    ∀ i≥47, record s a b c d (t+i)=true ↔ beat i := by
  obtain ⟨ha,hb⟩ := h.physical proof hs hw
  obtain ⟨N,_,hn⟩ := standard_phase hb a b c d
  have hx := Nat.le_trans hw.2.1 (width_mono s a b (Nat.le_add_right t 416))
  have hy := Nat.le_trans hw.2.2 (width_mono (rotateState .east s) c d (Nat.le_add_right t 416))
  have hm : record s a b c d (t+416)=true ∧ record s a b c d (t+416+104*N)=true := by
    exact ⟨(h 416 (by decide)).mpr (by unfold beat;omega),
      (hn _ (by omega)).mpr (by unfold standardPulse;omega)⟩
  intro i hi
  by_cases hh : Probe.keep i=true
  · exact h i hh
  rw [Probe.keep,decide_eq_true_eq] at hh
  have he : record s a b c d (t+i)=record s a b c d (t+i+104*N) := by
    by_cases hu : i%2=0
    · exact aligned_one ha (by decide) (by omega) (by omega) (by omega) (by omega)
        hm (by omega) (by omega)
    apply aligned_records (t:=t+416) (u:=47) ha (by decide) (by omega)
      (by omega) (by omega) (by omega) (by decide) hm _ (by omega)
    rw [show t+416+47=t+463 by omega]
    exact ⟨(h 463 (by decide)).mpr (by unfold beat;omega),
      (hn _ (by omega)).mpr (by unfold standardPulse;omega)⟩
  rw [he,hn _ (by omega),standardPulse,beat]
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.aligned_one
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Stagger.future
