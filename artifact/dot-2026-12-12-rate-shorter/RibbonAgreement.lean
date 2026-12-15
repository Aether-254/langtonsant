import RibbonCoincide

/-!
# A 464-bit sample forces the whole continuation, given Routes

The record at offset 416 and the one at 463 contact opposite
coordinate axes. Their copies at any sufficiently late translating
epoch recover the exact record train from offset 464, without
assuming any coverage of the remainder of a full period.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
variable {s : State} {a b c d : Int} {v : Point} {t T u j k P : Nat}

theorem aligned_records (h : HighwayFrom s T P v) (hp : 0<P) (he : P*k%2=0)
    (ht : T≤t+1) (hx : (P+3)/4≤width s a b t+1)
    (hy : (P+3)/4≤width (rotateState .east s) c d t+1) (hu : u%2=1)
    (hm : record s a b c d t=true ∧ record s a b c d (t+P*k)=true)
    (hn : record s a b c d (t+u)=true ∧ record s a b c d (t+u+P*k)=true)
    (hj : t+u<j) : record s a b c d j=record s a b c d (j+P*k) := by
  have hw := width_mono s a b (Nat.le_add_right t u)
  have hw' := width_mono (rotateState .east s) c d (Nat.le_add_right t u)
  have hb : arrivalX s (t+P*k)=arrivalX s t := by rw [arrival_shift,ite_eq_left he]
  have hc : arrivalX s (t+u)= !arrivalX s t := by rw [arrival_shift,ite_eq_right (by omega)]
  have hd : arrivalX s (t+u+P*k)= !arrivalX s t := by rw [arrival_shift,ite_eq_left he,hc]
  apply record_matches h hp
  · cases e : arrivalX s t
    · refine ⟨t+u,hj,by omega,by omega,?_⟩
      rw [(record_axes s a b c d (t+u)).1,(record_axes s a b c d (t+u+P*k)).1,
        hn.1,hn.2,hc,hd,e]
      decide
    refine ⟨t,by omega,ht,hx,?_⟩
    rw [(record_axes s a b c d t).1,(record_axes s a b c d (t+P*k)).1,hm.1,hm.2,hb,e]
    decide
  cases e : arrivalX s t
  · refine ⟨t,by omega,ht,hy,?_⟩
    rw [(record_axes s a b c d t).2,(record_axes s a b c d (t+P*k)).2,hm.1,hm.2,hb,e]
    decide
  refine ⟨t+u,hj,by omega,by omega,?_⟩
  rw [(record_axes s a b c d (t+u)).2,(record_axes s a b c d (t+u+P*k)).2,
    hn.1,hn.2,hc,hd,e]
  decide

theorem Shorter.forever (h : Shorter s a b c d t) (proof : Routes)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    ∀ i, record s a b c d (t+i)=true ↔ beat i := by
  obtain ⟨ha,hb⟩ := h.physical proof hs hw
  obtain ⟨N,_,hn⟩ := standard_phase hb a b c d
  have hx := Nat.le_trans hw.2.1 (width_mono s a b (Nat.le_add_right t 416))
  have hy := Nat.le_trans hw.2.2 (width_mono (rotateState .east s) c d (Nat.le_add_right t 416))
  intro i
  by_cases hi : i<464
  · exact h i hi
  have he : record s a b c d (t+i)=record s a b c d (t+i+104*N) := by
    apply aligned_records (t:=t+416) (u:=47) ha (by decide) (by omega)
      (by omega) (by omega) (by omega) (by decide) _ _ (by omega)
    · rw [h _ (by decide),hn _ (by omega)]
      unfold standardPulse beat
      omega
    rw [show t+416+47=t+463 by omega,h _ (by decide),hn _ (by omega)]
    unfold standardPulse beat
    omega
  rw [he,hn _ (by omega),standardPulse,beat]
  omega

theorem shorter_forever_iff (proof : Routes) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) :
    Shorter s a b c d t ↔ ∀ i, record s a b c d (t+i)=true ↔ beat i :=
  ⟨fun h => h.forever proof hs hw,fun h i _ => h i⟩

theorem Shorter.phase (h : Shorter s a b c d t) (proof : Routes)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    PulseFrom s a b c d (t+10) := by
  intro i
  rw [Nat.add_assoc,h.forever proof hs hw,standardPulse,beat]
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.aligned_records
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Shorter.forever
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.shorter_forever_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Shorter.phase
