import RibbonNoise

/-!
# A noisy one-period phase decoder with exact physical specification.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

variable {s : State} {a b c d : Int} {U P t p e : Nat} {w : Nat → Option Bool}
variable (proof : Plans) (hs : InkRectangle s a b c d)
    (hc : SignalCycle s a b c d U P) (hp : 0<P) (ht : U≤t)
    (hw : loss w (observed s a b c d t) P≤e)
    (hb : 520*(e+holes w P/2)<P)
include proof hs hc hp ht hw hb

theorem decode_iff :
    decode w P e=some p ↔ p<104 ∧ 104∣P ∧ errors s a b c d t p P=0 := by
  have hv := vote_iff (p:=p) proof hs hc hp ht hw hb
  constructor
  · intro h
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h),hv.mp (List.find?_some h)⟩
  rintro ⟨hl,hd,he⟩
  cases hh : decode w P e with
  | none =>
    exact ((List.find?_eq_none.mp hh) p (List.mem_range.mpr hl) (hv.mpr ⟨hd,he⟩)).elim
  | some q =>
    have hq := List.mem_range.mp (List.mem_of_find?_eq_some hh)
    have hf := ((vote_iff proof hs hc hp ht hw hb).mp (List.find?_some hh)).2
    have ha := alignment hc hp hd ht ht he hf
    rw [show q=p by omega]

theorem decode_none :
    decode w P e=none ↔ ¬∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro h ⟨_,_,_,hh⟩
    obtain ⟨_,hv⟩ := signal_of_standard hh a b c d
    obtain ⟨hd,p,hl,he⟩ := standard_phase_score hc hp ht hv
    have hx := (decode_iff proof hs hc hp ht hw hb).mpr ⟨hl,hd,he⟩
    rw [h] at hx;contradiction
  intro hn
  cases hh : decode w P e with
  | none => rfl
  | some p =>
    obtain ⟨_,hd,he⟩ := (decode_iff proof hs hc hp ht hw hb).mp hh
    obtain ⟨_,_,_,v,hv,_,hh'⟩ := physical (p:=p) proof hs hc hp hd ht (by omega)
    exact (hn ⟨_,v,hv,hh'⟩).elim

theorem decode_some (h : decode w P e=some p) :
    p<104 ∧ lead p<104 ∧ (p+lead p)%104=102 ∧
    (∀ i, record s a b c d (t+i)=true ↔ beat (p+i)) ∧
    ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+lead p+2291) 104 v ∧
      StandardHighwayFrom s (t+lead p+2300) v := by
  obtain ⟨hl,hd,he⟩ := (decode_iff proof hs hc hp ht hw hb).mp h
  exact ⟨hl,physical proof hs hc hp hd ht (by omega)⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.decode_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.decode_none
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.decode_some
