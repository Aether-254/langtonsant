import RibbonLock

/-!
# Removing the initial width test by a finite warm-up

Start at phase 37 of the standard record train, a departure time.
Before the short test at relative time 2345 we see 23 pairs on one
axis and 22 on the other. No initial width or time bound is required.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

def LongSample (s : State) (a b c d : Int) (t : Nat) : Prop :=
  ∀ i<2866, record s a b c d (t+i)=true ↔ standardPulse (37+i)

variable {s : State} {a b c d : Int} {t j n gap' : Nat}

theorem paired_growth (hg : 0<gap') (hh : gap'<104)
    (h : ∀ k<n, newColumn s a b (t+104*k)=true ∧
      newColumn s a b (t+104*k+gap')=true)
    (hj : t+104*(n-1)+gap'<j) : 2*n≤width s a b j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have ha : 2*n≤width s a b (t+104*n) := by
      by_cases hn : n=0
      · omega
      exact ih (fun k hk => h k (by omega)) (by omega)
    obtain ⟨h1,h2⟩ := h n (by omega)
    have hl := width_mono s a b (i:=t+104*n+1) (j:=t+104*n+gap') (by omega)
    have hr := width_mono s a b (i:=t+104*n+gap'+1) (j:=j) (by omega)
    rw [width_step,h1,ite_eq_left rfl] at hl
    rw [width_step,h2,ite_eq_left rfl] at hr
    omega

theorem LongSample.short (h : LongSample s a b c d t) :
    Sample s a b c d (t+2345) := by
  intro i hi
  rw [Nat.add_assoc,h _ (by omega),standardPulse,beat]
  omega

private theorem first (h : ∀ i<2866, newColumn s a b (t+i)=true ↔
    standardPulse (37+i) ∧ i%2=0) : 46≤width s a b (t+2345) := by
  apply paired_growth (t:=t) (n:=23) (gap':=10) (by decide) (by decide) _ (by omega)
  intro i hi
  rw [Nat.add_assoc,h _ (by omega),h _ (by omega),standardPulse,standardPulse]
  omega

private theorem second (h : ∀ i<2866, newColumn s a b (t+i)=true ↔
    standardPulse (37+i) ∧ i%2≠0) : 44≤width s a b (t+2345) := by
  apply paired_growth (t:=t+57) (n:=22) (gap':=14) (by decide) (by decide) _ (by omega)
  intro i hi
  rw [Nat.add_assoc t 57,Nat.add_assoc t _ 14,h _ (by omega),h _ (by omega),
    standardPulse,standardPulse]
  omega

theorem LongSample.ready (h : LongSample s a b c d t) :
    ReadyAt s a b c d (t+2345) := by
  have hx (i : Nat) (hi : i<2866) : newColumn s a b (t+i)=true ↔
      standardPulse (37+i) ∧ arrivalX s (t+i)=true := by
    rw [(record_axes s a b c d _).1,Bool.and_eq_true,h i hi]
  have hy (i : Nat) (hi : i<2866) :
      newColumn (rotateState .east s) c d (t+i)=true ↔
      standardPulse (37+i) ∧ (!arrivalX s (t+i))=true := by
    rw [(record_axes s a b c d _).2,Bool.and_eq_true,h i hi]
  rw [ReadyAt,arrival_shift s t 2345,ite_eq_right (show ¬2345%2=0 by decide)]
  refine ⟨by omega,?_⟩
  cases he : arrivalX s t
  · exact ⟨second (t:=t) (fun i hi => by rw [hx i hi,arrival_shift,he];simp),
      first (t:=t) (fun i hi => by rw [hy i hi,arrival_shift,he];simp)⟩
  exact ⟨first (t:=t) (fun i hi => by rw [hx i hi,arrival_shift,he];simp),
    second (t:=t) (fun i hi => by rw [hy i hi,arrival_shift,he];simp)⟩

theorem LongSample.standard (h : LongSample s a b c d t) (proof : Eight)
    (hs : InkRectangle s a b c d) :
    ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (t+2771) v :=
  h.short.standard proof hs h.ready

theorem long_of_pulse (h : PulseFrom s a b c d t) :
    LongSample s a b c d (t+37) := by
  intro i _
  rw [Nat.add_assoc,h]

theorem long_iff (proof : Eight) (hs : InkRectangle s a b c d) :
    (∃ t, LongSample s a b c d t) ↔
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,h.standard proof hs⟩
  rintro ⟨_,_,_,h⟩
  obtain ⟨t,hh⟩ := signal_of_standard h a b c d
  exact ⟨_,long_of_pulse hh⟩

theorem standard27 (proof : Eight) (h : PulseFrom s a b c d t)
    (hs : InkRectangle s a b c d) :
    ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (t+104*27) v :=
  (long_of_pulse h).standard proof hs

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.paired_growth
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.LongSample.short
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.LongSample.ready
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.LongSample.standard
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.long_of_pulse
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.long_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.standard27
