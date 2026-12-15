import RibbonAgreement

/-!
# A 2338-bit historical sample with no initial size or time test

At any time t both coordinate spans are at least one by t+2,
since the two moves include exactly one on each axis. Starting
the sample two ticks before the A mark lets us count 18 old
doublets on each axis, reaching width 37 before the 464-bit test.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

def Warmed (s : State) (a b c d : Int) (t : Nat) : Prop :=
  ∀ i<2338, record s a b c d (t+i)=true ↔ standardPulse (92+i)

variable {s : State} {a b c d : Int} {t j n l m : Nat}

theorem one_column (s : State) (a b : Int) (t : Nat) : 1≤width s a b (t+2) := by
  have hm : (run s (t+2)).pos.1=(run s t).pos.1+1 ∨
      (run s (t+2)).pos.1=(run s t).pos.1-1 :=
    two_moves (run s t).pos .east (run s (t+1)).dir (readColor s (t+1))
  have hu := head s a b t
  have hd := head s a b (t+2)
  have hx := edges_mono s a b (Nat.le_add_right t 2)
  unfold width
  omega

theorem paired_gain (hg : 0<l) (hh : l<104) (hw : m≤width s a b t)
    (h : ∀ k<n, newColumn s a b (t+104*k)=true ∧
      newColumn s a b (t+104*k+l)=true)
    (hj : t+104*(n-1)+l<j) : m+2*n≤width s a b j := by
  induction n generalizing j with
  | zero =>
    have := width_mono s a b (show t≤j by omega)
    omega
  | succ n ih =>
    have ha : m+2*n≤width s a b (t+104*n) := by
      by_cases hn : n=0
      · simpa [hn] using hw
      exact ih (fun k hk => h k (by omega)) (by omega)
    obtain ⟨h1,h2⟩ := h n (by omega)
    have hl := width_mono s a b (i:=t+104*n+1) (j:=t+104*n+l) (by omega)
    have hr := width_mono s a b (i:=t+104*n+l+1) (j:=j) (by omega)
    rw [width_step,h1,ite_eq_left rfl] at hl
    rw [width_step,h2,ite_eq_left rfl] at hr
    omega

private theorem warm_left (h : ∀ i<2338, newColumn s a b (t+i)=true ↔
    standardPulse (92+i) ∧ i%2=0) : 37≤width s a b (t+1874) := by
  apply paired_gain (t:=t+2) (m:=1) (n:=18) (l:=14) (by decide) (by decide)
    (one_column s a b t) _ (by omega)
  intro i hi
  rw [Nat.add_assoc t 2,Nat.add_assoc t _ 14,h _ (by omega),h _ (by omega),
    standardPulse,standardPulse]
  omega

private theorem warm_right (h : ∀ i<2338, newColumn s a b (t+i)=true ↔
    standardPulse (92+i) ∧ i%2≠0) : 37≤width s a b (t+1874) := by
  have hw := Nat.le_trans (one_column s a b t) (width_mono s a b (show t+2≤t+49 by omega))
  apply paired_gain (t:=t+49) (m:=1) (n:=18) (l:=10) (by decide) (by decide) hw _ (by omega)
  intro i hi
  rw [Nat.add_assoc t 49,Nat.add_assoc t _ 10,h _ (by omega),h _ (by omega),
    standardPulse,standardPulse]
  omega

theorem Warmed.broad (h : Warmed s a b c d t) : Broad s a b c d (t+1874) := by
  have hx (i : Nat) (hi : i<2338) : newColumn s a b (t+i)=true ↔
      standardPulse (92+i) ∧ arrivalX s (t+i)=true := by
    rw [(record_axes s a b c d _).1,Bool.and_eq_true,h i hi]
  have hy (i : Nat) (hi : i<2338) : newColumn (rotateState .east s) c d (t+i)=true ↔
      standardPulse (92+i) ∧ (!arrivalX s (t+i))=true := by
    rw [(record_axes s a b c d _).2,Bool.and_eq_true,h i hi]
  refine ⟨by omega,?_⟩
  cases he : arrivalX s t
  · exact ⟨warm_right (t:=t) (fun i hi => by rw [hx i hi,arrival_shift,he];simp),
      warm_left (t:=t) (fun i hi => by rw [hy i hi,arrival_shift,he];simp)⟩
  exact ⟨warm_left (t:=t) (fun i hi => by rw [hx i hi,arrival_shift,he];simp),
    warm_right (t:=t) (fun i hi => by rw [hy i hi,arrival_shift,he];simp)⟩

theorem Warmed.short (h : Warmed s a b c d t) : Shorter s a b c d (t+1874) := by
  intro i hi
  rw [Nat.add_assoc,h _ (by omega),standardPulse,beat]
  omega

theorem Warmed.standard (h : Warmed s a b c d t) (proof : Routes)
    (hs : InkRectangle s a b c d) :
    ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (t+2300) v :=
  h.short.standard proof hs h.broad

theorem Warmed.forever (h : Warmed s a b c d t) (proof : Routes)
    (hs : InkRectangle s a b c d) :
    ∀ i, record s a b c d (t+i)=true ↔ standardPulse (92+i) := by
  intro i
  by_cases hi : i<2338
  · exact h i hi
  rw [show t+i=t+1874+(i-1874) by omega,h.short.forever proof hs h.broad,standardPulse,beat]
  omega

theorem warmed_of_pulse (h : PulseFrom s a b c d t) : Warmed s a b c d (t+92) := by
  intro i _
  rw [Nat.add_assoc,h]

theorem warmed_iff (proof : Routes) (hs : InkRectangle s a b c d) :
    (∃ t, Warmed s a b c d t) ↔
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,h.standard proof hs⟩
  rintro ⟨_,_,_,h⟩
  obtain ⟨t,hh⟩ := signal_of_standard h a b c d
  exact ⟨_,warmed_of_pulse hh⟩

theorem warmed_forever_iff (proof : Routes) (hs : InkRectangle s a b c d) :
    Warmed s a b c d t ↔ ∀ i, record s a b c d (t+i)=true ↔ standardPulse (92+i) :=
  ⟨fun h => h.forever proof hs,fun h i _ => h i⟩

theorem standard23 (proof : Routes) (h : PulseFrom s a b c d t)
    (hs : InkRectangle s a b c d) :
    ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (t+104*23) v :=
  (warmed_of_pulse h).standard proof hs

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.one_column
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.paired_gain
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Warmed.broad
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Warmed.short
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Warmed.standard
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Warmed.forever
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.warmed_of_pulse
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.warmed_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.warmed_forever_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.standard23
