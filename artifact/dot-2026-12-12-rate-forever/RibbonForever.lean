import RibbonOutward

/-!
# No late failure after a complete finite signal match

Still conditional on Eight. A successful sample forces not merely
a standard physical tail, but exact continuation of the observed
record signal, with no further settling interval.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

variable {s : State} {a b c d : Int} {t U : Nat}

theorem Sample.propagate (h : Sample s a b c d t) (proof : Eight)
    (hs : InkRectangle s a b c d) (hw : ReadyAt s a b c d t)
    {j : Nat} (hj : t+417≤j) (hr : record s a b c d j=true) (k : Nat) :
    record s a b c d (j+104*k)=true := by
  induction k with
  | zero => exact hr
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact h.persists proof hs hw (by omega) ih

theorem Sample.forever (h : Sample s a b c d t) (proof : Eight)
    (hs : InkRectangle s a b c d) (hw : ReadyAt s a b c d t) :
    ∀ i, record s a b c d (t+i)=true ↔ beat i := by
  intro i
  by_cases hi : i≤520
  · exact h i hi
  constructor
  · intro hr
    obtain ⟨N,_,hn⟩ := standard_phase (h.physical proof hs hw).2 a b c d
    have he := (hn (t+i+104*N) (by omega)).mp
      (h.propagate proof hs hw (by omega) hr N)
    rw [standardPulse] at he
    unfold beat
    omega
  intro hb
  let r := (i-417)%104
  have hr : r<104 := Nat.mod_lt _ (by decide)
  have h0 : record s a b c d (t+(417+r))=true := by
    rw [h _ (by omega)]
    unfold beat at *
    unfold r
    omega
  have hm := h.propagate proof hs hw (by omega) h0 ((i-417)/104)
  rwa [show t+(417+r)+104*((i-417)/104)=t+i by unfold r;omega] at hm

theorem Sample.phase (h : Sample s a b c d t) (proof : Eight)
    (hs : InkRectangle s a b c d) (hw : ReadyAt s a b c d t) :
    PulseFrom s a b c d (t+10) := by
  intro i
  rw [Nat.add_assoc,h.forever proof hs hw,standardPulse,beat]
  omega

theorem LongSample.forever (h : LongSample s a b c d t) (proof : Eight)
    (hs : InkRectangle s a b c d) :
    ∀ i, record s a b c d (t+i)=true ↔ standardPulse (37+i) := by
  intro i
  by_cases hi : i<2866
  · exact h i hi
  rw [show t+i=t+2345+(i-2345) by omega,h.short.forever proof hs h.ready,standardPulse,beat]
  omega

theorem long_forever_iff (proof : Eight) (hs : InkRectangle s a b c d) :
    LongSample s a b c d t ↔ ∀ i, record s a b c d (t+i)=true ↔ standardPulse (37+i) :=
  ⟨fun h => h.forever proof hs,fun h i _ => h i⟩

theorem same_phase (proof : Eight) (hs : InkRectangle s a b c d)
    (h : Sample s a b c d t) (hw : ReadyAt s a b c d t)
    (h' : Sample s a b c d U) (hw' : ReadyAt s a b c d U) :
    t%104=U%104 := by
  have he := (h.phase proof hs hw).alignment (h'.phase proof hs hw')
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.propagate
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.forever
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.phase
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.LongSample.forever
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.long_forever_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.same_phase
