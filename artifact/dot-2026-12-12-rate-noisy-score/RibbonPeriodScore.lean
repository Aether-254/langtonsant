import RibbonSpectrumCommon
import RecordAxisRates

/-!
# Synchronized losses: repetition, parity and recovery from a later suffix.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

variable {s : State} {a b c d : Int} {t U P p : Nat}

/-- Rotate both start and comparison phase together, not just the start. -/
theorem repeat_block (hc : SignalCycle s a b c d U P) (hd : 104∣P)
    (ht : U≤t) (p k : Nat) :
    errors s a b c d t p (P*k)=k*errors s a b c d t p P := by
  have hc' : SignalCycle s a b c d t P := fun i hi => hc i (by omega)
  induction k with
  | zero => simp [errors]
  | succ k ih =>
    rw [Nat.mul_succ,errors_add,ih,Gain.rotate hc' hd,Nat.succ_mul]

/-- Evenness also holds when one of the axes never advances. -/
theorem even (hc : SignalCycle s a b c d U P) (hd : 104∣P) (ht : U≤t)
    (hs : InkRectangle s a b c d) (p : Nat) :
    errors s a b c d t p P%2=0 := by
  have hp := Nat.mod_eq_zero_of_dvd hd
  obtain ⟨⟨_,hx⟩,⟨_,hy⟩⟩ := hc.even_price hs (by omega) ht
  have hm := Gain.mass s a b c d t p P
  have ha := Gain.whole hd p
  have he := Gain.Spectrum.partition (record s a b c d) t p P
  change _=(events s a b c d t P).length at he
  rw [record_rises] at he
  omega

/-- Exact on a single common period iff exact on the entire suffix. -/
theorem zero_all (hc : SignalCycle s a b c d U P) (hp : 0<P) (hd : 104∣P)
    (ht : U≤t) :
    errors s a b c d t p P=0 ↔ ∀ i, record s a b c d (t+i)=true ↔ beat (p+i) := by
  rw [zero_errors]
  constructor
  · intro h i
    have hh := hc.iterate (T:=t+i%P) (by omega) (i/P)
    rw [Nat.add_assoc,Nat.mod_add_div] at hh
    rw [hh,h _ (Nat.mod_lt _ hp)]
    have he := Nat.mod_mod_of_dvd i hd
    unfold beat
    omega
  exact fun h i _ => h i

/-- An eventual exact match descends to the first period even if the
match starts much later. -/
theorem zero_tail (hc : SignalCycle s a b c d U P) (hp : 0<P) (hd : 104∣P)
    (ht : U≤t) :
    errors s a b c d t p P=0 ↔
      ∃ r, ∀ i≥r, record s a b c d (t+i)=true ↔ beat (p+i) := by
  constructor
  · exact fun h => ⟨0,fun i _ => (zero_all hc hp hd ht).mp h i⟩
  rintro ⟨r,h⟩
  apply (zero_all hc hp hd ht).mpr
  intro i
  have hm := Nat.le_mul_of_pos_left r hp
  have hh := h (i+P*r) (by omega)
  rw [←Nat.add_assoc,hc.iterate (show U≤t+i by omega) r] at hh
  have he := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hd r)
  rw [hh]
  unfold beat;omega

end LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.repeat_block
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.even
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.zero_all
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.zero_tail
