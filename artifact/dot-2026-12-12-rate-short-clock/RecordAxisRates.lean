import RecordAxisParity

/-!
# Axis-by-axis restrictions on an untagged record cycle

An even shift preserves the marked axes separately. An odd shift
exchanges them, so each axis gains the entire single-cycle mass
over a doubled cycle. No physical translating period is assumed.
-/
namespace LangtonsAnt.FinitePassage.Span

def Priced (q r : Nat) := 42*r≤q ∧ (0<r → r%2=q/2%2)

variable {s : State} {a b c d : Int} {U t q : Nat}

theorem AxisClock.priced (h : AxisClock s a b U q)
    (hl : ∀ p, s.board p=true → a≤p.1 ∧ p.1≤b) (he : q%2=0) (ht : U≤t) :
    Priced q (rise s a b t q) :=
  ⟨h.price hl ht,h.mod_four ht he⟩

theorem record_rises (s : State) (a b c d : Int) (t q : Nat) :
    (events s a b c d t q).length=rise s a b t q+rise (rotateState .east s) c d t q := by
  have hh := event_change s a b c d t q
  have hx := width_mono s a b (Nat.le_add_right t q)
  have hy := width_mono (rotateState .east s) c d (Nat.le_add_right t q)
  unfold extent heightSpan at hh
  unfold rise
  omega

theorem SignalCycle.axis_clocks (h : SignalCycle s a b c d U q) (he : q%2=0) :
    AxisClock s a b U q ∧ AxisClock (rotateState .east s) c d U q := by
  constructor
  · intro t ht
    simpa only [ite_eq_left he] using (h.axes ht).1
  intro t ht
  simpa only [ite_eq_left he] using (h.axes ht).2

theorem SignalCycle.even_price (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (he : q%2=0) (ht : U≤t) :
    Priced q (rise s a b t q) ∧ Priced q (rise (rotateState .east s) c d t q) :=
  ⟨(h.axis_clocks he).1.priced (fun p hp => (hs p hp).1) he ht,
   (h.axis_clocks he).2.priced
      (fun p hp => (hs (rotatePoint (inverseRotation .east) p) hp).2) he ht⟩

theorem SignalCycle.two (h : SignalCycle s a b c d U q) :
    SignalCycle s a b c d U (2*q) :=
  fun j hj => by rw [Nat.two_mul,←Nat.add_assoc,h _ (by omega),h j hj]

theorem SignalCycle.odd_rises (h : SignalCycle s a b c d U q)
    (ho : q%2≠0) (ht : U≤t) :
    rise s a b t (2*q)=(events s a b c d t q).length ∧
    rise (rotateState .east s) c d t (2*q)=(events s a b c d t q).length := by
  have hx : ∀ j≥U, newColumn s a b (j+q)=newColumn (rotateState .east s) c d j :=
    fun _ hj => by simpa only [ite_eq_right ho] using (h.axes hj).1
  have hy : ∀ j≥U, newColumn (rotateState .east s) c d (j+q)=newColumn s a b j :=
    fun _ hj => by simpa only [ite_eq_right ho] using (h.axes hj).2
  rw [Nat.two_mul,rise_add,rise_add,record_rises,rise_shift hx ht,rise_shift hy ht]
  exact ⟨rfl,Nat.add_comm _ _⟩

theorem SignalCycle.odd_count (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (ho : q%2≠0) (ht : U≤t) :
    (events s a b c d t q).length%2=1 := by
  have hp := (h.two.even_price hs (by omega) ht).1
  rw [(h.odd_rises ho ht).1] at hp
  have := hp.2 (h.positive (by omega) ht)
  omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.AxisClock.priced
#print axioms LangtonsAnt.FinitePassage.Span.record_rises
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.axis_clocks
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.even_price
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.two
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.odd_rises
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.odd_count
