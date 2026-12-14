import RecordCanonical

/-!
# Observing the standard pulse train without assuming the turn word

The signal hypothesis concerns only eventual equality of untagged
historical-enclosure record bits at one aligned phase U. In particular
it imposes no board or read agreement.
-/
namespace LangtonsAnt.FinitePassage.Span

def PulseFrom (s : State) (a b c d : Int) (U : Nat) : Prop :=
  ∀ i : Nat, record s a b c d (U+i)=true ↔ standardPulse i

def StandardSignal (s : State) (a b c d : Int) : Prop := ∃ U, PulseFrom s a b c d U

variable {s : State} {a b c d : Int} {U V q T : Nat} {v : Point}

theorem signal_of_standard (h : StandardHighwayFrom s T v) (a b c d : Int) :
    StandardSignal s a b c d := by
  obtain ⟨N,_,hm⟩ := standard_phase h a b c d
  refine ⟨T+104*N,fun i => ?_⟩
  rw [hm _ (by omega),standardPulse,standardPulse]
  omega

theorem PulseFrom.at_time (h : PulseFrom s a b c d U) {t : Nat} (ht : U≤t) :
    record s a b c d t=true ↔ standardPulse (t-U) := by
  have hh := h (t-U)
  rwa [Nat.add_sub_of_le ht] at hh

theorem PulseFrom.later (h : PulseFrom s a b c d U) (k : Nat) :
    PulseFrom s a b c d (U+104*k) := by
  intro i
  rw [h.at_time (by omega),standardPulse,standardPulse];omega

theorem PulseFrom.cycle (h : PulseFrom s a b c d U) : SignalCycle s a b c d U 104 := by
  intro t ht
  apply Bool.eq_iff_iff.mpr
  rw [h.at_time (by omega),h.at_time ht,standardPulse,standardPulse];omega

theorem PulseFrom.marker (h : PulseFrom s a b c d U) {t : Nat} (ht : U≤t) :
    (record s a b c d t=true ∧ record s a b c d (t+33)=true) ↔ (t-U)%104=4 := by
  rw [h.at_time ht,h.at_time (by omega),standardPulse,standardPulse]
  omega

theorem PulseFrom.alignment (h : PulseFrom s a b c d U) (h' : PulseFrom s a b c d V) :
    U%104=V%104 := by
  let t := U+104*V+4
  have hu : U≤t := by dsimp [t];omega
  have hv : V≤t := by dsimp [t];omega
  have ht := (h'.marker hv).mp ((h.marker hu).mpr (by dsimp [t];omega))
  dsimp [t] at ht
  omega

theorem PulseFrom.divides (h : PulseFrom s a b c d U) (hc : SignalCycle s a b c d V q) :
    104∣q := by
  let t := U+104*V+4
  have hu : U≤t := by dsimp [t];omega
  have hv : V≤t := by dsimp [t];omega
  have h₁ := (h.marker hu).mpr (by dsimp [t];omega)
  have h₂ := (h.marker (t:=t+q) (by omega)).mp (by
    rw [hc t hv,show t+q+33=t+33+q by omega,hc _ (by omega)]
    exact h₁)
  dsimp [t] at h₂
  omega

theorem StandardSignal.translation (h : StandardSignal s a b c d)
    (hi : InkRectangle s a b c d) : PeriodicTail s := by
  obtain ⟨U,hu⟩ := h
  exact (repeats_iff hi).mp ⟨U,104,by decide,hu.cycle⟩

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.signal_of_standard
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.cycle
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.alignment
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.divides
#print axioms LangtonsAnt.FinitePassage.Span.StandardSignal.translation
