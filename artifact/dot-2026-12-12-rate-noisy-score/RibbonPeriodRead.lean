import RibbonPeriodTest

/-!
# A one-period record-only decision given a certified eventual cycle.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

variable {s : State} {a b c d : Int} {U V P t u p q : Nat}

private theorem phase (h : ∀ i, record s a b c d (t+i)=true ↔ beat (p+i)) :
    PulseFrom s a b c d (t+(114-p%104)%104) := by
  intro i
  rw [Nat.add_assoc,h,beat,standardPulse];omega

theorem alignment (hc : SignalCycle s a b c d U P) (hp : 0<P) (hd : 104∣P)
    (ht : U≤t) (hu : U≤u)
    (he : errors s a b c d t p P=0) (hf : errors s a b c d u q P=0) :
    (p+u)%104=(q+t)%104 := by
  have ha := phase ((zero_all hc hp hd ht).mp he)
  have hb := phase ((zero_all hc hp hd hu).mp hf)
  have := ha.alignment hb
  omega

theorem standard_phase_score (hc : SignalCycle s a b c d U P) (hp : 0<P)
    (ht : U≤t) (hv : PulseFrom s a b c d V) :
    104∣P ∧ ∃ p<104, errors s a b c d t p P=0 := by
  have hd := hv.divides hc
  let p := (t%104+114-V%104)%104
  refine ⟨hd,p,by unfold p;omega,(zero_tail hc hp hd ht).mpr ⟨V,?_⟩⟩
  intro i hi
  rw [hv.at_time (by omega),standardPulse,beat];unfold p;omega

/-- Only P consecutive *departures* are queried, starting at argument
zero of f. This procedure relies on the externally established cycle. -/
def recognize (f : Nat → Bool) (P : Nat) : Bool :=
  decide (104∣P) && (List.range 104).any fun p =>
    decide (260*((List.range P).filter (fun i => f i != pulse (p+i))).length<P)

theorem recognize_spec (proof : Plans) (hs : InkRectangle s a b c d)
    (hc : SignalCycle s a b c d U P) (hp : 0<P) (ht : U≤t) :
    recognize (fun i => record s a b c d (t+i)) P=true ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  simp only [recognize,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨hd,p,_,he⟩
    obtain ⟨_,_,_,v,hv,_,hh⟩ := physical (p:=p) proof hs hc hp hd ht he
    exact ⟨_,v,hv,hh⟩
  rintro ⟨_,_,_,hh⟩
  obtain ⟨_,hv⟩ := signal_of_standard hh a b c d
  obtain ⟨hd,p,hl,he⟩ := standard_phase_score hc hp ht hv
  exact ⟨hd,p,hl,(exact_iff proof hs hc hp hd ht).mpr he⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.alignment
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.standard_phase_score
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.recognize_spec
