import RibbonPeriodScore
import RibbonSlope

/-!
# A conditional period test at the strict 1/260 threshold.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

variable {s : State} {a b c d : Int} {U P t p r : Nat}

/-- Strictly less than 1/260 loss fixes every comparison bit. -/
theorem exact_iff (proof : Plans) (hs : InkRectangle s a b c d)
    (hc : SignalCycle s a b c d U P) (hp : 0<P) (hd : 104∣P) (ht : U≤t) :
    260*errors s a b c d t p P<P ↔ errors s a b c d t p P=0 := by
  constructor
  · intro h
    apply (zero_tail hc hp hd ht).mpr
    apply (Charges.phase_iff hs proof).mp
    refine ⟨P*3361,?_⟩
    rw [repeat_block hc hd ht];omega
  omega

theorem dichotomy (proof : Plans) (hs : InkRectangle s a b c d)
    (hc : SignalCycle s a b c d U P) (hp : 0<P) (hd : 104∣P) (ht : U≤t)
    (p : Nat) :
    errors s a b c d t p P=0 ∨
      ∃ k : Nat, 0<k ∧ errors s a b c d t p P=2*k ∧ P≤520*k := by
  have he := even hc hd ht hs p
  have hh := exact_iff (p:=p) proof hs hc hp hd ht
  by_cases hz : errors s a b c d t p P=0
  · exact .inl hz
  exact .inr ⟨errors s a b c d t p P/2,by omega⟩

/-- All bits locked at p, so phase p+r=102 is already the beginning
of the 168-query test. No initial time or width constraint. -/
private theorem accept {t : Nat} (h : ∀ i, record s a b c d (t+i)=true ↔ beat (p+i))
    (ha : (p+r)%104=102) :
    Probe.bare (Probe.bits s a b c d (t+r))=true := by
  rw [Probe.bare_iff,Probe.checkEnd,List.all_eq_true]
  constructor
  · intro i _ hi
    rw [show t+r+2+i=t+(r+2+i) by omega,h,beat]
    unfold beat at hi;omega
  intro i _
  rw [beq_iff_eq,Bool.eq_iff_iff,pulse,decide_eq_true_eq,Probe.bits]
  rw [show t+r+1874+i=t+(r+1874+i) by omega,h,beat];omega

def lead (p : Nat) := (102+104-p%104)%104

theorem physical (proof : Plans) (hs : InkRectangle s a b c d)
    (hc : SignalCycle s a b c d U P) (hp : 0<P) (hd : 104∣P) (ht : U≤t)
    (h : 260*errors s a b c d t p P<P) :
    lead p<104 ∧ (p+lead p)%104=102 ∧
    (∀ i, record s a b c d (t+i)=true ↔ beat (p+i)) ∧
    ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+lead p+2291) 104 v ∧
      StandardHighwayFrom s (t+lead p+2300) v := by
  have he := (zero_all hc hp hd ht).mp ((exact_iff proof hs hc hp hd ht).mp h)
  have ha : (p+lead p)%104=102 := by unfold lead;omega
  exact ⟨by unfold lead;omega,ha,he,(Probe.bare_sound proof hs (accept he ha)).2⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.exact_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.dichotomy
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.physical
