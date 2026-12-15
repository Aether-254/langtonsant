import RibbonBudget

/-!
# A finite low-defect criterion with a bounded onset

E counts actual disagreements of the untagged historical signal
against a chosen phase over an arbitrary interval. Given Routes
and an initial ink enclosure, a single interval attaining either
length threshold forces exact continuation in that phase. No
extra positive-fraction, recurrence or periodicity hypothesis is
used. The constants are sufficient, not claimed optimal.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
variable {s : State} {a b c d : Int} {t p n u q m : Nat}

theorem budget_tail (proof : Routes) (hs : InkRectangle s a b c d)
    (hn : budget (errors s a b c d t p n)≤n) :
    ∃ r, r+464≤budget (errors s a b c d t p n) ∧ (p+r)%104=0 ∧
      (∀ i≥r, record s a b c d (t+i)=true ↔ beat (p+i)) ∧
      ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (t+r+426) v := by
  obtain ⟨r,hr,hp,hw,h⟩ := protect_prefix hs hn
  refine ⟨r,hr,hp,?_,h.standard proof hs hw⟩
  intro i hi
  rw [show t+i=t+r+(i-r) by omega,h.forever proof hs hw,beat,beat]
  omega

theorem errors_stop {r : Nat} (h : ∀ i≥r, record s a b c d (t+i)=true ↔ beat (p+i))
    (hn : r≤n) : errors s a b c d t p n=errors s a b c d t p r := by
  rw [errors_split s a b c d t p hn]
  have he : Perfect s a b c d (t+r) (p+r) (n-r) := by
    intro i _
    rw [Nat.add_assoc,Nat.add_assoc,h _ (by omega)]
  rw [zero_errors.mpr he,Nat.add_zero]

theorem budget_stable (proof : Routes) (hs : InkRectangle s a b c d)
    (hn : budget (errors s a b c d t p n)≤n)
    (hm : budget (errors s a b c d t p n)≤m+464) :
    errors s a b c d t p m=errors s a b c d t p n := by
  obtain ⟨r,hr,_,hf,_⟩ := budget_tail proof hs hn
  exact (errors_stop hf (by omega : r≤m)).trans (errors_stop hf (by omega : r≤n)).symm

theorem budget_phase (hs : InkRectangle s a b c d) (proof : Routes)
    (hn : budget (errors s a b c d t p n)≤n)
    (hm : budget (errors s a b c d u q m)≤m) :
    (p+u)%104=(q+t)%104 := by
  obtain ⟨r,_,hr,hx,h⟩ := protect hs hn
  obtain ⟨k,_,hk,hy,h'⟩ := protect hs hm
  have he := (h.phase proof hs hx).alignment (h'.phase proof hs hy)
  omega

theorem budget_phase_iff (hs : InkRectangle s a b c d) (proof : Routes) :
    (∃ n, budget (errors s a b c d t p n)≤n) ↔
      ∃ r, ∀ i≥r, record s a b c d (t+i)=true ↔ beat (p+i) := by
  constructor
  · rintro ⟨_,hn⟩
    obtain ⟨r,_,_,hf,_⟩ := budget_tail proof hs hn
    exact ⟨r,hf⟩
  rintro ⟨r,hf⟩
  let n := r+budget (errors s a b c d t p r)
  exact ⟨n,by rw [errors_stop hf (Nat.le_add_right r _)];unfold n;omega⟩

theorem budget_iff (hs : InkRectangle s a b c d) (proof : Routes) :
    (∃ t p n, budget (errors s a b c d t p n)≤n) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨_,_,_,hn⟩
    obtain ⟨_,_,_,_,hh⟩ := budget_tail proof hs hn
    exact ⟨_,hh⟩
  rintro ⟨_,_,_,hh⟩
  obtain ⟨u,h⟩ := signal_of_standard hh a b c d
  refine ⟨u+94,0,(budget_phase_iff hs proof).mpr ⟨0,?_⟩⟩
  intro i _
  rw [Nat.add_assoc,h,standardPulse,beat]
  omega

theorem two_rates (hs : InkRectangle s a b c d) (proof : Routes)
    (hn : ¬∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v)
    (t p n : Nat) :
    n≤min (312*errors s a b c d t p n+3017) (520*errors s a b c d t p n+2440) := by
  have he : ¬budget (errors s a b c d t p n)≤n :=
    fun h => hn ((budget_iff hs proof).mp ⟨_,_,_,h⟩)
  unfold budget at he
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.budget_tail
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.errors_stop
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.budget_stable
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.budget_phase
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.budget_phase_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.budget_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.two_rates
