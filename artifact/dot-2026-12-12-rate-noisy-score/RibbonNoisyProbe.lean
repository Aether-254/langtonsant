import RibbonNoise

/-!
# Positive noisy detection without a supplied cycle.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

/-- A positive-only noisy test with no cycle assumption. In contrast to
`decode`, the length need not be a period or a multiple of 104. -/
def allowed (w : Nat → Option Bool) (n e p : Nat) :=
  decide (260*(2*e+holes w n)+3361≤n) && decide (loss w (model p) n≤e)

def inspect (w : Nat → Option Bool) (n e : Nat) : Option Nat :=
  (List.range 104).find? (allowed w n e)

variable {s : State} {a b c d : Int} {t p n e : Nat} {w : Nat → Option Bool}

theorem fit (hw : loss w (observed s a b c d t) n≤e) (hv : allowed w n e p=true) :
    260*errors s a b c d t p n+3361≤n ∧
    errors s a b c d t p n≤2*e+holes w n := by
  rw [allowed,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hv
  have := triangle s a b c d t p n w
  omega

theorem inspect_sound (proof : Plans) (hs : InkRectangle s a b c d)
    (hw : loss w (observed s a b c d t) n≤e) (hv : inspect w n e=some p) :
    p<104 ∧ 260*(2*e+holes w n)+3361≤n ∧
    ∃ r, r+452≤260*(2*e+holes w n)+3361 ∧ (p+r)%104=0 ∧
      (∀ i≥r, record s a b c d (t+i)=true ↔ beat (p+i)) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+r+417) 104 v ∧
        StandardHighwayFrom s (t+r+426) v := by
  have hh := List.find?_some hv
  obtain ⟨hn,he⟩ := fit hw hh
  rw [allowed,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hh
  obtain ⟨r,hr,hp,hf,h⟩ := Charges.tail proof hs hn
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hv),hh.1,r,by omega,hp,hf,h⟩

theorem inspect_phase {u q m f : Nat} {w' : Nat → Option Bool}
    (proof : Plans) (hs : InkRectangle s a b c d)
    (hw : loss w (observed s a b c d t) n≤e) (hv : inspect w n e=some p)
    (hw' : loss w' (observed s a b c d u) m≤f) (hv' : inspect w' m f=some q) :
    (p+u)%104=(q+t)%104 :=
  Charges.phase hs proof (fit hw (List.find?_some hv)).1 (fit hw' (List.find?_some hv')).1

theorem inspect_exact (proof : Plans) (hs : InkRectangle s a b c d)
    (hw : loss w (observed s a b c d t) n≤e) (hb : 260*(2*e+holes w n)+3361≤n)
    (hl : p<104) (he : errors s a b c d t p n=0) :
    inspect w n e=some p := by
  have hv : allowed w n e p=true := by
    rw [allowed,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨hb,by rw [←same_loss he];exact hw⟩
  cases hh : inspect w n e with
  | none =>
    exact ((List.find?_eq_none.mp hh) p (List.mem_range.mpr hl) hv).elim
  | some q =>
    have hq := List.mem_range.mp (List.mem_of_find?_eq_some hh)
    have ha := Charges.phase hs proof (fit hw hv).1 (fit hw (List.find?_some hh)).1
    rw [show q=p by omega]

end LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.fit
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.inspect_sound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.inspect_phase
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.inspect_exact
