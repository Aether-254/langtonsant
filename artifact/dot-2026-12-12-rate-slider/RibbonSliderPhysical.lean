import RibbonSliderKernel

/-!
# Physical injectivity for a single fixed-phase comparator

One loss per start, on windows offset by one tick. The reference
satisfies InkRectangle. The comparison word can be arbitrary.
Both endpoints of the covered input interval are recovered.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

open Signal Spectrum Lens

def score (s : State) (a b c d : Int) (t : Nat) := errors s a b c d t 0 104

variable {m t : Nat} {s : State} {a b c d : Int}

theorem same_iff {f g : Nat → Bool} (hm : 209≤m) (hh : Holes (hist f 104)) :
    Same f g m ↔ ∀ i<m+103, f i=g i := by
  refine ⟨?_,same_of_bits⟩
  intro he i hi
  have hx := shadow hm he
  have hb := (hx.balanced (by omega : 0<m)).unique
    (by simpa only [Nat.zero_add] using hh)
  simp only [Nat.zero_add] at hb
  have hi₀ : i%4<104 := by omega
  have hv := congrFun hb (i%4)
  rw [hist_initial _ hi₀,hist_initial _ hi₀] at hv
  apply delta_one.mp
  rw [hx.repeat4 _ hi]
  have h := delta_eq f g (i%4)
  change atom f (i%4)=atom g (i%4) at hv
  rw [hv] at h
  omega

theorem score_shift (s : State) (a b c d : Int) (t j : Nat) :
    score s a b c d (t+j)=loss (panel s a b c d t) j := by
  rw [score,←panel_cost,loss]
  congr 1
  funext i
  simp only [panel,Nat.add_assoc]

theorem compare (hs : InkRectangle s a b c d) (hm : 209≤m) (g : Nat → Bool) :
    (∀ j<m, score s a b c d (t+j)=loss g j) ↔
    ∀ i<m+103, record s a b c d (t+i)=g i := by
  simp only [score_shift]
  exact same_iff hm (panel_holes hs t (Nat.le_refl _))

theorem compare_two (hs : InkRectangle s a b c d) (hm : 209≤m)
    (u : State) (e f g h : Int) (z : Nat) :
    (∀ j<m, score s a b c d (t+j)=score u e f g h (z+j)) ↔
    ∀ i<m+103, record s a b c d (t+i)=record u e f g h (z+i) := by
  simp only [score_shift]
  exact same_iff hm (panel_holes hs t (Nat.le_refl _))

theorem tails (hs : InkRectangle s a b c d) (g : Nat → Bool) :
    (∀ j, score s a b c d (t+j)=loss g j) ↔
    ∀ i, record s a b c d (t+i)=g i := by
  constructor
  · intro he i
    exact (compare hs (t:=t) (by omega : 209≤209+i) g).mp (fun j _ => he j) i (by omega)
  intro he j
  exact (compare hs (t:=t) (by omega : 209≤209+j) g).mpr (fun i _ => he i) j (by omega)

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.same_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.score_shift
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.compare
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.compare_two
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.tails
