import RibbonLensHundred

/-!
# Why a physical panel misses a slot in every residue class

Four consecutive ticks spaced by four cannot all be records.
They would be on the same axis. The first two buy the span
required for the near-side pair argument at the third one.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

open Entry
variable {s : State} {a b c d : Int} {t n : Nat}

private theorem no_tiny_east (h : Pair s a b t n) (hs : Supported s a b)
    (hn : n≤4) (he : eastEnd s b t<(run s (t+1)).pos.1) : False := by
  have hm := (h.normal hs he).mem
  have hp := h.positive
  have hh : table n=[] := by
    rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with
      rfl|rfl|rfl|rfl <;> decide +kernel
  rw [hh] at hm
  contradiction

theorem no_tiny (h : Pair s a b t n) (hs : Supported s a b) (hn : n≤4) : False := by
  have hl := h.left
  rw [newColumn,decide_eq_true_eq] at hl
  rcases hl with hw|he
  · apply no_tiny_east h.opposite hs.opposite hn
    rw [(turn_end s a b t).1,rotate_run]
    change _< -(run s (t+1)).pos.1
    omega
  exact no_tiny_east h hs hn he

theorem fourth (hs : Supported s a b) (hw : 2≤width s a b t)
    (ha : newColumn s a b t=true) (hb : newColumn s a b (t+4)=true) : False := by
  obtain ⟨k,hk,⟨hp,hx⟩,hn⟩ := EastExcursionReplay.least_witness
    (fun i => 0<i ∧ newColumn s a b (t+i)=true) 4 ⟨by decide,hb⟩
  refine no_tiny ⟨hp,by omega,ha,hx,?_⟩ hs hk
  intro i hi hj
  exact Bool.eq_false_iff.mpr (fun he => hn i hj ⟨hi,he⟩)

theorem missing_column (hs : Supported s a b)
    (h : ∀ i<4, newColumn s a b (t+4*i)=true) : False := by
  have ha := width_step s a b t
  have hb := width_step s a b (t+4)
  have hx : newColumn s a b t=true := h 0 (by decide)
  have hy : newColumn s a b (t+4)=true := h 1 (by decide)
  rw [hx,ite_eq_left rfl] at ha
  rw [hy,ite_eq_left rfl] at hb
  have := width_mono s a b (show t+1≤t+4 by omega)
  have := width_mono s a b (show t+4+1≤t+8 by omega)
  exact fourth (t:=t+8) hs (by omega) (h 2 (by decide)) (h 3 (by decide))

theorem missing (hs : InkRectangle s a b c d) (t : Nat) :
    ∃ i<4, record s a b c d (t+4*i)=false := by
  apply Classical.byContradiction
  intro hn
  have he (i : Nat) (hi : i<4) : record s a b c d (t+4*i)=true :=
    Classical.byContradiction (fun h => hn ⟨i,hi,Bool.eq_false_iff.mpr h⟩)
  cases hx : arrivalX s t with
  | true =>
    apply missing_column (t:=t) (s:=s) (a:=a) (b:=b) (fun p hp => (hs p hp).1)
    intro i hi
    rw [(record_axes s a b c d _).1,he _ hi,arrival_shift,ite_eq_left (by omega),hx]
    rfl
  | false =>
    apply missing_column (t:=t) (s:=rotateState .east s) (a:=c) (b:=d)
      (fun p hp => (hs (rotatePoint (inverseRotation .east) p) hp).2)
    intro i hi
    rw [(record_axes s a b c d _).2,he _ hi,arrival_shift,ite_eq_left (by omega),hx]
    rfl

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.no_tiny
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.fourth
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.missing_column
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.missing
