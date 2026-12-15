import RibbonDoublet

/-!
# Nine windows from 521 untagged record bits

Time t in this file is a departure time, i.e. phase 94 in a
standard block. The marked offsets within each group of 104 are
0, 14, 47 and 57. The last required bit is at t+520.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

def beat (i : Nat) : Prop := i%104=0 ∨ i%104=14 ∨ i%104=47 ∨ i%104=57

def Sample (s : State) (a b c d : Int) (t : Nat) : Prop :=
  ∀ i≤520, record s a b c d (t+i)=true ↔ beat i

def ReadyAt (s : State) (a b c d : Int) (t : Nat) : Prop :=
  4≤t ∧ floorSize (arrivalX s t)≤width s a b t ∧
    floorSize (!arrivalX s t)≤width (rotateState .east s) c d t

variable {s : State} {a b c d : Int} {t k : Nat}

private theorem clock_data (t : Nat) (hk : k≤8) :
    clock t k=t+clock 0 k ∧ clock 0 k≤416 ∧
    (clock 0 k%2=0 ↔ kind k=true) := by
  simp only [clock,kind,decide_eq_true_eq]
  split <;> omega

private theorem pattern (k i : Nat) (hi : i≤104) :
    beat (clock 0 k+i) ∧ i%2=0 ↔ i=0 ∨ i=gap (kind k) ∨ i=104 := by
  simp only [beat,clock,gap,kind,decide_eq_true_eq]
  split <;> omega

theorem Sample.filtered (h : Sample s a b c d t) (hk : k≤8) (i : Nat) (hi : i≤104) :
    record s a b c d (clock t k+i)=true ∧ i%2=0 ↔ i=0 ∨ i=gap (kind k) ∨ i=104 := by
  obtain ⟨hl,hh,_⟩ := clock_data t hk
  rw [hl,Nat.add_assoc,h _ (by omega)]
  exact pattern _ _ hi

theorem Sample.horizontal (h : Sample s a b c d t) (hk : k≤8)
    (he : arrivalX s (clock t k)=true) : Doublet s a b (clock t k) (kind k) := by
  intro i hi
  rw [←h.filtered hk i hi,(record_axes s a b c d _).1,Bool.and_eq_true,arrival_shift,he]
  simp

theorem Sample.vertical (h : Sample s a b c d t) (hk : k≤8)
    (he : arrivalX s (clock t k)=false) :
    Doublet (rotateState .east s) c d (clock t k) (kind k) := by
  intro i hi
  rw [←h.filtered hk i hi,(record_axes s a b c d _).2,Bool.and_eq_true,arrival_shift,he]
  simp

theorem Sample.windows (h : Sample s a b c d t) (hs : InkRectangle s a b c d)
    (hw : ReadyAt s a b c d t) (hk : k≤8) :
    Window s (clock t k+1) (kind k) := by
  obtain ⟨ht,hx,hy⟩ := hw
  obtain ⟨hc,_,hp⟩ := clock_data t hk
  have hle : t≤clock t k := by omega
  have he : arrivalX s (clock t k)=if kind k then arrivalX s t else !arrivalX s t := by
    simp only [hc,arrival_shift,hp]
  cases e : arrivalX s (clock t k) with
  | false =>
    apply Window.unrotate (r:=.east)
    apply (h.vertical hk e).window
    · have hk' : kind k= !arrivalX s t := by
        cases h1 : kind k <;> cases h2 : arrivalX s t <;> simp [e,h1,h2] at he ⊢
      rw [hk']
      exact Nat.le_trans hy (width_mono _ _ _ hle)
    · exact fun p hh => (hs (rotatePoint (inverseRotation .east) p) hh).2
    omega
  | true =>
    apply (h.horizontal hk e).window
    · have hk' : kind k=arrivalX s t := by
        cases h1 : kind k <;> cases h2 : arrivalX s t <;> simp [e,h1,h2] at he ⊢
      rw [hk']
      exact Nat.le_trans hx (width_mono _ _ _ hle)
    · exact fun p hh => (hs p hh).1
    omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.filtered
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.horizontal
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.vertical
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.windows
