import RibbonLag

/-!
# Extracting windows by their actual observation deadlines

Offsets count departure ticks starting at phase 94. The initial
span test uses 37 on both axes. The ordinary window at clock r
needs observations through r+104, while the opening there only
needs observations through r+24. The following opening used to
bound a long gap fits strictly inside the 105-bit window.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Entry

def Broad (s : State) (a b c d : Int) (t : Nat) : Prop :=
  4≤t ∧ 37≤width s a b t ∧ 37≤width (rotateState .east s) c d t

def Slice (s : State) (a b c d : Int) (t n : Nat) : Prop :=
  ∀ i<n, record s a b c d (t+i)=true ↔ beat i

abbrev Shorter (s : State) (a b c d : Int) (t : Nat) := Slice s a b c d t 464

variable {s : State} {a b c d : Int} {t n k : Nat}

theorem clock_before (t k : Nat) : t≤clock t k := by unfold clock;omega

theorem clock_arrive (t k : Nat) : clock (t+1) k=clock t k+1 := by unfold clock;omega

private theorem Slice.pattern (h : Slice s a b c d t n) {i : Nat}
    (hi : i≤104) (hk : clock t k+i<t+n) :
    record s a b c d (clock t k+i)=true ∧ i%2=0 ↔ i=0 ∨ i=gap (kind k) ∨ i=104 := by
  have he : clock t k=t+clock 0 k := by unfold clock;omega
  rw [he,Nat.add_assoc,h _ (by omega)]
  simp only [beat,clock,gap,kind,decide_eq_true_eq]
  split <;> omega

private theorem Slice.horizontal (h : Slice s a b c d t n)
    (he : arrivalX s (clock t k)=true) {i : Nat} (hi : i≤104) (hk : clock t k+i<t+n) :
    newColumn s a b (clock t k+i)=true ↔ i=0 ∨ i=gap (kind k) ∨ i=104 := by
  rw [←h.pattern hi hk,(record_axes s a b c d _).1,Bool.and_eq_true,arrival_shift,he]
  simp

private theorem Slice.vertical (h : Slice s a b c d t n)
    (he : arrivalX s (clock t k)=false) {i : Nat} (hi : i≤104) (hk : clock t k+i<t+n) :
    newColumn (rotateState .east s) c d (clock t k+i)=true ↔
      i=0 ∨ i=gap (kind k) ∨ i=104 := by
  rw [←h.pattern hi hk,(record_axes s a b c d _).2,Bool.and_eq_true,arrival_shift,he]
  simp

theorem Slice.opening (h : Slice s a b c d t n) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) (hk : clock t k+24<t+n) :
    Opening s (clock (t+1) k) (kind k) := by
  rw [clock_arrive]
  obtain ⟨ht,hx,hy⟩ := hw
  have hle := clock_before t k
  cases he : arrivalX s (clock t k) with
  | false =>
    have hm : Twin (rotateState .east s) c d (clock t k) (kind k) := by
      intro i hi
      rw [h.vertical he (by omega) (by omega)]
      omega
    exact Opening.unrotate (r:=.east) (hm.opening
      (Nat.le_trans (by omega : 7≤width (rotateState .east s) c d t) (width_mono _ _ _ hle))
      (fun p hh => (hs (rotatePoint (inverseRotation .east) p) hh).2) (by omega))
  | true =>
    have hm : Twin s a b (clock t k) (kind k) := by
      intro i hi
      rw [h.horizontal he (by omega) (by omega)]
      omega
    exact hm.opening (Nat.le_trans (by omega : 7≤width s a b t) (width_mono _ _ _ hle))
      (fun p hh => (hs p hh).1) (by omega)

theorem Slice.window (h : Slice s a b c d t n) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) (hk : clock t k+104<t+n) :
    Window s (clock (t+1) k) (kind k) := by
  have hu := h.opening hs hw (k:=k) (by omega)
  have hv := h.opening hs hw (k:=k+1) (by
    rw [clock_step]
    have : duration (kind k)≤57 := by cases kind k <;> decide
    omega)
  rw [clock_step,kind_step] at hv
  have hb := hu.forward hv
  refine ⟨hu.first,?_,hu.transverse,hu.word⟩
  rw [clock_arrive] at hb ⊢
  cases he : arrivalX s (clock t k) with
  | false =>
    have hm : Doublet (rotateState .east s) c d (clock t k) (kind k) :=
      fun _ hi => h.vertical he hi (by omega)
    exact Link.unrotate (r:=.east) (hm.follow
      (Nat.le_trans hw.2.2 (width_mono _ _ _ (clock_before t k)))
      (fun p hh => (hs (rotatePoint (inverseRotation .east) p) hh).2) (hb.rotate .east))
  | true =>
    have hm : Doublet s a b (clock t k) (kind k) :=
      fun _ hi => h.horizontal he hi (by omega)
    exact hm.follow (Nat.le_trans hw.2.1 (width_mono _ _ _ (clock_before t k)))
      (fun p hh => (hs p hh).1) hb

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.clock_before
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.clock_arrive
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Slice.opening
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Slice.window
