import RibbonTrim

/-!
# Geometry with both boundary slivers omitted

Only the working parity is ever used at a window. The eight complete
windows use offsets up to 104 from their own origins. The final
opening starts at 416 and uses only offsets up to 24.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Entry

abbrev Stagger (s : State) (a b c d : Int) (t : Nat) : Prop :=
  Probe.panel (Probe.recorded s a b c d t)

variable {s : State} {a b c d : Int} {t k : Nat}

private theorem Stagger.pattern (h : Stagger s a b c d t) {i : Nat}
    (hi : i≤104) (hk : k≤8) (hi₈ : k=8 → i≤24) :
    record s a b c d (clock t k+i)=true ∧ i%2=0 ↔ i=0 ∨ i=gap (kind k) ∨ i=104 := by
  by_cases hp : i%2=0
  · have hm : Probe.keep (clock 0 k+i)=true := by
      rw [Probe.keep,decide_eq_true_eq]
      unfold clock
      split <;> omega
    have he : clock t k=t+clock 0 k := by unfold clock;omega
    have hh := h _ hm
    unfold Probe.recorded at hh
    rw [he,Nat.add_assoc,hh]
    simp only [beat,clock,gap,kind,decide_eq_true_eq]
    split <;> omega
  simp only [gap]
  split <;> omega

private theorem Stagger.horizontal (h : Stagger s a b c d t)
    (he : arrivalX s (clock t k)=true) {i : Nat} (hi : i≤104) (hk : k≤8) (hi₈ : k=8 → i≤24) :
    newColumn s a b (clock t k+i)=true ↔ i=0 ∨ i=gap (kind k) ∨ i=104 := by
  rw [←h.pattern hi hk hi₈,(record_axes s a b c d _).1,Bool.and_eq_true,arrival_shift,he]
  simp

private theorem Stagger.vertical (h : Stagger s a b c d t)
    (he : arrivalX s (clock t k)=false) {i : Nat} (hi : i≤104) (hk : k≤8) (hi₈ : k=8 → i≤24) :
    newColumn (rotateState .east s) c d (clock t k+i)=true ↔
      i=0 ∨ i=gap (kind k) ∨ i=104 := by
  rw [←h.pattern hi hk hi₈,(record_axes s a b c d _).2,Bool.and_eq_true,arrival_shift,he]
  simp

theorem Stagger.opening (h : Stagger s a b c d t) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) (hk : k≤8) :
    Opening s (clock (t+1) k) (kind k) := by
  rw [clock_arrive]
  obtain ⟨ht,hx,hy⟩ := hw
  have hle := clock_before t k
  cases he : arrivalX s (clock t k) with
  | false =>
    have hm : Twin (rotateState .east s) c d (clock t k) (kind k) := by
      intro i hi
      rw [h.vertical he (by omega) hk (by omega)]
      omega
    exact Opening.unrotate (r:=.east) (hm.opening
      (Nat.le_trans (by omega : 7≤width (rotateState .east s) c d t) (width_mono _ _ _ hle))
      (fun p hh => (hs (rotatePoint (inverseRotation .east) p) hh).2) (by omega))
  | true =>
    have hm : Twin s a b (clock t k) (kind k) := by
      intro i hi
      rw [h.horizontal he (by omega) hk (by omega)]
      omega
    exact hm.opening (Nat.le_trans (by omega : 7≤width s a b t) (width_mono _ _ _ hle))
      (fun p hh => (hs p hh).1) (by omega)

theorem Stagger.window (h : Stagger s a b c d t) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) (hk : k<8) :
    Window s (clock (t+1) k) (kind k) := by
  have hu := h.opening hs hw (k:=k) (by omega)
  have hv := h.opening hs hw (k:=k+1) (by omega)
  rw [clock_step,kind_step] at hv
  have hb := hu.forward hv
  refine ⟨hu.first,?_,hu.transverse,hu.word⟩
  rw [clock_arrive] at hb ⊢
  cases he : arrivalX s (clock t k) with
  | false =>
    have hm : Doublet (rotateState .east s) c d (clock t k) (kind k) :=
      fun _ hi => h.vertical he hi (by omega) (by omega)
    exact Link.unrotate (r:=.east) (hm.follow
      (Nat.le_trans hw.2.2 (width_mono _ _ _ (clock_before t k)))
      (fun p hh => (hs (rotatePoint (inverseRotation .east) p) hh).2) (hb.rotate .east))
  | true =>
    have hm : Doublet s a b (clock t k) (kind k) :=
      fun _ hi => h.horizontal he hi (by omega) (by omega)
    exact hm.follow (Nat.le_trans hw.2.1 (width_mono _ _ _ (clock_before t k)))
      (fun p hh => (hs p hh).1) hb

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Stagger.opening
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Stagger.window
