import RibbonRawEdges

/-!
# Seven full windows and the last B opening

The last even mark is the departure at 416. The last odd axis is
constrained only up to (and including) 415. There is no next B mark
hypothesis and no short A gap after the last crossing.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Entry

def panelBase (i : Nat) := decide (i≤416 ∧ (i%2=0 ∨ 47≤i))

def BasePanel (s : State) (a b c d : Int) (t : Nat) : Prop :=
  ∀ i, panelBase i=true → (record s a b c d (t+i)=true ↔ beat i)

variable {s : State} {a b c d : Int} {t k : Nat}

private theorem BasePanel.pattern (h : BasePanel s a b c d t) {i : Nat}
    (hi : i≤104) (hk : k≤7) (hi₈ : k=7 → i≤57) :
    record s a b c d (clock t k+i)=true ∧ i%2=0 ↔ i=0 ∨ i=gap (kind k) ∨ i=104 := by
  by_cases hp : i%2=0
  · have hm : panelBase (clock 0 k+i)=true := by
      rw [panelBase,decide_eq_true_eq]
      unfold clock
      split <;> omega
    have he : clock t k=t+clock 0 k := by unfold clock;omega
    have hh := h _ hm
    rw [he,Nat.add_assoc,hh]
    simp only [beat,clock,gap,kind,decide_eq_true_eq]
    split <;> omega
  simp only [gap]
  split <;> omega

private theorem BasePanel.horizontal (h : BasePanel s a b c d t)
    (he : arrivalX s (clock t k)=true) {i : Nat} (hi : i≤104) (hk : k≤7) (hi₈ : k=7 → i≤57) :
    newColumn s a b (clock t k+i)=true ↔ i=0 ∨ i=gap (kind k) ∨ i=104 := by
  rw [←h.pattern hi hk hi₈,(record_axes s a b c d _).1,Bool.and_eq_true,arrival_shift,he]
  simp

private theorem BasePanel.vertical (h : BasePanel s a b c d t)
    (he : arrivalX s (clock t k)=false) {i : Nat} (hi : i≤104) (hk : k≤7) (hi₈ : k=7 → i≤57) :
    newColumn (rotateState .east s) c d (clock t k+i)=true ↔
      i=0 ∨ i=gap (kind k) ∨ i=104 := by
  rw [←h.pattern hi hk hi₈,(record_axes s a b c d _).2,Bool.and_eq_true,arrival_shift,he]
  simp

theorem BasePanel.opening (h : BasePanel s a b c d t) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) (hk : k≤7) :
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

theorem BasePanel.window (h : BasePanel s a b c d t) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) (hk : k<7) :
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

theorem Crossing.second_depth (h : Crossing s j true) :
    InRange false (depth s (j+47) false) := by
  have ht := travel (run s j).dir (run s (j+14)) 33
  have hd : (run s (j+14)).dir=(run s j).dir := h.left.first.facing
  rw [←run_add,show j+14+33=j+47 by omega,stride,hd,ite_eq_left rfl] at ht
  have hx := h.ceiling (i:=47) (by decide)
  have hu := h.left.first.next
  rw [show gap true=14 from rfl] at hu
  have he : depth s (j+47) false=(chart s j true).u (run s (j+47)).pos := h.next_depth
  rw [he]
  change 0≤(chart s j true).u (run s (j+47)).pos at hx
  simp only [InRange,Chart.u,chart,Bool.false_eq_true,ite_false] at hx ⊢
  unfold Reach at ht
  omega

theorem BasePanel.bridge (h : BasePanel s a b c d t) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) (hk : k<6) :
    Bridge s (clock (t+1) k) (kind k) := by
  refine ⟨h.window hs hw (by omega),?_⟩
  rw [←kind_step,←clock_step]
  exact h.window hs hw (by omega)

theorem BasePanel.thin (h : BasePanel s a b c d t) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) : ∀ k<7, ThinArc s (clock (t+1) k) (kind k) := by
  intro k hk
  have hc : Crossing s (clock (t+1) k) (kind k) := by
    refine ⟨h.window hs hw hk,?_⟩
    rw [←kind_step,←clock_step]
    exact h.opening hs hw (by omega)
  refine ⟨hc,?_⟩
  cases he : kind k
  · rw [he] at hc
    exact hc.end_depth
  rw [he] at hc
  rw [←hc.next_depth]
  exact hc.second_depth

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.BasePanel.opening
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.BasePanel.window
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Crossing.second_depth
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.BasePanel.bridge
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.BasePanel.thin
