import RibbonSample

/-!
# Eight actual arcs, including the last endpoint

The last A arrival has nonnegative depth from the preceding B
window. Its upper bound uses its own first pair only; an additional
B window after the observed record segment is unnecessary.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
variable {s : State} {a b c d : Int} {j k t : Nat}

theorem Window.depth_of_nonneg (h : Window s j true) (hx : 0≤depth s j true) :
    InRange true (depth s j true) := by
  have hp : (run s (j+47)).dir.horizontal≠(run s j).dir.horizontal := by
    simpa only [Chart.perp,chart,duration,ite_true] using perpendicular s j true
  have ht := travel (run s (j+47)).dir (run s j) 47
  rw [←run_add,stride,ite_eq_right hp] at ht
  have hu := travel (run s (j+47)).dir (run s (j+14)) 33
  have hd : (run s (j+14)).dir=(run s j).dir := h.first.facing
  rw [←run_add,show j+14+33=j+47 by omega,stride,hd,ite_eq_right hp] at hu
  have hz := transverse_unit hp h.transverse
  have hl : depth s j true=along (run s (j+47)).dir (run s (j+47)).pos-1-
      along (run s (j+47)).dir (run s j).pos := by
    simp only [depth,chart,Chart.v,duration,ite_true]
  change 0≤depth s j true ∧ depth s j true≤17 ∧ depth s j true%2=1
  rw [show gap true=14 from rfl] at hz
  unfold Reach at ht hu
  omega


theorem paired (ha : Bridge s j true) (hb : Bridge s (j+47) false) :
    Arc s j true ∧ Arc s (j+47) false := by
  refine ⟨⟨ha,ha.first_depth,?_⟩,⟨hb,ha.second_depth,?_⟩⟩
  · rw [←ha.next_depth]
    exact ha.second_depth
  rw [←hb.next_depth]
  apply hb.right.depth_of_nonneg
  rw [←Bool.not_false,hb.next_depth]
  have h := hb.ceiling (i:=57) (by decide)
  exact h

theorem Sample.stream (h : Sample s a b c d t) (hs : InkRectangle s a b c d)
    (hw : ReadyAt s a b c d t) (hk : k≤8) :
    Window s (clock (t+1) k) (kind k) := by
  rw [show clock (t+1) k=clock t k+1 by unfold clock;split <;> omega]
  exact h.windows hs hw hk

theorem Sample.bridge (h : Sample s a b c d t) (hs : InkRectangle s a b c d)
    (hw : ReadyAt s a b c d t) (hk : k<8) :
    Bridge s (clock (t+1) k) (kind k) := by
  refine ⟨h.stream hs hw (by omega),?_⟩
  rw [←kind_step,←clock_step]
  exact h.stream hs hw (by omega)

theorem Sample.arcs (h : Sample s a b c d t) (hs : InkRectangle s a b c d)
    (hw : ReadyAt s a b c d t) : ∀ k<8, Arc s (clock (t+1) k) (kind k) := by
  intro k hk
  let r := 2*(k/2)
  have he : kind r=true := by unfold kind r;rw [decide_eq_true_eq];omega
  have ha := h.bridge hs hw (k:=r) (by unfold r;omega)
  have hb := h.bridge hs hw (k:=r+1) (by unfold r;omega)
  rw [clock_step,kind_step,he] at hb
  rw [he] at ha
  rcases show k=r ∨ k=r+1 by unfold r;omega with h0|h1
  · rw [h0,he]
    exact (paired ha hb).1
  rw [h1,clock_step,kind_step,he]
  exact (paired ha hb).2

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Window.depth_of_nonneg
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.paired
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.stream
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.bridge
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.arcs
