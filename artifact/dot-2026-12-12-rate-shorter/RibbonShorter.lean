import RibbonCrossing

/-!
# Eight thin arcs from 464 untagged signal bits

The last ordinary window starts at offset 359. The right-hand
opening for the last arc starts at 416, so its own last observation
is earlier than the one at 463 needed by the ordinary window.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

variable {s : State} {a b c d : Int} {t k : Nat}

theorem Shorter.whole (h : Shorter s a b c d t) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) (hk : k<8) :
    Window s (clock (t+1) k) (kind k) := by
  apply h.window hs hw
  unfold clock
  split <;> omega

theorem Shorter.bridge (h : Shorter s a b c d t) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) (hk : k<7) :
    Bridge s (clock (t+1) k) (kind k) := by
  refine ⟨h.whole hs hw (by omega),?_⟩
  rw [←kind_step,←clock_step]
  exact h.whole hs hw (by omega)

theorem Shorter.first (h : Shorter s a b c d t) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) : Arc s (clock (t+1) 0) true := by
  have ha : Bridge s (clock (t+1) 0) true := h.bridge hs hw (by decide)
  refine ⟨ha,ha.first_depth,?_⟩
  rw [←ha.next_depth]
  exact ha.second_depth

theorem Shorter.thin (h : Shorter s a b c d t) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) : ∀ k<8, ThinArc s (clock (t+1) k) (kind k) := by
  intro k hk
  have hc : Crossing s (clock (t+1) k) (kind k) := by
    refine ⟨h.whole hs hw hk,?_⟩
    rw [←kind_step,←clock_step]
    apply h.opening hs hw
    unfold clock
    split <;> omega
  refine ⟨hc,?_⟩
  cases he : kind k
  · rw [he] at hc
    exact hc.end_depth
  have hl : k<7 := by unfold kind at he;rw [decide_eq_true_eq] at he;omega
  have ha := h.bridge hs hw hl
  rw [he] at ha
  rw [←ha.next_depth]
  exact ha.second_depth

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Shorter.whole
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Shorter.bridge
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Shorter.first
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Shorter.thin
