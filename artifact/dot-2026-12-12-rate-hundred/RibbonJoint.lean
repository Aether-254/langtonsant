import RibbonStagger

/-!
# Passing staggered arcs through the same route certificate

The search body and the terminal phase do not change. In particular
the first record of the other axis is still required at offset 47.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Paint

variable {s : State} {a b c d : Int} {t k : Nat}

theorem Stagger.bridge (h : Stagger s a b c d t) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) (hk : k<7) :
    Bridge s (clock (t+1) k) (kind k) := by
  refine ⟨h.window hs hw (by omega),?_⟩
  rw [←kind_step,←clock_step]
  exact h.window hs hw (by omega)

theorem Stagger.thin (h : Stagger s a b c d t) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) : ∀ k<8, ThinArc s (clock (t+1) k) (kind k) := by
  intro k hk
  have hc : Crossing s (clock (t+1) k) (kind k) := by
    refine ⟨h.window hs hw hk,?_⟩
    rw [←kind_step,←clock_step]
    exact h.opening hs hw (by omega)
  refine ⟨hc,?_⟩
  cases he : kind k
  · rw [he] at hc
    exact hc.end_depth
  have hl : k<7 := by unfold kind at he;rw [decide_eq_true_eq] at he;omega
  have ha := h.bridge hs hw hl
  rw [he] at ha
  rw [←ha.next_depth]
  exact ha.second_depth

theorem Stagger.portal (h : Stagger s a b c d t) (proof : Routes)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    Portal (view (run s (t+417))) := by
  have ha : Bridge s (clock (t+1) 0) true := h.bridge hs hw (by decide)
  have hd := start (show Arc s (clock (t+1) 0) true from
    ⟨ha,ha.first_depth,by rw [←ha.next_depth];exact ha.second_depth⟩)
  have hh := h.thin hs hw
  have hb := thin_blank (hh 7 (by decide))
  rw [show clock (t+1) 7+duration (kind 7)=t+417 by simp [clock,kind,duration],
    show (!kind 7)=true by decide] at hb
  apply last_portal hb
  intro i hi
  cases he : (chart s (clock (t+1) 0) true).positive
  · exact proof.1.thin_reads hh (k:=0) rfl rfl he hd i (by omega)
  exact proof.2.thin_reads hh (k:=0) rfl rfl he hd i (by omega)

theorem Stagger.physical (h : Stagger s a b c d t) (proof : Routes)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    let v := drift (run s (t+417)).dir
    HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v := by
  obtain ⟨ha,hb⟩ := (h.portal proof hs hw).physical
  refine ⟨?_,hb.of_run⟩
  intro n hn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hh := ha r (Nat.zero_le _)
  rw [←run_add,←run_add,Nat.add_assoc (t+417) r 104 |>.symm] at hh
  exact hh

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Stagger.bridge
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Stagger.thin
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Stagger.portal
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Stagger.physical
