import RibbonCardinal

/-!
# Recovering exact growth directions inside each portal cycle
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

variable {s : State} {a b c d : Int} {t T i : Nat}

theorem EndPanel.repeat (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) (k : Nat) :
    EndPanel s a b c d (t+104*k) := by
  cases k with
  | zero => exact h
  | succ k =>
    have he (j : Nat) : record s a b c d (t+104*(k+1)+j)=true ↔ beat j := by
      rw [Nat.add_assoc,h.future proof hs hw _ (by omega)]
      unfold beat;omega
    refine ⟨fun j _ => he j,?_,?_⟩
    · rw [Bool.eq_false_iff,Ne,he];unfold beat;omega
    rw [Bool.eq_false_iff,Ne,he];unfold beat;omega

theorem EndPanel.zero_mark (h : EndPanel s a b c d t) :
    record s a b c d (t+416)=true := (h.base 416 (by decide)).mpr (by unfold beat;omega)

theorem EndPanel.interior (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) (hi : i<103) :
    record s a b c d (t+417+i)=true ↔ i=13 ∨ i=46 ∨ i=56 := by
  rw [Nat.add_assoc,h.future proof hs hw _ (by omega)]
  unfold beat;omega

private theorem no_reverse (q : Direction)
    (hw : 37≤front s a b c d q T + front s a b c d (Entry.opposite q) T)
    (hg : front s a b c d q T≤along q (run s T).pos+5)
    (hi : i≤56) (hh : record s a b c d (T+i)=true)
    (hz : (run s (T+i+1)).dir.horizontal=q.horizontal) :
    (run s (T+i+1)).dir=q := by
  obtain ⟨r,hr⟩ := mark.mp hh
  rw [grows hr] at hz ⊢
  have hd : r=q ∨ r=Entry.opposite q := by
    cases r <;> cases q <;> first | exact .inl rfl | exact .inr rfl | contradiction
  rcases hd with h|h
  · exact h
  rw [h] at hr
  have hn (p : Point) : along (Entry.opposite q) p= -along q p := by
    cases q <;> simp [Entry.opposite,along]
  rw [hn] at hr
  have hm := front_mono s a b c d (Entry.opposite q) (Nat.le_add_right T i)
  have ht := (travel q (run s T) (i+1)).1
  rw [←run_add,←Nat.add_assoc] at ht
  have hl : stride q (run s T).dir (i+1)≤29 := by unfold stride;split <;> omega
  omega

/-- The three interior growths have headings q, q.left, q.left.
Distance 37 and side lag five rule out the opposite fronts. -/
theorem EndPanel.incoming (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t)
    (hi : i<103) (hm : record s a b c d (t+417+i)=true) :
    let q := (run s (t+417)).dir
    (run s (t+417+i+1)).dir=if i=13 then q else q.left := by
  have he := (h.interior proof hs hw hi).mp hm
  have hx : front s a b c d (run s (t+417)).dir (t+417)=
      along (run s (t+417)).dir (run s (t+417)).pos := marked h.zero_mark
  have hy := h.side proof hs hw
  dsimp only at hy ⊢
  split
  · apply no_reverse _ (fronts hw (by omega) _) (by omega) (by omega) hm
    rw [Nat.add_assoc,run_add,axis,ite_eq_left (by omega)]
  apply no_reverse _ (fronts hw (by omega) _) (by omega) (by omega) hm
  rw [Nat.add_assoc,run_add,axis,ite_eq_right (by omega)]
  cases (run s (t+417)).dir <;> rfl

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.repeat
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.zero_mark
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.interior
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.incoming
