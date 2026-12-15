import RibbonRawSide

/-!
# Every missing tick is determined after the first competing edge

The transverse axis cannot grow at the opposite side up to the first
new transverse mark. After that, both observed axes are aligned with
their copies in a sufficiently late translated period.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw
variable {s : State} {a b c d : Int} {t n i : Nat} {q : Direction}

private theorem y (s : State) (i : Nat) :
    (run (rotateState .east s) i).pos.1=(run s i).pos.2 := by rw [rotate_run];rfl

theorem fronts (hw : Broad s a b c d t) (ht : t≤n) (r : Direction) :
    37≤front s a b c d r n + front s a b c d (Entry.opposite r) n := by
  have hx := Nat.le_trans hw.2.1 (width_mono s a b ht)
  have hy := Nat.le_trans hw.2.2 (width_mono (rotateState .east s) c d ht)
  simp only [width,eastEnd,westEnd,y] at hx hy
  cases r <;> simp only [front,Entry.opposite,along] <;> omega

private theorem transverse {r : Direction} (he : q.horizontal≠r.horizontal) :
    q=r.left ∨ q=Entry.opposite r.left := by
  cases q <;> cases r <;> first | exact .inl rfl | exact .inr rfl | exact False.elim (he rfl)

private theorem neg (p : Point) (q : Direction) : along (Entry.opposite q) p= -along q p := by
  cases q <;> simp [along,Entry.opposite]

private theorem no_side (ht : 37≤front s a b c d q n + front s a b c d (Entry.opposite q) n)
    (hq : q=(run s n).dir.left) (hf : front s a b c d q n=along q (run s n).pos+5)
    (hh : Hits (view (run s n)) .north 5 47) (hi : i<46) (hp : i%2=0) :
    record s a b c d (n+i)=false := by
  apply Bool.eq_false_iff.mpr
  intro hm
  obtain ⟨r,hr⟩ := mark.mp hm
  have hv := Int.lt_of_le_of_lt
    (front_mono s a b c d r (Nat.le_add_right n i)) hr
  have hz : r.horizontal≠(run s n).dir.horizontal := by
    rw [←grows hr,Nat.add_assoc,run_add,axis,ite_eq_right (by omega)]
    cases (run s n).dir.horizontal <;> decide
  have ht : r=q ∨ r=Entry.opposite q := by rw [hq];exact transverse hz
  rcases ht with rfl|h
  · have hr := hh.1 (i+1) (by omega)
    have he : rotateDir (eastward (run s n).dir) r=.north := by
      rw [hq]
      cases (run s n).dir <;> rfl
    rw [←he,view_step,←run_add,←Nat.add_assoc] at hr
    omega
  rw [h,neg] at hv
  have ht := travel q (run s n) (i+1)
  rw [←run_add,←Nat.add_assoc] at ht
  have hu : stride q (run s n).dir (i+1)≤23 := by unfold stride;split <;> omega
  unfold Reach at ht
  omega

theorem EndPanel.odd (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) (hi : i<46) (hp : i%2=0) :
    record s a b c d (t+417+i)=false :=
  no_side (fronts hw (by omega) _) rfl (h.side proof hs hw)
    (h.portal proof hs hw).first_north hi hp


theorem EndPanel.future (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    ∀ i≥47, record s a b c d (t+i)=true ↔ beat i := by
  obtain ⟨ha,hb⟩ := h.physical proof hs hw
  obtain ⟨N,_,hn⟩ := standard_phase hb a b c d
  have hx := Nat.le_trans hw.2.1 (width_mono s a b (Nat.le_add_right t 416))
  have hy := Nat.le_trans hw.2.2 (width_mono (rotateState .east s) c d (Nat.le_add_right t 416))
  have hm : record s a b c d (t+416)=true ∧ record s a b c d (t+416+104*N)=true := by
    exact ⟨(h.base 416 (by decide)).mpr (by unfold beat;omega),
      (hn _ (by omega)).mpr (by unfold standardPulse;omega)⟩
  intro i hi
  by_cases hh : i≤416
  · exact h.base i (by rw [panelBase,decide_eq_true_eq];omega)
  by_cases hu : i%2=1 ∧ i≤463
  · by_cases hj : i=463
    · subst i
      rw [h.landmark proof hs hw]
      constructor
      · intro;unfold beat;decide
      intro;rfl
    have hm := h.odd proof hs hw (i:=i-417) (by omega) (by omega)
    rw [show t+417+(i-417)=t+i by omega] at hm
    rw [hm];constructor
    · intro h';exact False.elim (Bool.false_ne_true h')
    intro h';unfold beat at h';omega
  have he : record s a b c d (t+i)=record s a b c d (t+i+104*N) := by
    by_cases hu : i%2=0
    · exact aligned_one ha (by decide) (by omega) (by omega) (by omega) (by omega)
        hm (by omega) (by omega)
    apply aligned_records (t:=t+416) (u:=47) ha (by decide) (by omega)
      (by omega) (by omega) (by omega) (by decide) hm _ (by omega)
    rw [show t+416+47=t+463 by omega]
    exact ⟨h.landmark proof hs hw,
      (hn _ (by omega)).mpr (by unfold standardPulse;omega)⟩
  rw [he,hn _ (by omega),standardPulse,beat]
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.fronts
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.odd
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.future
