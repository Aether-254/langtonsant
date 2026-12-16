import RibbonPadding

/-!
# Arbitrarily late fourfold ambiguity, even from empty initial boards
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

private theorem aligned_pulse (K : Nat) :
    ∃ U≥K, ∀ b d, PulseFrom blank 0 b 0 d U := by
  obtain ⟨N,_,hn⟩ := standard_phase blank_standard 0 0 0 0
  let U := 12080+104*(N+K+1)
  refine ⟨U,by unfold U;omega,?_⟩
  intro b d i
  have he := pad_inactive blank_standard.1 (t:=U+i) (by unfold U;omega) 0 b 0 d 0 0
  rw [he,hn _ (by unfold U;omega)]
  unfold standardPulse U
  omega

/-- At a common, arbitrarily late origin the full record tape, the positive
168 probes, the 96 compact probes with their prescribed alignment, and the
absolute portal frame all agree. All four portal headings are possible.
The initial envelope and absolute starting pose may differ. -/
theorem four_headings (K : Nat) :
    ∃ t≥K, ∃ (f : Survey) (w : Nat → Bool), f.square ∧
      Probe.bare (fun i => w (t+i))=true ∧
      Probe.checkEnd (fun i => w (t+1874+i))=true ∧
      ∀ q, WitnessAt (t+2291) f w q := by
  obtain ⟨U,hU,hu⟩ := aligned_pulse K
  let t := U+92
  obtain ⟨b,d,hb,hd,hf⟩ := pad_square blank (t+2291)
  have hp := Probe.bare_accepts (hu b d)
  refine ⟨t,by unfold t;omega,survey blank 0 b 0 d (t+2291),record blank 0 b 0 d,
    hf,hp,(Probe.bare_iff.mp hp).2,?_⟩
  have hw : WitnessAt (t+2291) (survey blank 0 b 0 d (t+2291)) (record blank 0 b 0 d)
      (run blank (t+2291)).dir :=
    ⟨blank,0,b,0,d,fun _ => rfl,⟨Int.le_refl _,hb,Int.le_refl _,hd⟩,rfl,rfl,rfl⟩
  exact hw.all hf

/-- The initial black set is empty and the head is enclosed, so these
witnesses in particular satisfy the black-ink guard of the forecasts. -/
theorem WitnessAt.extract {T : Nat} {f : Survey} {w : Nat → Bool} {q : Direction}
    (h : WitnessAt T f w q) :
    ∃ (s : State) (a b c d : Int), InkRectangle s a b c d ∧
      record s a b c d=w ∧ survey s a b c d T=f ∧ (run s T).dir=q := by
  obtain ⟨s,a,b,c,d,hb,_,hh⟩ := h
  refine ⟨s,a,b,c,d,?_,hh⟩
  intro p hp
  rw [hb] at hp
  contradiction

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.four_headings
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.WitnessAt.extract
