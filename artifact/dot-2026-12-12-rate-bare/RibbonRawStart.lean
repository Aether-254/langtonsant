import RibbonRawNarrow

/-!
# Recovering each short opening before looking at long gaps

The two positive tests and the first possible successor at gap ten
suffice for the 25-tick Twin window. There are four openings of
each kind.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

variable {s : State} {a b c d : Int} {t u k : Nat} {f : Nat → Prop} {z : Bool}

private theorem initial_pair (g : Grammar (localBits f u)) (h₀ : f u)
    (h₁ : f (u+gap z)) (h₂ : ¬f (u+gap z+10)) :
    ∀ i≤24, f (u+i) ∧ i%2=0 ↔ i=0 ∨ i=gap z := by
  have hg : gap z=10 ∨ gap z=14 := by cases z <;> decide
  have hh : Hop (localBits f u) u (u+gap z) :=
    little g ⟨h₀,by omega,by omega⟩ ⟨h₁,by omega,by omega⟩ (by omega) (by omega) (by omega)
  intro i hi
  constructor
  · rintro ⟨hf,hp⟩
    have hq : localBits f u (u+i) := ⟨hf,by omega,by omega⟩
    by_cases hw : 0<i ∧ i<gap z
    · exact (hh.clear _ (by omega) (by omega) (by omega) hq).elim
    by_cases hr : gap z<i
    · obtain ⟨j,hj,hb⟩ := first_after hh.right hq (by omega) (by omega) (by omega)
      have hz := g.next hh hb (by omega)
      have he : j=u+gap z+10 := by omega
      exact (h₂ (he ▸ hb.right.1)).elim
    omega
  rintro (rfl|rfl)
  · exact ⟨h₀,rfl⟩
  exact ⟨h₁,by omega⟩

theorem Patch.first_tests (h : Patch f) (hk : k<8) :
    let u := clock 0 k
    let n := gap (kind k)
    f u ∧ f (u+n) ∧ ¬f (u+n+10) := by
  simp only [clock,kind,gap,decide_eq_true_eq]
  split
  next he =>
    refine ⟨h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega),
      h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega),
      h.dark (by rw [panelBase,decide_eq_true_eq];omega) ?_ (by unfold beat;omega)⟩
    rw [extra,decide_eq_true_eq]
    exact .inr (.inr (.inr (.inl ⟨by omega,.inl (by omega)⟩)))
  next he =>
    refine ⟨h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega),
      h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega),
      h.dark (by rw [panelBase,decide_eq_true_eq];omega) ?_ (by unfold beat;omega)⟩
    rw [extra,decide_eq_true_eq]
    exact .inr (.inr (.inr (.inr ⟨by omega,by omega,.inl (by omega)⟩)))

theorem Patch.opening (h : Patch (recorded s a b c d t))
    (hi : InkRectangle s a b c d) (hw : Broad s a b c d t) (hk : k<8) :
    Opening s (t+clock 0 k+1) (kind k) := by
  obtain ⟨h₀,h₁,h₂⟩ := h.first_tests hk
  have hp := initial_pair (z:=kind k) (local_grammar hi hw _) h₀ h₁ h₂
  have ht := hw.1
  cases he : arrivalX s (t+clock 0 k) with
  | false =>
    have hm : Twin (rotateState .east s) c d (t+clock 0 k) (kind k) := by
      intro i hi
      rw [←hp i hi,(record_axes s a b c d _).2,Bool.and_eq_true,arrival_shift,he]
      simp only [recorded,Nat.add_assoc]
      simp
    exact Opening.unrotate (r:=.east) (hm.opening
      (Nat.le_trans (by omega : 7≤37) (Nat.le_trans hw.2.2 (width_mono _ _ _ (by omega))))
      (fun p hh => (hi (rotatePoint (inverseRotation .east) p) hh).2) (by omega))
  | true =>
    have hm : Twin s a b (t+clock 0 k) (kind k) := by
      intro i hi
      rw [←hp i hi,(record_axes s a b c d _).1,Bool.and_eq_true,arrival_shift,he]
      simp only [recorded,Nat.add_assoc]
      simp
    exact hm.opening
      (Nat.le_trans (by omega : 7≤37) (Nat.le_trans hw.2.1 (width_mono _ _ _ (by omega))))
      (fun p hh => (hi p hh).1) (by omega)

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Patch.first_tests
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Patch.opening
