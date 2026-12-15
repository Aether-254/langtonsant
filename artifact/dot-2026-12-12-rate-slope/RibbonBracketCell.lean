import RibbonCharges

/-!
# Repair in the two interleaved parity bands

Only the two bracketing marks and same-parity intervening cells
matter for a possible error. The two bands have different ends;
their inverse images under tap fit the same index interval.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Charges

variable {i j l r : Nat} {f : Nat → Prop}
theorem forces (h : Bracket i l r) (hc : ParityCheck f)
    (hh : ∀ j<611, j≠i → j%2=i%2 → l≤j → j≤r → (f j ↔ beat (14+j))) : f i ↔ beat (14+i) := by
  obtain ⟨hl,hr,hu,hd₁,hd₂,hw,hx,hy,ha,hb,⟨hp,hq⟩,hn⟩ := h
  have h₁ := (hh l (by omega) (by omega) hx (by omega) (by omega)).mpr ha
  have h₂ := (hh r hu (by omega) hy.symm (by omega) (by omega)).mpr hb
  have h₃ (j : Nat) (hj : l<j) (hk : j<r) (he : j%2=i%2) (hd : j≠i) :
      ¬f j := fun hm => hn j hj hk he hd ((hh j (by omega) hd he (by omega) (by omega)).mp hm)
  constructor
  · intro hi
    have h₄ := hc l i hl (by omega) hx h₁ hi
      (fun j hj hk he => h₃ j hj (by omega) (he.trans hx) (by omega))
    have h₅ := hc i r hr (by omega) hy hi h₂
      (fun j hj hk he => h₃ j (by omega) hk he (by omega))
    apply Classical.byContradiction
    intro he
    have := hq he
    omega
  intro hi
  apply Classical.byContradiction
  intro he
  have h₄ := hc l r (by omega) hw (hx.trans hy) h₁ h₂ (by
    intro j hj hk hq'
    by_cases hd : j=i
    · exact hd.symm ▸ he
    exact h₃ j hj hk (hq'.trans hx) hd)
  have := hp hi
  omega


def inside (i : Nat) : Prop :=
    (i%2=0 ∧ 90<i ∧ i<520) ∨ (i%2=1 ∧ 43<i ∧ i<553)

theorem covered (h : Bracket i l r) (hi : inside i)
    (hj : j%2=i%2) (hl : l≤j) (hr : j≤r) : ∃ k<520, tap k=j := by
  have h₁ := h.lower
  have h₂ := h.upper
  rcases hi with ⟨he,ha,hb⟩|⟨he,ha,hb⟩
  · have h₃ : 90≤l := by
      apply Nat.le_of_not_lt
      intro hn
      exact h.clear 90 hn (by omega) (by omega) (by omega) (by unfold beat;omega)
    have h₄ : r≤520 := by
      apply Nat.le_of_not_lt
      intro hn
      exact h.clear 520 (by omega) hn (by omega) (by omega) (by unfold beat;omega)
    refine ⟨j-2,by omega,?_⟩
    unfold tap;split <;> omega
  have h₃ : 43≤l := by
    apply Nat.le_of_not_lt
    intro hn
    exact h.clear 43 hn (by omega) (by omega) (by omega) (by unfold beat;omega)
  have h₄ : r≤553 := by
    apply Nat.le_of_not_lt
    intro hn
    exact h.clear 553 (by omega) hn (by omega) (by omega) (by unfold beat;omega)
  refine ⟨j-34,by omega,?_⟩
  unfold tap;split <;> omega

variable {s : State} {a b c d : Int} {t : Nat}

theorem correct (hs : InkRectangle s a b c d) (hw : WideAt s a b c d t)
    (he : spent s a b c d t 520≤1) (h₀ : 90≤i) (hi : inside i) :
    record s a b c d (t+i)=true ↔ beat (14+i) := by
  obtain ⟨l,r,hb⟩ := neighbors i h₀ (by unfold inside at hi;omega)
  apply Classical.byContradiction
  intro bad
  have hl := hb.lower
  have hr := hb.upper
  have hm := misses_iff.mpr ⟨covered hb hi rfl (by omega) (by omega),bad⟩
  apply bad
  apply forces hb (hw.check hs)
  intro j _ hn hp hu hv
  apply Classical.byContradiction
  intro bad'
  exact hn (unique he (misses_iff.mpr ⟨covered hb hi hp hu hv,bad'⟩) hm)

end LangtonsAnt.FinitePassage.Span.Ribbon.Charges

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.forces
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.covered
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.correct
