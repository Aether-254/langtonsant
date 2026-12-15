import RibbonRawFuture

/-!
# Sparse tests before the unobserved end of the period

The last A gap cannot use its usual right-hand short pair.
Test three additional offsets, 384, 406, 410. The last B gap
needs no right-hand information because it is truncated at 415.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

variable {f : Nat → Prop} {i k l r u : Nat}

theorem lastLong (g : Grammar f) (ha : Hop f u l) (hr : f r)
    (he : l-u=14) (hh : r-l=90)
    (hn : ∀ i, cand l i 58 → ¬ f i)
    (h₆ : ¬ f (r-6)) (h₁₀ : ¬ f (r-10)) : Hop f l r := by
  refine ⟨by omega,by omega,by omega,ha.right,hr,?_⟩
  intro i h₁ h₂ hp hi
  obtain ⟨x,y,z,hx,hy,hz,hxy⟩ :=
    packet g ha.right hr (by omega) (by omega) (by omega) hi h₁ h₂ hp
  have hs := g.shape hx
  have ht := g.next ha hx (by omega)
  have hl : 62≤x-l := by
    by_cases h : x-l≤58
    · exact (hn x ⟨ht,hs.2,h⟩ hx.right).elim
    omega
  have hz' : 14≤r-z := by
    have h := g.shape hz
    have hw : z≠r-6 := fun h => h₆ (h ▸ hz.left)
    have hu : z≠r-10 := fun h => h₁₀ (h ▸ hz.left)
    omega
  have hy' := g.shape hy
  have hu := g.next hy hz (by omega)
  omega


def patch (i : Nat) := ask i || decide (i=384 ∨ i=406 ∨ i=410)

def Patch (f : Nat → Prop) : Prop :=
  ∀ i, panelBase i=true → patch i=true → (f i ↔ beat i)

theorem Patch.mark (h : Patch f) (hi : panelBase i=true) (hp : beat i) : f i := by
  exact (h i hi (by simp only [patch,ask,pulse,Bool.or_eq_true,decide_eq_true_eq]
                    exact .inl (.inl hp))).mpr hp

theorem Patch.dark (h : Patch f) (hi : panelBase i=true) (hv : extra i=true) (hn : ¬beat i) :
    ¬f i := fun hf => hn ((h i hi (by simp [patch,ask,hv])).mp hf)

theorem Patch.aPair (h : Patch f) (g : Grammar f) (hk : k<4) :
    Hop f (104*k) (104*k+14) :=
  little g (h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega))
    (h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega)) (by omega) (by omega) (by omega)

theorem Patch.bPair (h : Patch f) (g : Grammar f) (hk : k<4) :
    Hop f (47+104*k) (57+104*k) :=
  little g (h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega))
    (h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega)) (by omega) (by omega) (by omega)

theorem Patch.aGap (h : Patch f) (g : Grammar f) (hk : k<3) :
    Hop f (104*k+14) (104*(k+1)) := by
  apply longA g (h.aPair g (by omega)) (h.aPair g (by omega))
    (by omega) (by omega) (by omega)
  intro i hc
  unfold cand at hc
  apply h.dark (by rw [panelBase,decide_eq_true_eq];omega) _ (by unfold beat;omega)
  rw [extra,decide_eq_true_eq]
  exact .inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))

theorem Patch.bGap (h : Patch f) (g : Grammar f) (hk : k<3) :
    Hop f (57+104*k) (47+104*(k+1)) := by
  apply longB g (h.bPair g (by omega))
    (h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega)) (by omega) (by omega)
  · intro i hc
    unfold cand at hc
    apply h.dark (by rw [panelBase,decide_eq_true_eq];omega) _ (by unfold beat;omega)
    rw [extra,decide_eq_true_eq]
    exact .inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))
  · apply h.dark (by rw [panelBase,decide_eq_true_eq];omega) _ (by unfold beat;omega)
    rw [extra,decide_eq_true_eq]
    exact .inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))
  · apply h.dark (by rw [panelBase,decide_eq_true_eq];omega) _ (by unfold beat;omega)
    rw [extra,decide_eq_true_eq]
    exact .inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))


theorem Patch.lastA (h : Patch f) (g : Grammar f) : Hop f 326 416 := by
  apply lastLong g (h.aPair g (k:=3) (by decide))
    (h.mark (by decide) (by unfold beat;decide)) (by decide) (by decide)
  · intro i hc
    unfold cand at hc
    by_cases h' : i=384
    · subst i
      exact fun hf => (by unfold beat;decide : ¬beat 384) ((h 384 (by decide) (by decide)).mp hf)
    apply h.dark (by rw [panelBase,decide_eq_true_eq];omega) _ (by unfold beat;omega)
    rw [extra,decide_eq_true_eq]
    exact .inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))
  · exact fun hf => (by unfold beat;decide : ¬beat 410) ((h 410 (by decide) (by decide)).mp hf)
  exact fun hf => (by unfold beat;decide : ¬beat 406) ((h 406 (by decide) (by decide)).mp hf)

theorem Patch.lastB (h : Patch f) (g : Grammar f) (hl : 369<i) (hi : i≤415) (hp : i%2=1) :
    ¬f i := by
  intro hh
  have ha : Hop f 359 369 := h.bPair g (k:=3) (by decide)
  obtain ⟨j,hj,hb⟩ := first_after ha.right hh (by omega) hl (by omega)
  have := g.shape hb
  have hz := g.next ha hb (by decide)
  apply h.dark (i:=j) (by rw [panelBase,decide_eq_true_eq];omega) _ (by unfold beat;omega) hb.right
  rw [extra,decide_eq_true_eq]
  exact .inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.lastLong
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Patch.aGap
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Patch.bGap
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Patch.lastA
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Patch.lastB
