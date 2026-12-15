import RibbonProbes

/-!
# A 112-probe mask on 464 chronological record bits

The 19 target marks are tested directly. There are also 11 initial and
two terminal dark probes. The four full A gaps cost eight dark probes
each; the four full B gaps cost twelve dark probes each.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

def extra (i : Nat) : Bool :=
  decide ((i≤41 ∧ i%4=1) ∨ i=440 ∨ i=460 ∨
    (i<416 ∧ (i%104=24 ∨ (44≤i%104 ∧ i%104≤68 ∧ i%4=0))) ∨
    (47≤i ∧ i<463 ∧ ((i-47)%104=20 ∨
      (40≤(i-47)%104 ∧ (i-47)%104≤72 ∧ i%4=3) ∨
      (i-47)%104=94 ∨ (i-47)%104=98)))

def ask (i : Nat) : Bool := pulse i || extra i

def probes := (List.range 464).filter ask

set_option maxRecDepth 8192 in
theorem count : probes.length=112 ∧ (probes.filter pulse).length=19 := by decide +kernel

def Match (f : Nat → Prop) : Prop :=
  ∀ i<464, ask i=true → (f i ↔ beat i)

variable {f : Nat → Prop} {k i : Nat}

theorem Match.mark (h : Match f) (hi : i<464) (hp : beat i) : f i := by
  exact (h i hi (by simp only [ask,pulse,Bool.or_eq_true,decide_eq_true_eq]; exact .inl hp)).mpr hp

theorem Match.dark (h : Match f) (hi : i<464) (hv : extra i=true) (hn : ¬beat i) : ¬f i :=
  fun hf => hn ((h i hi (by simp [ask,hv])).mp hf)

theorem Match.aPair (h : Match f) (g : Grammar f) (hk : k≤4) :
    Hop f (104*k) (104*k+14) :=
  little g (h.mark (by omega) (by unfold beat;omega))
    (h.mark (by omega) (by unfold beat;omega)) (by omega) (by omega) (by omega)

theorem Match.bPair (h : Match f) (g : Grammar f) (hk : k<4) :
    Hop f (47+104*k) (57+104*k) :=
  little g (h.mark (by omega) (by unfold beat;omega))
    (h.mark (by omega) (by unfold beat;omega)) (by omega) (by omega) (by omega)

theorem Match.aGap (h : Match f) (g : Grammar f) (hk : k<4) :
    Hop f (104*k+14) (104*(k+1)) := by
  apply longA g (h.aPair g (by omega)) (h.aPair g (by omega))
    (by omega) (by omega) (by omega)
  intro i hc
  unfold cand at hc
  apply h.dark (by omega) _ (by unfold beat;omega)
  rw [extra,decide_eq_true_eq]
  exact .inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))

theorem Match.bGap (h : Match f) (g : Grammar f) (hk : k<4) :
    Hop f (57+104*k) (47+104*(k+1)) := by
  apply longB g (h.bPair g hk)
    (h.mark (by omega) (by unfold beat;omega)) (by omega) (by omega)
  · intro i hc
    unfold cand at hc
    apply h.dark (by omega) _ (by unfold beat;omega)
    rw [extra,decide_eq_true_eq]
    exact .inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))
  · apply h.dark (by omega) _ (by unfold beat;omega)
    rw [extra,decide_eq_true_eq]
    exact .inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))
  · apply h.dark (by omega) _ (by unfold beat;omega)
    rw [extra,decide_eq_true_eq]
    exact .inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.count
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Match.aPair
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Match.bPair
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Match.aGap
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Match.bGap
