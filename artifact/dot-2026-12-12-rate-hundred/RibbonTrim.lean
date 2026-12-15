import RibbonScreen

/-!
# Staggered panels

A starts 0 and B starts 47; their last required observations are
at offsets 440 and 463 respectively. Trimming each parity separately
keeps the local grammar and eliminates twelve dark probes. This is
a different target from testing all 464 bits.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

def keep (i : Nat) :=
  decide ((i%2=0 ∧ i≤440) ∨ (i%2=1 ∧ 47≤i ∧ i≤463))

def inside (f : Nat → Prop) (i : Nat) : Prop := f i ∧ keep i=true

def panel (f : Nat → Prop) : Prop := ∀ i, keep i=true → (f i ↔ beat i)

def hundred : List Nat := probes.filter keep

def scan (w : Nat → Bool) := hundred.all (fun i => w i == pulse i)

variable {f : Nat → Prop} {l r i : Nat}

theorem keep_range (h : keep i=true) : i<464 := by
  rw [keep,decide_eq_true_eq] at h;omega

theorem keep_mark (hi : i<464) (h : beat i) : keep i=true := by
  rw [keep,decide_eq_true_eq]
  unfold beat at h
  omega

theorem kept : hundred.length=100 ∧ (hundred.filter pulse).length=19 := by
  set_option maxRecDepth 8192 in decide +kernel

theorem Hop.enlarge (h : Hop (inside f) l r) : Hop f l r := by
  refine ⟨h.lt,h.span,h.parity,h.left.1,h.right.1,?_⟩
  intro j hl hr hp hf
  have hk := h.left.2
  have hv := h.right.2
  have he := h.parity
  apply h.clear j hl hr hp
  refine ⟨hf,?_⟩
  simp only [keep,decide_eq_true_eq] at hk hv ⊢
  omega

theorem Grammar.trim (g : Grammar f) : Grammar (inside f) :=
  ⟨fun h => g.shape h.enlarge,fun a b => g.next a.enlarge b.enlarge,
    fun a b c => g.triple a.enlarge b.enlarge c.enlarge⟩

theorem recover_inside {w : Nat → Bool} (g : Grammar (fun i => w i=true)) :
    scan w=true ↔ panel (fun i => w i=true) := by
  rw [scan,List.all_eq_true]
  constructor
  · intro h
    have hm : Match (inside (fun i => w i=true)) := by
      intro i hi ha
      change (w i=true ∧ keep i=true) ↔ beat i
      by_cases hk : keep i=true
      · have he := h i (List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hi,ha⟩,hk⟩)
        rw [beq_iff_eq,Bool.eq_iff_iff,pulse,decide_eq_true_eq] at he
        exact ⟨fun hh => he.mp hh.1,fun hh => ⟨he.mpr hh,hk⟩⟩
      exact ⟨fun hh => (hk hh.2).elim,fun hh => (hk (keep_mark hi hh)).elim⟩
    intro i hk
    have hh := hm.decode g.trim i (keep_range hk)
    exact ⟨fun hi => hh.mp ⟨hi,hk⟩,fun hi => (hh.mpr hi).1⟩
  intro h i hi
  rw [beq_iff_eq,Bool.eq_iff_iff,pulse,decide_eq_true_eq]
  exact h i (List.mem_filter.mp hi).2

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.kept
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Grammar.trim
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.recover_inside
