import RibbonRawGaps

/-!
# Ninety-six fixed queries including two late dark bits

All seventeen positive marks in the base panel are tested directly.
The local grammar fills the gaps. The last two probes concern offsets
outside the base and are not used in the grammar argument.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

def compact : List Nat :=
  ((List.range 417).filter fun i => panelBase i && patch i) ++ [426,451]

def checkEnd (w : Nat → Bool) := compact.all (fun i => w i == pulse i)

set_option maxRecDepth 8192 in
theorem compact_count : compact.length=96 ∧ (compact.filter pulse).length=17 := by
  decide +kernel

variable {i t : Nat} {s : State} {a b c d : Int} {f : Nat → Prop}

theorem compact_mem : i∈compact ↔ panelBase i=true ∧ patch i=true ∨ i=426 ∨ i=451 := by
  simp only [compact,List.mem_append,List.mem_filter,List.mem_range,Bool.and_eq_true,
    List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (⟨_,h⟩|h)
    · exact .inl h
    exact .inr h
  rintro (⟨h,p⟩|h)
  · exact .inl ⟨by rw [panelBase,decide_eq_true_eq] at h;omega,h,p⟩
  exact .inr h

theorem compact_bound (h : i∈compact) : i<452 := by
  rw [compact_mem,panelBase,decide_eq_true_eq] at h;omega

theorem Patch.even (h : Patch f) (g : Grammar f) (hi : i≤416) (hp : i%2=0)
    (hn : ¬beat i) : ¬f i := by
  unfold beat at hn
  by_cases h₁ : i<104*(i/104)+14
  · exact (h.aPair g (k:=i/104) (by omega)).clear i (by omega) h₁ (by omega)
  by_cases h₂ : 326<i
  · exact (h.lastA g).clear i h₂ (by omega) (by omega)
  exact (h.aGap g (k:=i/104) (by omega)).clear i (by omega) (by omega) (by omega)

theorem Patch.odd (h : Patch f) (g : Grammar f) (hl : 47≤i) (hi : i≤416) (hp : i%2=1)
    (hn : ¬beat i) : ¬f i := by
  by_cases h₂ : 369<i
  · exact h.lastB g h₂ (by omega) hp
  unfold beat at hn
  by_cases h₁ : i<57+104*((i-47)/104)
  · exact (h.bPair g (k:=(i-47)/104) (by omega)).clear i (by omega) h₁ (by omega)
  exact (h.bGap g (k:=(i-47)/104) (by omega)).clear i (by omega) (by omega) (by omega)

theorem Patch.decode (h : Patch f) (g : Grammar f) :
    ∀ i, panelBase i=true → (f i ↔ beat i) := by
  intro i hi
  refine ⟨fun hf => ?_, h.mark hi⟩
  rw [panelBase,decide_eq_true_eq] at hi
  by_cases hn : beat i
  · exact hn
  by_cases hp : i%2=0
  · exact (h.even g hi.1 hp hn hf).elim
  exact (h.odd g (by omega) hi.1 (by omega) hn hf).elim

theorem checkEnd_spec :
    checkEnd (bits s a b c d t)=true ↔
      Patch (recorded s a b c d t) ∧ record s a b c d (t+426)=false ∧
        record s a b c d (t+451)=false := by
  rw [checkEnd,List.all_eq_true]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i hi ha
      have he := h i (compact_mem.mpr (.inl ⟨hi,ha⟩))
      rw [beq_iff_eq,Bool.eq_iff_iff,pulse,decide_eq_true_eq] at he
      exact he
    · exact beq_iff_eq.mp (h 426 (compact_mem.mpr (.inr (.inl rfl))))
    exact beq_iff_eq.mp (h 451 (compact_mem.mpr (.inr (.inr rfl))))
  rintro ⟨h,ht,hu⟩ i hi
  rw [beq_iff_eq]
  rcases compact_mem.mp hi with ⟨ha,hb⟩|rfl|rfl
  · rw [Bool.eq_iff_iff,pulse,decide_eq_true_eq]
    exact h i ha hb
  · exact ht
  exact hu

theorem recover_end (hs : InkRectangle s a b c d) (hw : Ready s a b c d t) :
    checkEnd (bits s a b c d t)=true ↔ EndPanel s a b c d t := by
  rw [checkEnd_spec]
  constructor
  · rintro ⟨hp,hh,ht⟩
    exact ⟨hp.decode (grammar hs hw),hh,ht⟩
  intro h
  exact ⟨fun i hi _ => h.base i hi,h.ten,h.thirtyFive⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.compact_count
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.compact_mem
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.compact_bound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Patch.decode
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.checkEnd_spec
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.recover_end
