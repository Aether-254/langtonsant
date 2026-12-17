import FitPeak

/-!
# Exactly one kind of conflicting baseline pair
-/
namespace LangtonsAnt.FinitePassage.Span.History.Fit

variable {s : State} {z p : Box} {off on : List Nat} {i j : Nat}

/-- The positive observation j must precede or equal the negative
observation i on their common outward side to form a conflict. -/
def Clash (s : State) (z : Box) (i j : Nat) : Prop :=
  bit s z i=true ∧ bit s z j=true ∧ side s i=side s j ∧ j≤i

def Meets (s : State) (p : Box) (off on : List Nat) : Prop :=
  (∀ i ∈ off, bit s p i=false) ∧ ∀ j ∈ on, bit s p j=true

theorem peak_lt (s : State) (z : Box) (off : List Nat) (j : Nat)
    (hj : bit s z j=true) :
    peak s z (side s j) off<entry s j ↔
      ∀ i ∈ off, ¬Clash s z i j := by
  rw [show peak s z (side s j) off<entry s j ↔
    peak s z (side s j) off≤entry s j-1 by omega,peak_le]
  constructor
  · rintro ⟨h,g⟩
    rintro i hi ⟨hb,_,he,hle⟩
    have hh := g i hi hb he
    exact Nat.not_lt_of_ge hle ((ordered hb hj he).mp (by omega))
  intro h
  have hl := covers_iff.mp (expands s z j) (side s j)
  have hu := (mark s z j).mp hj
  refine ⟨by omega,fun i hi hb he => ?_⟩
  have g : i<j := Nat.lt_of_not_ge (fun h₁ => h i hi ⟨hb,hj,he,h₁⟩)
  have hh := (ordered hb hj he).mpr g
  omega

theorem pad_mark (s : State) (z : Box) (off : List Nat) (j : Nat) :
    bit s (pad s z off) j=true ↔
      bit s z j=true ∧ ∀ i ∈ off, ¬Clash s z i j := by
  rw [keep s (padded s z off).1,wall_pad]
  exact ⟨fun h => ⟨h.1,(peak_lt s z off j h.1).mp h.2⟩,
    fun h => ⟨h.1,(peak_lt s z off j h.1).mpr h.2⟩⟩

theorem pair (h : Clash s z i j) (hp : Covers p z) (hi : bit s p i=false) :
    bit s p j=false := by
  have h₁ : Covers p (pad s z [i]) :=
    pad_iff.mpr ⟨hp,by simpa only [List.forall_mem_singleton] using hi⟩
  apply untouched h₁
  rw [←Bool.not_eq_true,pad_mark]
  exact fun g => g.2 i (.head _) h

end LangtonsAnt.FinitePassage.Span.History.Fit

#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.peak_lt
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.pad_mark
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.pair
