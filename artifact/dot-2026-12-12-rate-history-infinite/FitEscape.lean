import FitUniform
import RecordSignal

/-!
# Why finite feasibility alone cannot determine a global observer
-/
namespace LangtonsAnt.FinitePassage.Span.History.Fit

variable {s : State} {z p : Box} {off on : Nat → Bool} {m n : Nat}

theorem restrict (h : m≤n) (e : Meets s p (ask off n) (ask on n)) :
    Meets s p (ask off m) (ask on m) := by
  have narrow (f : Nat → Bool) (i : Nat) (hi : i ∈ ask f m) : i ∈ ask f n :=
    ask_mem.mpr ⟨Nat.lt_of_lt_of_le (ask_mem.mp hi).1 h,(ask_mem.mp hi).2⟩
  exact ⟨fun i hi => e.1 i (narrow _ _ hi),fun j hj => e.2 j (narrow _ _ hj)⟩

theorem runaway (h : ¬Global s z off on) (M : Nat) :
    ∃ m, ∀ n≥m, ∀ p, Covers p z → Meets s p (ask off n) (ask on n) → M<gap p z := by
  have h₁ : ¬(∀ m, ∃ p, Covers p z ∧ gap p z≤M ∧
      Meets s p (ask off m) (ask on m)) := by
    intro e
    obtain ⟨p,hp,_,hg⟩ := uniform.mpr e
    exact h ⟨p,hp,hg⟩
  obtain ⟨m,hm⟩ := Classical.not_forall.mp h₁
  exact ⟨m,fun n hn p hp he => Nat.lt_of_not_ge
    (fun g => hm ⟨p,hp,g,restrict hn he⟩)⟩

theorem zeroes (s : State) (z : Box) :
    Local s z (fun _ => true) (fun _ => false) ∧
    ¬Global s z (fun _ => true) (fun _ => false) := by
  constructor
  · apply local_iff.mpr
    intro j hj;contradiction
  rintro ⟨p,_,h,_⟩
  obtain ⟨t,_,ht⟩ := later_record s p.a p.b p.c p.d 0
  exact Bool.false_ne_true ((h t rfl).symm.trans ht)

theorem zeroes_finite (f : FiniteState) :
    (∀ n, check f (List.range n) []=true) ∧
    ¬∃ p, Legit f.toState p ∧ ∀ i, bit f.toState p i=false := by
  have h := zeroes f.toState (Grid.base f.pos f.black)
  refine ⟨fun n => ?_,?_⟩
  · apply criterion.mpr
    intro j hj
    simp at hj
  rintro ⟨p,hp,he⟩
  exact h.2 ((global_legit (Grid.least_finite f)).mpr
    ⟨p,hp,(fun i _ => he i),fun _ g => by contradiction⟩)

end LangtonsAnt.FinitePassage.Span.History.Fit

#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.restrict
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.runaway
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.zeroes
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.zeroes_finite
