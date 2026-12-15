import WickerVerdict
import WickerSize

/-!
# Explicit production charge, unrestricted boards and finite mark budgets

All tests concern prefixes only. The budget is permitted to grow
with the word length; no fixed-budget conclusion follows here.
-/
namespace LangtonsAnt.Pigment.Wicker
set_option maxHeartbeats 500000
variable {α : Type} {g : Grammar α} {w : List Bool} {n c : Nat}

theorem charged
    (yes : ∀ xs : List Bool, xs.length=144*n+32 → SimpleHalf xs → g.spells xs)
    (only : ∀ xs : List Bool, xs.length=144*n+32 → g.spells xs → Calyx.Real xs) :
    2^n≤g.weight*((144*n+32+1)^2*65536) := by
  rw [←Grammar.label_count]
  exact grammar_lower yes only

theorem physical : ¬ContextFree (fun xs => ∃ s : State, Ledger.tape s xs.length=xs) :=
  sandwich (fun _ h => Prism.tree_iff.mp h.1) (fun _ h => Prism.tree_iff.mpr h)

theorem within (h : SimpleHalf w) (u : w.length≤2*c) :
    w∈Gloss.dictionary w.length c := by
  refine Gloss.at_most.mpr ⟨Ledger.model _,?_,(Gloss.sound h.1).1⟩
  change Prism.dark w≤c
  have b := h.2.2
  omega

theorem member (h : w∈Gloss.dictionary w.length c) : Calyx.Real w :=
  Prism.tree_iff.mpr ⟨_,(Gloss.sound h).1⟩

theorem charge_capped (p : 72*n+16≤c)
    (h : ∀ xs : List Bool, xs.length=144*n+32 → (g.spells xs ↔ xs∈Gloss.dictionary xs.length c)) :
    2^n≤g.weight*((144*n+32+1)^2*65536) := by
  apply charged
  · exact fun xs e t => (h xs e).mpr (within t (by omega))
  exact fun xs e t => member ((h xs e).mp t)

theorem half_budget (C : Nat → Nat) (h : ∀ n, n≤2*C n) :
    ¬ContextFree (fun xs => xs∈Gloss.dictionary xs.length (C xs.length)) :=
  sandwich (fun _ t => within t (h _)) (fun _ => member)

#print axioms charged
#print axioms physical
#print axioms within
#print axioms member
#print axioms charge_capped
#print axioms half_budget
end LangtonsAnt.Pigment.Wicker
