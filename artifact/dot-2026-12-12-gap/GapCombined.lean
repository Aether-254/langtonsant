import GapPrice
import WallPrice

/-! The shallow and steep inequalities point in opposite directions
as the tilt grows. Their intersection is separated from fourteen
by an absolute rational constant. -/
namespace LangtonsAnt.Oblique.Gap

open Tilt
variable {a b W : Nat}

theorem combined (hn : a ≠ b) (hw : Wall.Price a b W) (hg : Price a b W) :
    72*min a b ≤ 5*W := by
  have hh := hw.linear hn
  have hi := hg.inward hn
  split at hi <;> unfold delta at hh hi <;> omega

theorem equality (hn : a ≠ b) (hw : Wall.Price a b W) (hg : Price a b W)
    (hl : 5*W ≤ 72*min a b) :
    (∃ k : Nat, a = 5*k ∧ b = 6*k ∧ W = 72*k) ∨
    (∃ k : Nat, a = 17*k ∧ b = 15*k ∧ W = 216*k) := by
  have hh := hw.linear hn
  have hi := hg.inward hn
  split at hi <;> unfold delta at hh hi
  · exact Or.inl ⟨b-a,by omega,by omega,by omega⟩
  · exact Or.inr ⟨b/15,by omega,by omega,by omega⟩

theorem sector (hn : a ≠ b) (hw : Wall.Price a b W) (hg : Price a b W)
    (hl : W ≤ 15*min a b) :
    (a < b → a ≤ 8*(b-a) ∧ 2*(b-a) ≤ a) ∧
    (b < a → b ≤ 12*(a-b) ∧ 3*(a-b) ≤ b) := by
  have hh := hw.linear hn
  have hi := hg.inward hn
  split at hi <;> unfold delta at hh hi <;> omega

end LangtonsAnt.Oblique.Gap
