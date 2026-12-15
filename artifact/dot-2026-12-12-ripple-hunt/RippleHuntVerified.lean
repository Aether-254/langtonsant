import RippleSmall
import RippleFour
import RippleFive

/-! Exact sharp decision lengths for small initial support budgets. -/
namespace LangtonsAnt.Ripple.Hunt

def table (m : Nat) : Nat := [3,5,7,13,20,26][m]?.getD 0

theorem through_five {m : Nat} (h : m≤5) (N : Nat) :
    Enough m N ↔ table m≤N := by
  have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 := by omega
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact budget0 N
  · exact budget1 N
  · exact budget2 N
  · exact budget3 N
  · exact budget4 N
  · exact budget5 N

theorem finite_sharp {m : Nat} (h : m≤5) (N : Nat) :
    (∀ s : State, Light s m → identify (sample (signal s) N) m=some (key s)) ↔
    table m≤N := by
  simp only [identify_sample]
  exact through_five h N

end LangtonsAnt.Ripple.Hunt
