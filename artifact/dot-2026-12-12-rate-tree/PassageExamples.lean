import PassageAdaptive

/-!
# Kernel-evaluated numerical examples

Only scalar bounds are evaluated; neither statement replays an ant
for the indicated number of steps.
-/
namespace LangtonsAnt.FinitePassage
open Catalogue

theorem million_bounds :
    branchCap 1000000 1=999 ∧ branchCap 1000000 2=31559 ∧
    branchCap 1000000 3=169029 ∧ headLimit 1000000=81017 ∧
    axisLimit 1000000=90605 ∧ 1000000/recordCharge 1000000=125000 := by
  decide +kernel

theorem trillion_bounds :
    headLimit (10^12)=63017393628 ∧ axisLimit (10^12)=70479231701 ∧
    (10^12)/recordCharge (10^12)=100000000000 := by
  decide +kernel

theorem million_alternative {s : State} {R : Nat} (h : SeedBox s R) :
    Witnessed s 1000000 ∨ ∀ i≤1000000, boxRadius (run s i).pos ≤ R+81017 := by
  rcases adaptive_alternative h 1000000 with hw|⟨h₁,_⟩
  · exact Or.inl hw
  right;rw [million_bounds.2.2.2.1] at h₁;exact h₁

theorem million_window {s : State} {a b : Int}
    (h : ∀ p : Point, s.board p=true → a≤p.1 ∧ p.1≤b) (T : Nat) :
    Witnessed s (T+1000000) ∨ Span.width s a b (T+1000000)≤Span.width s a b T+90605 := by
  by_cases hn : Witnessed s (T+1000000)
  · exact Or.inl hn
  have hr := Span.adaptive_growth h hn
  rw [million_bounds.2.2.2.2.1] at hr
  exact Or.inr hr

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.million_bounds
#print axioms LangtonsAnt.FinitePassage.trillion_bounds
#print axioms LangtonsAnt.FinitePassage.million_alternative
#print axioms LangtonsAnt.FinitePassage.million_window
