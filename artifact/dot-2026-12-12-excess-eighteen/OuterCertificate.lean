import OuterTip
import OuterTowerCheck
import OuterProject00
import OuterProject01
import OuterProject10
import OuterProject11

/-! ## Verified shelves, towers and all 28 tip rows -/
namespace LangtonsAnt.LowBlack.OuterCap

theorem accepted : Accepted := by
  intro box
  cases box
  · exact Tower.certified
  · exact shelf_verified

theorem complete : Complete := by
  intro b a ha x hx
  have ht : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
  cases b <;> rcases ha with rfl | rfl
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,Project00.ok0⟩
    · exact ⟨_,Project00.ok1⟩
    · exact ⟨_,Project00.ok2⟩
    · exact ⟨_,Project00.ok3⟩
    · exact ⟨_,Project00.ok4⟩
    · exact ⟨_,Project00.ok5⟩
    · exact ⟨_,Project00.ok6⟩
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,Project01.ok0⟩
    · exact ⟨_,Project01.ok1⟩
    · exact ⟨_,Project01.ok2⟩
    · exact ⟨_,Project01.ok3⟩
    · exact ⟨_,Project01.ok4⟩
    · exact ⟨_,Project01.ok5⟩
    · exact ⟨_,Project01.ok6⟩
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,Project10.ok0⟩
    · exact ⟨_,Project10.ok1⟩
    · exact ⟨_,Project10.ok2⟩
    · exact ⟨_,Project10.ok3⟩
    · exact ⟨_,Project10.ok4⟩
    · exact ⟨_,Project10.ok5⟩
    · exact ⟨_,Project10.ok6⟩
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,Project11.ok0⟩
    · exact ⟨_,Project11.ok1⟩
    · exact ⟨_,Project11.ok2⟩
    · exact ⟨_,Project11.ok3⟩
    · exact ⟨_,Project11.ok4⟩
    · exact ⟨_,Project11.ok5⟩
    · exact ⟨_,Project11.ok6⟩

end LangtonsAnt.LowBlack.OuterCap
