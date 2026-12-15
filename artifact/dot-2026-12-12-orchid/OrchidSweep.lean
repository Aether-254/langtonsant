import OrchidTag

/-!
# The WEE marker: the script advances one column and preserves two open margins
-/
namespace LangtonsAnt.Pigment.Orchid
set_option maxHeartbeats 2000000

theorem sweep (u : Bool) : Bridge u false u true (Tag.sweep.glyph u) := by
  rintro ⟨x,y⟩
  cases u <;>
    simp [Tag.glyph,walk,exit,turn,move,Direction.right,Direction.left,Free] <;>
    (repeat' first | apply And.intro | (intro) | omega)

#print axioms sweep
end LangtonsAnt.Pigment.Orchid
