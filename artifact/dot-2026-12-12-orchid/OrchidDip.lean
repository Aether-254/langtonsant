import OrchidTag

/-!
# The WWEEE marker: the script advances one column and preserves two open margins
-/
namespace LangtonsAnt.Pigment.Orchid
set_option maxHeartbeats 2000000

theorem dip (u : Bool) : Bridge u true u true (Tag.dip.glyph u) := by
  rintro ⟨x,y⟩
  cases u <;>
    simp [Tag.glyph,walk,exit,turn,move,Direction.right,Direction.left,Free] <;>
    (repeat' first | apply And.intro | (intro) | omega)

#print axioms dip
end LangtonsAnt.Pigment.Orchid
