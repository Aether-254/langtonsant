import OrchidTag

/-!
# The WEWEE marker: the script advances one column and preserves two open margins
-/
namespace LangtonsAnt.Pigment.Orchid
set_option maxHeartbeats 2000000

theorem sway (u : Bool) : Bridge u false u true (Tag.sway.glyph u) := by
  rintro ⟨x,y⟩
  cases u <;>
    simp [Tag.glyph,walk,exit,turn,move,Direction.right,Direction.left,Free] <;>
    (repeat' first | apply And.intro | (intro) | omega)

#print axioms sway
end LangtonsAnt.Pigment.Orchid
