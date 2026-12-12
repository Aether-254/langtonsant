import ExitPrice
import GapCertified

namespace LangtonsAnt.Oblique
variable {s : State} {a b W T : Nat} {B : Int}

theorem Tube.first_exit_price (h : Tube s T a b B W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) : Exit.Price a b W :=
  Exit.price (Wall.timed_of_chunks (by decide) Mirror.Verified.allChunks)
    Wall.South.safe Mirror.Verified.checkedTable h hb hab hf

theorem Tube.steep_record (h : Tube s T a b B W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) :
    14*b+4*(a-b) ≤ W ∧ 29*b ≤ 2*W ∧
      (2*W ≤ 29*b → ∃ m : Nat, a=9*m ∧ b=8*m ∧ W=116*m) :=
  Exit.combined hab (h.first_exit_price hb hab hf) (h.gap_price (by omega) hb (by omega) hf)

end LangtonsAnt.Oblique
