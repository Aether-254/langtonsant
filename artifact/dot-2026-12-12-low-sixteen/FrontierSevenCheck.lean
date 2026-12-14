import FrontierSevenA
import FrontierSevenB
import FrontierSevenC
import FrontierSevenD

namespace LangtonsAnt.VirginCorner.Gate.Seven

open LangtonsAnt.VirginCorner.Gate

theorem certified : Verified .seven 0 masks := by
  exact ⟨by decide +kernel, down (down part0 part1) (down part2 part3)⟩

end LangtonsAnt.VirginCorner.Gate.Seven
