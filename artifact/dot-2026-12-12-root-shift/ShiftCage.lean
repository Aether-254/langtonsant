import ShiftStep
import ShiftSeven

/-!
# Absolute cap if every 31-place block meets the root

Discarding at most four hits at either end leaves all queries
below the two upper coordinate walls. The oriented port estimate
charges the remaining visits independently of the duration.
-/

namespace LangtonsAnt.RangePower.Root.Shift

theorem confined (s : State) (n : Nat) (p : Point) (h : Meets s n p 31) :
    visits s n p ≤ 3968319 := by
  by_cases hn : n≤32
  · have := Lines.four_ceiling s p n
    omega
  let m := n-32
  have hf : ∀ z ∈ sites (run s 16) m, z.1 ≤ p.1+(7:Nat) ∧ z.2 ≤ p.2+(7:Nat) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Mouth.Pocket.Ten.Track.seen_mem.mp hz
    unfold Mouth.Pocket.Ten.trace
    rw [←run_add]
    exact inside h (by omega) (by unfold m at hi;omega)
  have hb := corner (run s 16) m p hf
  rw [show 7+7+1=15 by rfl,show 7+1=8 by rfl,wall_seven] at hb
  have hl := Lines.four_ceiling s p 16
  have hr := Lines.four_ceiling (run (run s 16) m) p 16
  rw [show n=16+(m+16) by unfold m;omega,split,split]
  omega

end LangtonsAnt.RangePower.Root.Shift
