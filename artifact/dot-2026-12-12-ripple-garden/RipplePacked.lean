import StandardHighway

/-! Verify the packed 104-bit source directly against the finite
    seed's run. All later cursor checks use this tiny lookup. -/
namespace LangtonsAnt.Ripple.Garden

def pack : Nat := 967482604049476582606230535435
def coded (i : Nat) := pack.testBit (i%104)

set_option maxRecDepth 8192 in
theorem pack_ok : checkTrace highwaySeed ((List.range 104).map pack.testBit)=true := by decide +kernel

theorem code_eq (i : Nat) : coded i=certifiedColor i := by
  rw [←highwaySeed_exact_reads,highwaySeed_reads,
    checkTrace_sound pack_ok (i%104) (by simp;omega), List.getElem?_map,
    List.getElem?_range (Nat.mod_lt _ (by decide))]
  rfl

end LangtonsAnt.Ripple.Garden
