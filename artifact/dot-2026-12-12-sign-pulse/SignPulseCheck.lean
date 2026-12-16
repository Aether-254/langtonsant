import SignPulseWalk

/-!
# Kernel-checked deadline certificate

The only finite ranges are one period of snapshot rows and
four copies of the already certified phase coordinates.
-/

namespace LangtonsAnt.SignTrace.Pulse

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
theorem checked :
    (∀ i : Fin 104, ∀ k : Fin 4, Cover i.val k.val) ∧
    walk 104 0 highwaySeed=true := by decide +kernel

theorem chart {i : Nat} (hi : i<104) : Good i (highwaySeed.run i) :=
  walk_sound (s:=highwaySeed) (i:=0) (n:=104) checked.2 i (Nat.zero_le _) hi

theorem barrier (j : Nat) (hj : 182≤j) : min (j+1) 288≤rank (pos j) :=
  cover_sound checked.1 j hj

end LangtonsAnt.SignTrace.Pulse
