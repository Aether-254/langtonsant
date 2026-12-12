import WhiteBarrier

namespace LangtonsAnt.WhiteBarrier.Six

def masks1 : List Nat := [
  0x0, 0xc, 0x24, 0x30, 0x3c, 0x30000c,
  0x300024, 0x30003c]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem cert1 : closed 6 64 [1, 3, 5] masks1 = true := by decide +kernel

theorem safe1 : LaunchSafe 6 masks1.contains [1, 3, 5] :=
  launchSafe_of_closed (by decide +kernel) cert1

def masks2 : List Nat := [
  0x0, 0x6, 0x12, 0x18, 0x1e, 0x42,
  0x48, 0x4e, 0x5a, 0x60, 0x66, 0x72,
  0x78, 0x7e, 0x180006, 0x180012, 0x18001e, 0x180042,
  0x18004e, 0x18005a, 0x180066, 0x180072, 0x18007e, 0x480042,
  0x48004e, 0x48005a, 0x600012, 0x600018, 0x60001e, 0x600042,
  0x600048, 0x60004e, 0x60005a, 0x600072, 0x600078, 0x60007e,
  0x780012, 0x78001e, 0x780042, 0x78004e, 0x78005a, 0x780072,
  0x78007e, 0x6000180042, 0x600018004e, 0x600018005a, 0x6000480012, 0x6000480042,
  0x600048005a, 0x6000480072, 0x600078005a, 0x600018005a0003, 0x600018005a0009, 0x600018005a000f,
  0x600018005a001b, 0x600018005a004b, 0x600018005a0063, 0x600018005a0069, 0x600018005a006f, 0x600018005a007b,
  0x60004800120003, 0x60004800120009, 0x6000480012000f, 0x6000480012001b, 0x6000480012004b, 0x60004800120063,
  0x60004800120069, 0x6000480012006f, 0x6000480012007b, 0x6000480042004b, 0x60004800420063, 0x60004800420069,
  0x6000480042006f, 0x6000480042007b, 0x6000480072001b, 0x6000480072004b, 0x60004800720063, 0x60004800720069,
  0x6000480072006f, 0x6000480072007b, 0x600078005a0003, 0x600078005a0009, 0x600078005a000f, 0x600078005a001b,
  0x600078005a004b, 0x600078005a0063, 0x600078005a0069, 0x600078005a006f, 0x600078005a007b, 0x600018005a00090055,
  0x600018005a00690055, 0x600048001200090055, 0x600048001200690055, 0x60004800420069004b, 0x600048004200690055, 0x600048007200690055,
  0x600078005a0009004b, 0x600078005a00090055, 0x600078005a00690055, 0x600018005a000900550003, 0x600018005a00090055001b, 0x600018005a00090055004b,
  0x600018005a000900550063, 0x600018005a00090055007b, 0x600018005a006900550003, 0x600018005a00690055001b, 0x600018005a00690055004b, 0x600018005a006900550063,
  0x600018005a00690055007b, 0x600078005a000900550003, 0x600078005a00090055001b, 0x600078005a00090055004b, 0x600078005a000900550063, 0x600078005a00090055007b,
  0x600078005a006900550003, 0x600078005a00690055001b, 0x600078005a00690055004b, 0x600078005a006900550063, 0x600078005a00690055007b]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem cert2 : closed 6 64 [2, 4, 6] masks2 = true := by decide +kernel

theorem safe2 : LaunchSafe 6 masks2.contains [2, 4, 6] :=
  launchSafe_of_closed (by decide +kernel) cert2

/-- A trajectory on a finite-support board confined to seven consecutive
diagonals cannot escape to the east. -/
theorem barrier : BlocksEast 6 := by
  apply blocksEast_of_launch (by decide)
  intro s B
  by_cases h : (B + 1) % 2 = axisParity s
  · refine ⟨_, _, safe2, ?_⟩
    intro y hlo hhi he
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · refine ⟨_, _, safe1, ?_⟩
    intro y hlo hhi he
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- No restriction on P, multiplicity, primitivity, or winding. -/
theorem width_gt_six {P m : Nat} {w : Nat → Bool} (hm : 0 < m)
    (hc : ConsistentWord P w) (hd : wordDrift P w = ((m : Int), -(m : Int))) :
    6 < layerWidth P w :=
  consistent_drift_width barrier hc (by rw [hd]; change 0 < (m : Int); omega)
    (by rw [hd]; change (m : Int) + -(m : Int) = 0; omega)

theorem noSpanSix {P m : Nat} {w : Nat → Bool} (hm : 0 < m)
    (hc : ConsistentWord P w) (hd : wordDrift P w = ((m : Int), -(m : Int))) :
    topLayer P w - botLayer P w ≠ 6 :=
  by
    have h := width_gt_six hm hc hd
    unfold layerWidth at h
    omega

theorem noSpanFour {P m : Nat} {w : Nat → Bool} (hm : 0 < m)
    (hc : ConsistentWord P w) (hd : wordDrift P w = ((m : Int), -(m : Int))) :
    topLayer P w - botLayer P w ≠ 4 := by
  have hw := width_gt_six hm hc hd
  unfold layerWidth at hw
  omega

#print axioms cert1
#print axioms cert2
#print axioms barrier
#print axioms width_gt_six
#print axioms noSpanSix
#print axioms noSpanFour

end LangtonsAnt.WhiteBarrier.Six
