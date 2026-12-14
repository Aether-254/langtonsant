import RootPlayback

/-!
# Attaining the additive cap and the last admissible 1/8 prefix

The first seed has eight visits in 45 queries. The second has at least
one visit per eight queries at every prefix through time 80. All listed
black cells are initial; the rest of the plane is white.
-/

namespace LangtonsAnt.RangePower.Root

def eightCells : List Point :=
  [(-1,-1),(-1,2),(0,2),(-2,-1),(-2,-2),(-1,-3),(0,-3),(1,-2)]

def tenCells : List Point :=
  [(-1,-1),(-2,1),(-2,0),(1,2),(1,3),(0,4),(-1,4),(-2,3),(-2,2),
   (1,1),(-2,-1),(-2,-2),(-1,-3),(0,-3),(1,-2)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem eight_witness : visits (sample eightCells) 45 O=8 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem eighty_witness : Through (sample tenCells) O 1 8 80 :=
  through_of_playback (by decide +kernel)

private theorem late_hits {k : Nat} (h : 80 ≤ k) : 10 ≤ visits (sample tenCells) k O := by
  have hu := eighty_witness 80 (Nat.le_refl _)
  have he := split (sample tenCells) O 80 (k-80)
  rw [Nat.add_sub_of_le h] at he
  omega

theorem interval_witness {c L n : Nat} (hd : 8*c ≤ L) (hn : c*n ≤ L*10) :
    Through (sample tenCells) O c L n := by
  intro k hk
  by_cases he : k ≤ 80
  · have hu := Nat.mul_le_mul_left c (eighty_witness k he)
    rw [Nat.one_mul,←Nat.mul_assoc,Nat.mul_comm c 8] at hu
    exact Nat.le_trans hu (Nat.mul_le_mul_right _ hd)
  · exact Nat.le_trans (Nat.mul_le_mul_left c hk)
      (Nat.le_trans hn (Nat.mul_le_mul_left L (late_hits (by omega))))

theorem strict_witness : ∀ k, 0 < k → k ≤ 83 →
    5*k < 42*visits (sample tenCells) k O := by
  intro k hk he
  by_cases hu : k ≤ 80
  · have := eighty_witness k hu
    omega
  · have := late_hits (k:=k) (by omega)
    omega

end LangtonsAnt.RangePower.Root
