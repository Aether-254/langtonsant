import PelagicCell

/-! # Vertical and horizontal transfers between a boundary row and the middle row -/
namespace LangtonsAnt.OddTransit.Pelagic
open TwoCellDiagonal Light Current
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

def delta (s : Bool) : Int := if s then 1 else -1

def jump (P : Nat) (r : Nat → Bool) (s : Bool) (l : Int) :=
  (l+delta s)%(wordDrift P r).1

theorem jump_ne (hk : 2 ≤ (wordDrift P r).1) (s : Bool) (i : Nat) :
    jump P r s (lane P r i) ≠ lane P r i := by
  unfold jump Light.lane
  rw [Int.emod_add_emod]
  intro he
  have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  rw [show (wordPos r i).1+delta s-(wordPos r i).1=delta s by omega] at hd
  have hu : (wordDrift P r).1 ∣ 1 := by
    cases s
    · simpa [delta] using hd
    · exact hd
  have := Int.eq_one_of_dvd_one (by omega) hu
  omega

theorem jump_injective {i j : Nat}
    (he : jump P r s (lane P r i) = jump P r s (lane P r j)) :
    lane P r i = lane P r j := by
  unfold jump Light.lane at he
  rw [Int.emod_add_emod,Int.emod_add_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero] at he
  rw [show (wordPos r i).1+delta s-((wordPos r j).1+delta s) =
      (wordPos r i).1-(wordPos r j).1 by omega] at he
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr he

theorem jump_flip {i j : Nat} :
    lane P r i = jump P r (!s) (lane P r j) ↔ jump P r s (lane P r i) = lane P r j := by
  unfold jump Light.lane
  rw [Int.emod_add_emod,Int.emod_add_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [show (wordPos r i).1-((wordPos r j).1+delta (!s)) =
      (wordPos r i).1+delta s-(wordPos r j).1 by cases s <;> simp [delta] <;> omega]

theorem incoming (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (ht : t%2=1) (s : Bool) (l : Int) :
    slot P r (edge t s) (!s) true l = slot P r t s false l := by
  change (port P r (edge t s) (alpha r) (!s)).countP _ =
    (port P r t (beta r) s).countP _
  rw [←List.Perm.countP_eq _ (cut h hz t s),List.countP_map]
  apply List.countP_congr
  intro i hi
  obtain ⟨hi,hs⟩ := stride_step hi
  have hw := lane_step hi r
  rw [hs,show stride t s=0 by simp [stride,ht],Int.sub_zero] at hw
  have he : lane P r (nextPhase P i)=lane P r i :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hw)
  simp [he]

theorem outgoing (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (ht : t%2=1) (s : Bool) (l : Int) :
    slot P r (edge t s) (!s) false l = (port P r t (alpha r) s).countP
      (fun i => jump P r s (lane P r i) == l) := by
  have hc := cut h hz (edge t s) (!s)
  rw [show edge (edge t s) (!s)=t by cases s <;> simp [edge],Bool.not_not] at hc
  rw [←List.Perm.countP_eq _ hc,List.countP_map]
  apply List.countP_congr
  intro i hi
  obtain ⟨hi,hs⟩ := stride_step hi
  have hw := lane_step hi r
  rw [hs,show stride (edge t s) (!s)= -delta s by
    have he : edge t s%2=0 := by cases s <;> simp [edge] <;> omega
    cases s <;> simp [stride,he,delta]] at hw
  have he : jump P r s (lane P r (nextPhase P i))=lane P r i := by
    unfold jump Light.lane
    rw [Int.emod_add_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero]
    rw [show (wordPos r (nextPhase P i)).1 + delta s - (wordPos r i).1 =
      (wordPos r (nextPhase P i)).1-(wordPos r i).1- -delta s by omega]
    exact Int.emod_eq_zero_of_dvd hw
  simp [he]

end LangtonsAnt.OddTransit.Pelagic
