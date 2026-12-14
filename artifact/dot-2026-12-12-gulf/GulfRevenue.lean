import GulfFees
import GulfProof
import GulfCrowd

/-! # Eleven units at each seam of two small odd rows -/
namespace LangtonsAnt.OddTransit.Gulf
open TwoCellDiagonal Wall
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

theorem revenue (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (L : Roster P r t) (H : Roster P r (t+2)) :
    11 ≤ cost L true + cost H false := by
  have hz : layer (wordDrift P r) = 0 := by rw [hd];rfl
  have hk : 2 ≤ (wordDrift P r).1 := by rw [hd];decide
  have hr := Ray.revenue Comet.checked h hz hk L H
  have ht := Tide.revenue Tide.checked h hz hk L H
  apply Classical.byContradiction
  intro hc
  unfold cost at hc
  have hl := range true (L.extra true).length (L.matched true) L.align
  have hh := range false (H.extra false).length (H.matched false) H.align
  simp only [Bool.false_eq_true,↓reduceIte] at hl hh
  have elo : (L.extra true).length < 3 := by omega
  have ehi : (H.extra false).length < 3 := by omega
  have hu := L.limit true
  have hd' := H.limit false
  have bad := deficit ⟨_,elo⟩ ⟨_,ehi⟩ ⟨_,Nat.lt_succ_of_le hu⟩ ⟨_,Nat.lt_succ_of_le hd'⟩
    L.align H.align hr ht (open_gate h hd L H) (Nat.lt_of_not_ge hc)
  rcases bad with ⟨e,m,z⟩|⟨f,n,w⟩|⟨e,f,m,n,w⟩|⟨he,hm,hn,ho⟩
  · have hp := (RankPorts.Gulf.crowded h hd L (s:=true) e m z).1
    change 6 ≤ RankPorts.Pressure.count P r (t+2) false at hp
    rw [H.charge] at hp
    omega
  · have hp := (RankPorts.Gulf.crowded h hd H (s:=false) f n w).1
    simp only [Light.neighbor,Bool.false_eq_true,↓reduceIte,Bool.not_false,
      show t+2-2=t by omega,L.charge] at hp
    omega
  · exact one_spare h hz hk L H e f m n w
  · exact five L H h hz hk he hm hn ho

end LangtonsAnt.OddTransit.Gulf
