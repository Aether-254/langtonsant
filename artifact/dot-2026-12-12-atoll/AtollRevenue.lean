import AtollDeficit
import AtollFive
import AtollChecks
import ReefCorner

/-! # Seventeen units across a seam bounded by two low rows -/
namespace LangtonsAnt.OddTransit.Atoll
open TwoCellDiagonal Light Current Pelagic Wall
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

theorem revenue (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (L : Roster P r t) (H : Roster P r (t+2))
    (hl : visits P r t≤7) (hh : visits P r (t+2)≤7) :
    17 ≤ cost L true + cost H false := by
  have hr := Ray.revenue Comet.checked h hz hk L H
  have ht := Tide.revenue Tide.checked h hz hk L H
  have hg := Pelagic.revenue h hz hk L H
  have ho := gate_ok L H h hz hk
  have hc : ¬crowded (L.extra true).length (L.matched true) L.align := by
    rintro ⟨he,hm,ha⟩
    have hx : 9 ≤ visits P r (t+2) := Reef.nine h hz hk L (s:=true) he hm ha
    omega
  have hd : ¬crowded (H.extra false).length (H.matched false) H.align := by
    rintro ⟨he,hm,ha⟩
    have hx := Reef.nine h hz hk H (s:=false) he hm ha
    simp only [neighbor,Bool.false_eq_true,↓reduceIte,show t+2-2=t by omega] at hx
    omega
  have he := L.total_eq
  have hf := H.total_eq
  apply Classical.byContradiction
  intro neg
  have bad := deficit ⟨(L.extra true).length,by omega⟩ ⟨(H.extra false).length,by omega⟩
    ⟨L.matched true,Nat.lt_succ_of_le (L.limit true)⟩
    ⟨H.matched false,Nat.lt_succ_of_le (H.limit false)⟩
    L.align H.align hr ht hg ho hc hd (Nat.lt_of_not_ge neg)
  have ok := passes L H h hz hk
  simp only [casesLeft] at bad
  rcases bad with ⟨e,m,z,f,n,w⟩|⟨e,m,z,f,n,w⟩|⟨e,m,z,f,n,w⟩|⟨e,m,z,f,n,w⟩|⟨e,m,z,f,n,w⟩|⟨e,m,z,f,n,_⟩|⟨e,m,z,f,n,w⟩|⟨e,m,z,f,n,w⟩
  · rw [e,m,z,f,n,w] at ok; exact ok c021220
  · rw [e,m,z,f,n,w] at ok; exact ok c111000
  · rw [e,m,z,f,n,w] at ok; exact ok c120110
  · rw [e,m,z,f,n,w] at ok; exact ok c120220
  · rw [e,m,z,f,n,w] at ok; exact ok c211001
  · exact floor_blocked L H h hz hk e m z f n
  · rw [e,m,z,f,n,w] at ok; exact ok c220021
  · rw [e,m,z,f,n,w] at ok; exact ok c220120

end LangtonsAnt.OddTransit.Atoll
