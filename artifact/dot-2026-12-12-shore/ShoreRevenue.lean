import ShoreFees
import TideRevenue

/-! # Closing the two-lane fee deficits -/
namespace LangtonsAnt.OddTransit.Shore
open TwoCellDiagonal Wall
open Ray (Roster Low roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

theorem revenue (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (L : Roster P r t) (H : Roster P r (t+2))
    (hl : visits P r t ≤ 7) (hh : visits P r (t+2) ≤ 7) :
    11 ≤ cost L true + cost H false := by
  have hz : layer (wordDrift P r) = 0 := by rw [hd];rfl
  have hk : 2 ≤ (wordDrift P r).1 := by rw [hd];exact Int.le_refl _
  have he := L.extras_two h hd hl
  have hf := H.extras_two h hd hh
  have hr := Ray.revenue Comet.checked h hz hk L H
  have ht := Tide.revenue Tide.checked h hz hk L H
  apply Classical.byContradiction
  intro hc
  have hx := deficit ⟨(L.extra true).length,by omega⟩ ⟨(H.extra false).length,by omega⟩
    ⟨L.matched true,Nat.lt_succ_of_le (L.limit true)⟩
    ⟨H.matched false,Nat.lt_succ_of_le (H.limit false)⟩
    L.align H.align hr ht (Nat.lt_of_not_ge hc)
  simp only [exception] at hx
  rcases hx with ⟨e,m,a⟩|⟨f,n,b⟩|⟨e,m,a,k⟩|⟨f,n,b,k⟩|⟨e,f,j⟩
  · have ho : 10 ≤ visits P r (t+2) := crowded_full h hd L a true m e
    omega
  · have ho := crowded_full h hd H b false n f
    simp [Light.neighbor] at ho
    omega
  · have ho := crowded h hd L a true m e
    simp only [Light.neighbor,↓reduceIte,Bool.not_true,H.charge] at ho
    omega
  · have ho := crowded h hd H b false n f
    simp [Light.neighbor,L.charge] at ho
    omega
  · rcases j with ⟨m,n,a⟩|⟨m,n,b⟩|⟨m,n,a,b⟩
    · exact lower_blocked L H h hd e f m n a
    · exact upper_blocked L H h hd e f m n b
    · exact loose_blocked L H h hd e f m n a b

noncomputable def ticket (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) : Nat := by
  classical
  exact if low : Low P r t then cost (Classical.choice low.2) b
    else if 10 ≤ visits P r t then 10 else 8

theorem low_ticket (hl : Low P r t) (b : Bool) :
    ticket P r t b = cost (Classical.choice hl.2) b := by
  simp only [ticket,hl,↓reduceDIte]

theorem high_ticket (hl : ¬Low P r t) (b : Bool) :
    ticket P r t b = if 10 ≤ visits P r t then 10 else 8 := by
  simp only [ticket,hl,↓reduceDIte]

theorem ticket_range (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) :
    2 ≤ ticket P r t b ∧ ticket P r t b ≤ 10 := by
  by_cases hl : Low P r t
  · rw [low_ticket hl]
    exact range_fee _ _ _
  · rw [high_ticket hl]
    split <;> decide

theorem conserved (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1) :
    ticket P r t false + ticket P r t true ≤ 2 * visits P r t := by
  by_cases hv : visits P r t ≤ 7
  · have low : Low P r t := ⟨hv,roster h (by rw [hd];rfl) hl hu ht hv⟩
    rw [low_ticket low,low_ticket low]
    exact paid h hd _ hv
  · have low : ¬Low P r t := fun hm => hv hm.1
    rw [high_ticket low,high_ticket low]
    split <;> omega

end LangtonsAnt.OddTransit.Shore
