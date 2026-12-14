import RayLow
import CometSeam

/-!
# Twenty-six units at each interior seam

A row with eight or more visits can pay nineteen to each side
without any geometric test. On smaller rows the two throughs and
their predecessors are canonical. An uncovered face with no more
than two unmatched whites is checked against its neighbor.
-/
namespace LangtonsAnt.OddTransit.Ray
open TwoCellDiagonal Wall
variable {P : Nat} {r : Nat → Bool} {t : Int}

theorem revenue (ok : Comet.Checked) (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) (hk : 2 ≤ (wordDrift P r).1)
    (L : Roster P r t) (H : Roster P r (t+2)) :
    26 ≤ L.price true + H.price false := by
  by_cases hg : 2 ≤ (L.extra true).length + (H.extra false).length
  · apply junction hg
    intro he hm hn ha _
    exact Comet.two_spares L H ok h hz hk he hm hn ha
  by_cases e : L.extra true = []
  · by_cases f : H.extra false = []
    · exact empty h hz hk L H e f
    · obtain ⟨i,q⟩ := List.length_eq_one_iff.mp
        (show (H.extra false).length=1 by
          have := List.length_pos_iff.mpr f
          omega)
      exact extra_above h hz hk L H i q e
  · have ht := List.length_pos_iff.mpr e
    obtain ⟨i,q⟩ := List.length_eq_one_iff.mp (show (L.extra true).length=1 by omega)
    exact extra_below h hz hk L H i q (List.length_eq_zero_iff.mp (by omega))

def Low (P : Nat) (r : Nat → Bool) (t : Int) :=
  visits P r t ≤ 7 ∧ Nonempty (Roster P r t)

noncomputable def ticket (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) : Nat := by
  classical
  exact if low : Low P r t then (Classical.choice low.2).price b else 19

theorem low_ticket (hl : Low P r t) (b : Bool) :
    ticket P r t b = (Classical.choice hl.2).price b := by
  simp only [ticket,hl,↓reduceDIte]

theorem high_ticket (hl : ¬Low P r t) (b : Bool) : ticket P r t b = 19 := by
  simp only [ticket,hl,↓reduceDIte]

theorem ticket_range (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) :
    7 ≤ ticket P r t b ∧ ticket P r t b ≤ 19 := by
  by_cases hl : Low P r t
  · rw [low_ticket hl]
    exact range_fee _ _ _
  · rw [high_ticket hl]
    decide

theorem conserved (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1) :
    ticket P r t false + ticket P r t true ≤ 5 * visits P r t := by
  by_cases hv : visits P r t ≤ 7
  · have low : Low P r t := ⟨hv,roster h hz hl hu ht hv⟩
    rw [low_ticket low,low_ticket low]
    exact (Classical.choice low.2).paid
  · have := ticket_range P r t true
    have := ticket_range P r t false
    omega

theorem seam (ok : Comet.Checked) (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) (hk : 2 ≤ (wordDrift P r).1) (t : Int) :
    26 ≤ ticket P r t true + ticket P r (t+2) false := by
  by_cases hl : Low P r t
  · by_cases hh : Low P r (t+2)
    · rw [low_ticket hl,low_ticket hh]
      exact revenue ok h hz hk _ _
    · have := ticket_range P r t true
      rw [high_ticket hh]
      omega
  · have := ticket_range P r (t+2) false
    rw [high_ticket hl]
    omega

end LangtonsAnt.OddTransit.Ray
