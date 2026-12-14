import TideSeam
import CometSeal

/-!
# Sixteen units per seam

Low-cost failures would give a two-spare scene with all matched-pair
flags determined. Its actual path decomposition therefore appears in
the partial-occupancy search.
-/
namespace LangtonsAnt.OddTransit.Tide
open TwoCellDiagonal Wall
open Ray (Roster Low roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

private theorem as_pair {m : Nat} (hm : m=0 ∨ m=2) : ∃ p : Bool, m=pair p := by
  rcases hm with e|e
  · exact ⟨false,e⟩
  · exact ⟨true,e⟩

theorem revenue (ok : Checked) (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) (hk : 2 ≤ (wordDrift P r).1)
    (L : Roster P r t) (H : Roster P r (t+2)) :
    16 ≤ cost L true + cost H false := by
  apply Classical.byContradiction
  intro hc
  have hp := Ray.revenue Comet.checked h hz hk L H
  obtain ⟨he,hm,hn⟩ := deficit (L.limit true) (H.limit false) hp (Nat.lt_of_not_ge hc)
  obtain ⟨p,ep⟩ := as_pair hm
  obtain ⟨q,eq⟩ := as_pair hn
  obtain ⟨A,al,ah,hs⟩ := Comet.some_scene L H h hz he
  obtain ⟨l,u,g⟩ := A.flow.draw
  have ew := active_correct L H A al ah ep eq g
  have el := low_correct L H A hs
  have eh : (H.extra false).length=2-low A.z := by omega
  have h₁ : (A.meter hk).Aligned ↔ L.align=true := by
    simp only [Comet.Meter.Aligned,Comet.Scene.meter,Comet.Scene.phase,al,
      Roster.align,decide_eq_true_eq]
    exact Spark.offset_iff _ _ _ _
  have h₂ : (wordDrift P r).1 ∣ (wordPos r A.hi.down).1+1-(wordPos r A.hi.up).1 ↔ H.align=true := by
    simp only [ah,Roster.align,decide_eq_true_eq]
    exact Spark.offset_iff _ _ _ _
  apply impossible ok ew g.nodup (dual_sound A hk g h₁ h₂)
  · simpa only [Roster.price,ep,eq,el,eh] using hp
  · simpa only [cost,ep,eq,el,eh] using (Nat.lt_of_not_ge hc)

noncomputable def ticket (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) : Nat := by
  classical
  exact if low : Low P r t then cost (Classical.choice low.2) b else 12

theorem low_ticket (hl : Low P r t) (b : Bool) :
    ticket P r t b = cost (Classical.choice hl.2) b := by
  simp only [ticket,hl,↓reduceDIte]

theorem high_ticket (hl : ¬Low P r t) (b : Bool) : ticket P r t b = 12 := by
  simp only [ticket,hl,↓reduceDIte]

theorem ticket_range (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) :
    4 ≤ ticket P r t b ∧ ticket P r t b ≤ 12 := by
  by_cases hl : Low P r t
  · rw [low_ticket hl]
    exact range_fee _ _ _
  · rw [high_ticket hl]
    decide

theorem conserved (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1) :
    ticket P r t false + ticket P r t true ≤ 3 * visits P r t := by
  by_cases hv : visits P r t ≤ 7
  · have low : Low P r t := ⟨hv,roster h hz hl hu ht hv⟩
    rw [low_ticket low,low_ticket low]
    exact paid (Classical.choice low.2)
  · have := ticket_range P r t true
    have := ticket_range P r t false
    omega

theorem seam (ok : Checked) (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) (hk : 2 ≤ (wordDrift P r).1) (t : Int) :
    16 ≤ ticket P r t true + ticket P r (t+2) false := by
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

end LangtonsAnt.OddTransit.Tide
