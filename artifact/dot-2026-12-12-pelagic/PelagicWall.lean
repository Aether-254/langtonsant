import PelagicHeavy
import PelagicAllowance
import FaceLedger

/-!
# Two asymmetric wall allowances

A singleton wall forces an outward spare white in its first interior
odd row. In either case the wall and that row together retain eight
units below and seven above. Double the ledger and move one unit from
each downward face to its upward partner to make both allowances 15.
-/
namespace LangtonsAnt.OddTransit.Pelagic
open TwoCellDiagonal Wall
open Ray (Roster Low roster)
variable {P : Nat} {r : Nat → Bool}

theorem inward_price (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) (hw : 4 ≤ layerWidth P r) (b : Bool) :
    (if b then 7 else 8) + ticket P r (row P r b 2) (!b) ≤
      2*(visits P r (row P r b 0)+visits P r (row P r b 2)) := by
  by_cases hv : visits P r (row P r b 2) ≤ 7
  · have hl : botLayer P r < row P r b 2 := by
      unfold layerWidth at hw;cases b <;> simp [row] <;> omega
    have hu : row P r b 2 < topLayer P r := by
      unfold layerWidth at hw;cases b <;> simp [row] <;> omega
    have ht : row P r b 2 % 2 = 1 := by
      have := topLayer_odd_of_layer_zero h hz
      have := botLayer_odd_of_layer_zero h hz
      cases b <;> simp [row] <;> omega
    have low : Low P r (row P r b 2) := ⟨hv,roster h hz hl hu ht hv⟩
    rw [low_ticket low]
    exact direct h hz hk (Classical.choice low.2)
  · have high : ¬Low P r (row P r b 2) := fun hm => hv hm.1
    rw [high_ticket high]
    have := heavy_range P r (row P r b 2) (!b)
    have hp : 0 < visits P r (row P r b 0) := by
      rcases one_or_two h hz b with ⟨_,s⟩|h₂
      · exact List.length_pos_of_mem (mem_layerPhases.mpr ⟨s.phase,s.level⟩)
      · change 2 ≤ visits P r (row P r b 0) at h₂
        omega
    split <;> omega

noncomputable def ledger (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) : FaceLedger P r 4 22 where
  ticket t s := if s then 2*ticket P r t true+1 else 2*ticket P r t false-1
  row t hl hu ht := by
    have := conserved h hz hl hu ht
    have hb : 3 ≤ ticket P r t false := ticket_bound P r t false
    simp
    omega
  seam t := by
    have := seam h hz hk t
    simp
    omega

theorem ends (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) (hw : 4 ≤ layerWidth P r) :
    (ledger h hz hk).Ends 15 := by
  intro b
  have hs := inward_price h hz hk hw b
  have hb : 3 ≤ ticket P r (row P r b 2) false := ticket_bound P r _ false
  cases b <;> simp [ledger] at hs ⊢ <;> omega

end LangtonsAnt.OddTransit.Pelagic
