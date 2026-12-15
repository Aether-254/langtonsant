import AtollRevenue
import PelagicWall

/-!
# The two-sided price and the exposed walls

A row with eight visits can pay twelve in each direction: its
neighbor cannot have the exceptional low tariff, by Reef.nine.
Nine visits suffice for the full price of fourteen and thirteen.
-/
namespace LangtonsAnt.OddTransit.Atoll
open TwoCellDiagonal Light Current Pelagic Wall
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}
open Ray (Low roster)

def heavy (v : Nat) (s : Bool) := if 9 ≤ v then if s then 14 else 13 else 12

noncomputable def ticket (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) : Nat := by
  classical
  exact if low : Low P r t then cost (Classical.choice low.2) s else heavy (visits P r t) s

theorem low_ticket (hl : Low P r t) (s : Bool) :
    ticket P r t s = cost (Classical.choice hl.2) s := by
  simp only [ticket,hl,↓reduceDIte]

theorem high_ticket (hl : ¬Low P r t) (s : Bool) :
    ticket P r t s = heavy (visits P r t) s := by
  simp only [ticket,hl,↓reduceDIte]

theorem range (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) :
    (if s then 4 else 3) ≤ ticket P r t s ∧ ticket P r t s ≤ (if s then 14 else 13) := by
  by_cases hl : Low P r t
  · rw [low_ticket hl]
    have hp := bounds (Classical.choice hl.2) hl.1 s
    exact ⟨hp.1,Nat.le_trans hp.2.1 (by cases s <;> decide)⟩
  · rw [high_ticket hl]
    cases s <;> simp [heavy] <;> split <;> decide

theorem conserved (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1) :
    ticket P r t false + ticket P r t true ≤ 3*visits P r t := by
  by_cases hv : visits P r t ≤ 7
  · have low : Low P r t := ⟨hv,roster h hz hl hu ht hv⟩
    rw [low_ticket low,low_ticket low]
    exact paid _ hv
  · have low : ¬Low P r t := fun hm => hv hm.1
    rw [high_ticket low,high_ticket low]
    simp [heavy]
    split <;> omega

private theorem against_high (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (s : Bool) (hh : ¬Low P r (neighbor t s)) :
    17 ≤ ticket P r t s + ticket P r (neighbor t s) (!s) := by
  rw [high_ticket hh]
  by_cases hv : 9 ≤ visits P r (neighbor t s)
  · have ht := (range P r t s).1
    cases s <;> simp [heavy,hv] at ht ⊢ <;> omega
  have hb : 5 ≤ ticket P r t s := by
    by_cases hl : Low P r t
    · rw [low_ticket hl]
      apply Classical.byContradiction
      intro hlow
      let q := Classical.choice hl.2
      obtain ⟨he,hm,ha⟩ := (bounds q hl.1 s).2.2.1 (Nat.lt_of_not_ge hlow)
      exact hv (Reef.nine h hz hk q he hm ha)
    · rw [high_ticket hl]
      unfold heavy
      repeat' first | split | decide
  simp [heavy,hv]
  omega

theorem seam (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) (t : Int) :
    17 ≤ ticket P r t true + ticket P r (t+2) false := by
  by_cases hl : Low P r t
  · by_cases hh : Low P r (t+2)
    · rw [low_ticket hl,low_ticket hh]
      exact revenue h hz hk _ _ hl.1 hh.1
    · exact against_high h hz hk (t:=t) true hh
  · rw [Nat.add_comm]
    have hn : ¬Low P r (neighbor (t+2) false) := by simpa [neighbor] using hl
    simpa [neighbor] using against_high h hz hk (t:=t+2) false hn

noncomputable def ledger (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) : FaceLedger P r 3 17 where
  ticket := ticket P r
  row _ := conserved h hz
  seam := seam h hz hk

theorem ends (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) (hw : 4 ≤ layerWidth P r) :
    (ledger h hz hk).Ends 11 := by
  intro b
  change 11 + ticket P r (row P r b 2) (!b) ≤ _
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
    let q := Classical.choice low.2
    change 11+cost q (!b) ≤ _
    have hp := (bounds q hv (!b)).2.2.2
    have hm : q.matched (!b)+q.matched b=2 := by
      have := q.count; cases b <;> simp <;> omega
    have ht : visits P r (row P r b 2)=4+(q.extra b).length+(q.extra (!b)).length := by
      have := q.total_eq;cases b <;> simp <;> omega
    split at hp
    · next ha =>
      have := Pelagic.crowded_wall h hz hk q (by omega) ha.2
      omega
    · have := Pelagic.outside h hz q
      omega
  · have hp : 0 < visits P r (row P r b 0) := by
      rcases one_or_two h hz b with ⟨_,s⟩|h₂
      · exact List.length_pos_of_mem (mem_layerPhases.mpr ⟨s.phase,s.level⟩)
      · change 2 ≤ visits P r (row P r b 0) at h₂
        omega
    have := (range P r (row P r b 2) (!b)).2
    split at this <;> omega

end LangtonsAnt.OddTransit.Atoll
