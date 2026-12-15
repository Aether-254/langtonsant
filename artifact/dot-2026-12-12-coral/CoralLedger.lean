import CoralRevenue

/-!
# A six-unit ledger at winding at least three

A heavy row costs four units on each face. A seam can demand a
surcharge of one only with a crowded opposite face. That forces at
least nine visits on the heavy row (Reef) and five crossings on the
charged side (Pelagic). Two surcharges thus require at least ten visits.
-/
namespace LangtonsAnt.OddTransit.Coral
open TwoCellDiagonal Light Current Pelagic Wall
open Ray (Roster)
open RankPorts.Pressure (count)
variable {P : Nat} {r : Nat → Bool} {t : Int}
open Ray (Low roster)

def heavy (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) :=
  if 9 ≤ visits P r t ∧ 5 ≤ count P r t s then 5 else 4

noncomputable def ticket (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) : Nat := by
  classical
  exact if low : Low P r t then cost (Classical.choice low.2) s else heavy P r t s

theorem low_ticket (hl : Low P r t) (s : Bool) :
    ticket P r t s = cost (Classical.choice hl.2) s := by
  simp only [ticket,hl,↓reduceDIte]

theorem high_ticket (hl : ¬Low P r t) (s : Bool) :
    ticket P r t s = heavy P r t s := by
  simp only [ticket,hl,↓reduceDIte]

theorem range (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) :
    1 ≤ ticket P r t s ∧ ticket P r t s ≤ 5 := by
  by_cases hl : Low P r t
  · rw [low_ticket hl]
    have hp := bounds (Classical.choice hl.2) s
    exact ⟨hp.1,Nat.le_trans hp.2.1 (by decide)⟩
  · rw [high_ticket hl]
    unfold heavy
    split <;> decide

theorem conserved (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1) :
    ticket P r t false + ticket P r t true ≤ 1*visits P r t := by
  rw [Nat.one_mul]
  by_cases hv : visits P r t ≤ 7
  · have low : Low P r t := ⟨hv,roster h hz hl hu ht hv⟩
    rw [low_ticket low,low_ticket low]
    exact paid _
  · have low : ¬Low P r t := fun hm => hv hm.1
    rw [high_ticket low,high_ticket low]
    have hx : count P r t true + count P r t false = visits P r t :=
      Spark.total _ _ _ _ true
    unfold heavy
    split <;> split <;> omega

private theorem against_high (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 3 ≤ (wordDrift P r).1)
    (s : Bool) (hh : ¬Low P r (neighbor t s)) :
    6 ≤ ticket P r t s + ticket P r (neighbor t s) (!s) := by
  rw [high_ticket hh]
  have hn : 4 ≤ heavy P r (neighbor t s) (!s) := by unfold heavy;split <;> decide
  by_cases hv : 2 ≤ ticket P r t s
  · omega
  have hl : Low P r t := by
    apply Classical.byContradiction
    intro he
    rw [high_ticket he] at hv
    unfold heavy at hv
    split at hv <;> omega
  rw [low_ticket hl] at hv ⊢
  let q := Classical.choice hl.2
  obtain ⟨he,hm,ha⟩ := (bounds q s).2.2.1 (Nat.lt_of_not_ge hv)
  have h2 : 2 ≤ (wordDrift P r).1 := by omega
  have hx := Reef.nine h hz h2 q (s:=s) he hm ha
  have hy := (Pelagic.pressure h hz h2 q (s:=s) he hm ha).1
  rw [heavy,ite_eq_left (And.intro hx hy)]
  exact Nat.add_le_add_right (bounds q s).1 5

theorem seam (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 3 ≤ (wordDrift P r).1) (t : Int) :
    6 ≤ ticket P r t true + ticket P r (t+2) false := by
  by_cases hl : Low P r t
  · by_cases hh : Low P r (t+2)
    · rw [low_ticket hl,low_ticket hh]
      exact revenue h hz hk _ _ hl.1 hh.1
    · exact against_high h hz hk (t:=t) true hh
  · rw [Nat.add_comm]
    have hn : ¬Low P r (neighbor (t+2) false) := by simpa [neighbor] using hl
    simpa [neighbor] using against_high h hz hk (t:=t+2) false hn

noncomputable def ledger (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 3 ≤ (wordDrift P r).1) : FaceLedger P r 1 6 where
  ticket := ticket P r
  row _ := conserved h hz
  seam := seam h hz hk

theorem ends (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 3 ≤ (wordDrift P r).1) (hw : 4 ≤ layerWidth P r) :
    (ledger h hz hk).Ends 4 := by
  intro b
  rw [Nat.one_mul]
  change 4 + ticket P r (row P r b 2) (!b) ≤ _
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
    change 4+cost q (!b) ≤ _
    have hp := (bounds q (!b)).2.2.2
    have hm : q.matched (!b)+q.matched b=2 := by
      have := q.count; cases b <;> simp <;> omega
    have ht : visits P r (row P r b 2)=4+(q.extra b).length+(q.extra (!b)).length := by
      have := q.total_eq;cases b <;> simp <;> omega
    split at hp
    · next ha =>
      have := Pelagic.crowded_wall h hz (by omega) q (by omega) ha.2
      omega
    · have := Pelagic.outside h hz q
      omega
  · have hh : ¬Low P r (row P r b 2) := fun hlow => hv hlow.1
    rw [high_ticket hh]
    unfold heavy
    split <;> omega

end LangtonsAnt.OddTransit.Coral
