import PelagicRevenue

/-!
# The heavy-row allocation

On an eight-visit layer with at least five downward departures, pay
nine down and seven up. At most three departures remain available
upward, so the other neighbour cannot present another crowded face.
Otherwise eight in both directions suffices. Rows with more visits
can afford both the possible bonus below and eight above.
-/
namespace LangtonsAnt.OddTransit.Pelagic
open TwoCellDiagonal Wall
open Ray (Roster Low roster)
open RankPorts.Pressure (count)
variable {P : Nat} {r : Nat → Bool} {t : Int}

def heavy (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) :=
  if s then if visits P r t = 8 ∧ 5 ≤ count P r t false then 7 else 8
  else if 5 ≤ count P r t false then 9 else 8

noncomputable def ticket (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) : Nat := by
  classical
  exact if low : Low P r t then Gulf.cost (Classical.choice low.2) s
    else heavy P r t s

theorem low_ticket (hl : Low P r t) (s : Bool) :
    ticket P r t s = Gulf.cost (Classical.choice hl.2) s := by
  simp only [ticket,hl,↓reduceDIte]

theorem high_ticket (hl : ¬Low P r t) (s : Bool) :
    ticket P r t s = heavy P r t s := by
  simp only [ticket,hl,↓reduceDIte]

theorem heavy_range (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) :
    7 ≤ heavy P r t s ∧ heavy P r t s ≤ 9 := by
  unfold heavy
  repeat' first | split | decide

theorem ticket_bound (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) :
    (if s then 2 else 3) ≤ ticket P r t s := by
  by_cases hl : Low P r t
  · rw [low_ticket hl]
    exact Nat.le_trans (Nat.le_add_right _ _) (Gulf.range _ _ _ _)
  · rw [high_ticket hl]
    have := heavy_range P r t s
    split <;> omega

theorem conserved (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1) :
    ticket P r t false + ticket P r t true ≤ 2*visits P r t := by
  by_cases hv : visits P r t ≤ 7
  · have low : Low P r t := ⟨hv,roster h hz hl hu ht hv⟩
    rw [low_ticket low,low_ticket low]
    exact Nat.le_of_eq (Gulf.paid _)
  · have low : ¬Low P r t := fun hm => hv hm.1
    rw [high_ticket low,high_ticket low]
    simp [heavy]
    split <;> split <;> omega

private theorem cheap_up (q : Roster P r t) (hc : Gulf.cost q true < 3) :
    (q.extra true).length=0 ∧ q.matched true=2 ∧ q.align=false := by
  simp only [Gulf.cost,Gulf.fee,Gulf.base,↓reduceIte] at hc
  split at hc <;> repeat' first | split at hc | omega | contradiction
  all_goals grind

private theorem against_high (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1)
    (s : Bool) (hh : ¬Low P r (Light.neighbor t s)) :
    11 ≤ ticket P r t s + ticket P r (Light.neighbor t s) (!s) := by
  rw [high_ticket hh]
  have hb := (heavy_range P r (Light.neighbor t s) (!s)).1
  by_cases hl : Low P r t
  · have ht := ticket_bound P r t s
    rw [low_ticket hl] at ht ⊢
    let q := Classical.choice hl.2
    change 11 ≤ Gulf.cost q s + _
    change (if s then 2 else 3) ≤ Gulf.cost q s at ht
    cases s
    · by_cases hc : Gulf.cost q false < 4
      · obtain ⟨e,m,z⟩ := Gulf.cheap q hc
        have hp := (pressure h hz hk q (s:=false) e m z).1
        have hw : count P r (Light.neighbor t false) true + count P r (Light.neighbor t false) false =
            visits P r (Light.neighbor t false) := Spark.total _ _ _ _ _
        simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,heavy] at ht hp ⊢
        split <;> omega
      · omega
    · by_cases hc : Gulf.cost q true < 3
      · obtain ⟨e,m,z⟩ := cheap_up q hc
        have hp := (pressure h hz hk q (s:=true) e m z).1
        simp only [Bool.not_true] at hp
        simp [heavy,hp] at ht ⊢
        omega
      · simp [heavy]
        split <;> omega
  · rw [high_ticket hl]
    have := (heavy_range P r t s).1
    omega

theorem seam (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (t : Int) :
    11 ≤ ticket P r t true + ticket P r (t+2) false := by
  by_cases hl : Low P r t
  · by_cases hh : Low P r (t+2)
    · rw [low_ticket hl,low_ticket hh]
      exact revenue h hz hk _ _
    · exact against_high h hz hk (t:=t) true hh
  · rw [Nat.add_comm]
    have hn : ¬Low P r (Light.neighbor (t+2) false) := by simpa [Light.neighbor] using hl
    simpa [Light.neighbor] using against_high h hz hk (t:=t+2) false hn

end LangtonsAnt.OddTransit.Pelagic
