import ShoreRevenue
import FaceLedger

/-! # Eleven units per odd seam at two units per visit -/
namespace LangtonsAnt.OddTransit.Shore
open TwoCellDiagonal Wall
open Ray (Roster Low)
variable {P : Nat} {r : Nat → Bool} {t : Int}

private theorem against_high (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (b : Bool) (hh : ¬Low P r (Light.neighbor t b)) :
    11 ≤ ticket P r t b + ticket P r (Light.neighbor t b) (!b) := by
  have ht := ticket_range P r t b
  rw [high_ticket hh]
  split
  · omega
  next hn =>
    by_cases hl : Low P r t
    · rw [low_ticket hl]
      apply Classical.byContradiction
      intro no
      let q := Classical.choice hl.2
      have hc : cost q b < 3 := by dsimp [q]; omega
      obtain ⟨e,m,z⟩ := cheap hc
      exact hn (crowded_full h hd q z b m e)
    · rw [high_ticket hl]
      split <;> omega

theorem seam (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) (t : Int) :
    11 ≤ ticket P r t true + ticket P r (t+2) false := by
  by_cases hl : Low P r t
  · by_cases hh : Low P r (t+2)
    · rw [low_ticket hl,low_ticket hh]
      exact revenue h hd _ _ hl.1 hh.1
    · exact against_high h hd (t:=t) true hh
  · rw [Nat.add_comm]
    have hn : ¬Low P r (Light.neighbor (t+2) false) := by simpa [Light.neighbor] using hl
    simpa [Light.neighbor] using against_high h hd (t:=t+2) false hn

/-- A ticket above nine can be reduced without losing any seam:
    each neighbor contributes at least two. -/
noncomputable def ledger (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    FaceLedger P r 2 11 where
  ticket t s := min 9 (ticket P r t s)
  row t hl hu ht := by have := conserved h hd hl hu ht;omega
  seam t := by
    have := seam h hd t
    have := ticket_range P r t true
    have := ticket_range P r (t+2) false
    omega

theorem splice (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    {M : Nat → Nat} (hi : Flint.Incidence P r M)
    {d n a c : Nat} (hl : 1 ≤ d) (hle : d ≤ n) (hu : (n:Int) ≤ layerWidth P r)
    (ho : d%2=1) (he : n%2=1) (ha : a ≤ M d) (hc : 2*(M n+c) ≤ P) :
    4*(a+c)+11*(n-d) ≤ 2*P+14 := by
  have hg := (ledger h hd).gap (TwoCellDiagonal.botLayer_odd h hd)
    (FaceLedger.of_incidence hi) hl hle hu ho he (F:=2) (G:=9)
    (by intro t; change 2≤min 9 (ticket P r t true) ∧ min 9 (ticket P r t true) ≤ 9
        have := ticket_range P r t true;omega)
  omega

end LangtonsAnt.OddTransit.Shore
