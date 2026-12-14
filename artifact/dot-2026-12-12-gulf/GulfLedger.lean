import GulfRevenue
import FaceLedger

/-! # Eleven units per seam -/
namespace LangtonsAnt.OddTransit.Gulf
open TwoCellDiagonal Wall
open Ray (Roster Low roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

def heavy (v : Nat) (s : Bool) :=
  if s then if v=8 then 7 else 8 else 9

noncomputable def ticket (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) : Nat := by
  classical
  exact if low : Low P r t then cost (Classical.choice low.2) s
    else heavy (visits P r t) s

theorem low_ticket (hl : Low P r t) (s : Bool) :
    ticket P r t s = cost (Classical.choice hl.2) s := by
  simp only [ticket,hl,↓reduceDIte]

theorem high_ticket (hl : ¬Low P r t) (s : Bool) :
    ticket P r t s = heavy (visits P r t) s := by
  simp only [ticket,hl,↓reduceDIte]

theorem ticket_bound (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) :
    (if s then 2 else 3) ≤ ticket P r t s := by
  by_cases hl : Low P r t
  · rw [low_ticket hl]
    unfold cost
    exact Nat.le_trans (Nat.le_add_right _ _) (range _ _ _ _)
  · rw [high_ticket hl]
    unfold heavy
    repeat' first | split | decide

theorem conserved (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1) :
    ticket P r t false + ticket P r t true ≤ 2*visits P r t := by
  by_cases hv : visits P r t ≤ 7
  · have low : Low P r t := ⟨hv,roster h (by rw [hd];rfl) hl hu ht hv⟩
    rw [low_ticket low,low_ticket low]
    exact Nat.le_of_eq (paid _)
  · have low : ¬Low P r t := fun hm => hv hm.1
    rw [high_ticket low,high_ticket low]
    unfold heavy
    simp
    split <;> omega

private theorem against_high (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (s : Bool) (hh : ¬Low P r (Light.neighbor t s)) :
    11 ≤ ticket P r t s + ticket P r (Light.neighbor t s) (!s) := by
  have ht := ticket_bound P r t s
  rw [high_ticket hh]
  cases s
  · by_cases hv : visits P r (Light.neighbor t false) = 8
    · by_cases hl : Low P r t
      · rw [low_ticket hl]
        let q := Classical.choice hl.2
        have hc : 4 ≤ cost q false := by
          apply Classical.byContradiction
          intro no
          obtain ⟨e,m,z⟩ := cheap q (Nat.lt_of_not_ge no)
          exact (RankPorts.Gulf.crowded h hd q (s:=false) e m z).2 hv
        change 11 ≤ cost q false + _
        simp [heavy,hv]
        omega
      · rw [high_ticket hl]
        simp [heavy,hv]
    · simp [heavy,hv] at ht ⊢
      omega
  · simp [heavy] at ht ⊢
    omega

theorem seam (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3)) (t : Int) :
    11 ≤ ticket P r t true + ticket P r (t+2) false := by
  by_cases hl : Low P r t
  · by_cases hh : Low P r (t+2)
    · rw [low_ticket hl,low_ticket hh]
      exact revenue h hd _ _
    · exact against_high h hd (t:=t) true hh
  · rw [Nat.add_comm]
    have hn : ¬Low P r (Light.neighbor (t+2) false) := by simpa [Light.neighbor] using hl
    simpa [Light.neighbor] using against_high h hd (t:=t+2) false hn

/-- Clip the upward face at eight, since its partner is worth at least three. -/
noncomputable def ledger (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3)) :
    FaceLedger P r 2 11 where
  ticket t s := if s then min 8 (ticket P r t true) else ticket P r t false
  row t hl hu ht := by
    have := conserved h hd hl hu ht
    simp
    omega
  seam t := by
    have := seam h hd t
    have hb : 3 ≤ ticket P r (t+2) false := ticket_bound P r (t+2) false
    simp
    omega

theorem splice (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    {M : Nat → Nat} (hi : Flint.Incidence P r M)
    {d n a c : Nat} (hl : 1 ≤ d) (hle : d ≤ n) (hu : (n:Int) ≤ layerWidth P r)
    (ho : d%2=1) (he : n%2=1) (ha : a ≤ M d) (hc : 2*(M n+c) ≤ P) :
    4*(a+c)+11*(n-d) ≤ 2*P+12 := by
  have hg := (ledger h hd).gap (botLayer_odd_of_layer_zero h (by rw [hd];rfl))
    (FaceLedger.of_incidence hi) hl hle hu ho he (F:=2) (G:=8)
    (by intro t;change 2≤min 8 (ticket P r t true) ∧ min 8 (ticket P r t true) ≤ 8
        have hb : 2 ≤ ticket P r t true := ticket_bound P r t true;omega)
  omega

end LangtonsAnt.OddTransit.Gulf
