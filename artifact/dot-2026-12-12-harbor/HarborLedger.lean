import HarborFees
import FaceLedger

/-! # Seventeen units per seam -/
namespace LangtonsAnt.OddTransit.Harbor
open TwoCellDiagonal Wall
open Ray (Roster Low roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

def heavy (v : Nat) (s : Bool) :=
  if 10 ≤ v then if s then 13 else 14 else if s then 11 else 13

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
    (if s then 3 else 4) ≤ ticket P r t s := by
  by_cases hl : Low P r t
  · rw [low_ticket hl]
    exact range _ _ _ _
  · rw [high_ticket hl]
    unfold heavy
    repeat' first | split | decide

theorem conserved (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1) :
    ticket P r t false + ticket P r t true ≤ 3*visits P r t := by
  by_cases hv : visits P r t ≤ 7
  · have low : Low P r t := ⟨hv,roster h (by rw [hd];rfl) hl hu ht hv⟩
    rw [low_ticket low,low_ticket low]
    exact paid _
  · have low : ¬Low P r t := fun hm => hv hm.1
    rw [high_ticket low,high_ticket low]
    unfold heavy
    split <;> simp <;> omega

private theorem against_high (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (s : Bool) (hh : ¬Low P r (Light.neighbor t s)) :
    17 ≤ ticket P r t s + ticket P r (Light.neighbor t s) (!s) := by
  have ht := ticket_bound P r t s
  rw [high_ticket hh]
  by_cases hv : 10 ≤ visits P r (Light.neighbor t s)
  · cases s <;> simp [heavy,hv] at ht ⊢ <;> omega
  by_cases hl : Low P r t
  · rw [low_ticket hl]
    let q := Classical.choice hl.2
    have hc : (if s then 4 else 6) ≤ cost q s := by
      apply Classical.byContradiction
      intro no
      obtain ⟨e,m,z⟩ := cheap q s (Nat.lt_of_not_ge no)
      exact hv (Shore.crowded_full h hd q z s m e)
    change 17 ≤ cost q s + _
    cases s <;> simp [heavy,hv] at hc ⊢ <;> omega
  · rw [high_ticket hl]
    cases s <;> simp [heavy,hv] <;> split <;> decide

theorem seam (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) (t : Int) :
    17 ≤ ticket P r t true + ticket P r (t+2) false := by
  by_cases hl : Low P r t
  · by_cases hh : Low P r (t+2)
    · rw [low_ticket hl,low_ticket hh]
      exact revenue h hd _ _ hl.1 hh.1
    · exact against_high h hd (t:=t) true hh
  · rw [Nat.add_comm]
    have hn : ¬Low P r (Light.neighbor (t+2) false) := by simpa [Light.neighbor] using hl
    simpa [Light.neighbor] using against_high h hd (t:=t+2) false hn

/-- Thirteen suffices on every upward face because its partner
    contributes at least four. -/
noncomputable def ledger (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    FaceLedger P r 3 17 where
  ticket t s := if s then min 13 (ticket P r t true) else ticket P r t false
  row t hl hu ht := by
    have := conserved h hd hl hu ht
    simp
    omega
  seam t := by
    have := seam h hd t
    have hb : 4 ≤ ticket P r (t+2) false := ticket_bound P r (t+2) false
    simp
    omega

theorem splice (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    {M : Nat → Nat} (hi : Flint.Incidence P r M)
    {d n a c : Nat} (hl : 1 ≤ d) (hle : d ≤ n) (hu : (n:Int) ≤ layerWidth P r)
    (ho : d%2=1) (he : n%2=1) (ha : a ≤ M d) (hc : 2*(M n+c) ≤ P) :
    6*(a+c)+17*(n-d) ≤ 3*P+20 := by
  have hg := (ledger h hd).gap (TwoCellDiagonal.botLayer_odd h hd)
    (FaceLedger.of_incidence hi) hl hle hu ho he (F:=3) (G:=13)
    (by intro t;change 3≤min 13 (ticket P r t true) ∧ min 13 (ticket P r t true) ≤ 13
        have hb : 3 ≤ ticket P r t true := ticket_bound P r t true;omega)
  omega

end LangtonsAnt.OddTransit.Harbor
