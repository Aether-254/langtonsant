import LagoonShade

/-!
# Six per seam at winding two

On eight visits a zero tag requires the allocation (3 up, 5 down);
both tags agree. On nine visits exactly one tag is zero so at most
five units are charged on one face and four on the other.
-/
namespace LangtonsAnt.OddTransit.Lagoon
open TwoCellDiagonal Wall RankPorts
open Light (neighbor)
open Ray (Low roster Roster)
variable (w : TwinWall.Word) {t : Int}

def rate (v a : Nat) (s : Bool) :=
  if a=1 then 4 else if s=true ∧ v≤8 then 3 else 5

theorem balanced {v a b : Nat} (hv : 8 ≤ v) (ha : a<2) (hb : b<2)
    (ht : (a+b)%2 = v%2) : rate v a true + rate v b false ≤ v := by
  simp only [rate, Bool.false_eq_true]
  grind

def heavy (t : Int) (s : Bool) :=
  rate (visits w.P w.read t) (tag w t s) s

noncomputable def ticket (t : Int) (s : Bool) : Nat := by
  classical
  exact if low : Low w.P w.read t then cost (Classical.choice low.2) s else heavy w t s

theorem low_ticket (hl : Low w.P w.read t) (s : Bool) :
    ticket w t s = cost (Classical.choice hl.2) s := by
  simp only [ticket,hl,↓reduceDIte]

theorem high_ticket (hl : ¬Low w.P w.read t) (s : Bool) :
    ticket w t s = heavy w t s := by
  simp only [ticket,hl,↓reduceDIte]

theorem range (t : Int) (s : Bool) :
    1 ≤ ticket w t s ∧ ticket w t s ≤ 5 := by
  by_cases hl : Low w.P w.read t
  · rw [low_ticket w hl]
    have hp := bounds (Classical.choice hl.2) s
    exact ⟨hp.1,Nat.le_trans hp.2.1 (by decide)⟩
  · rw [high_ticket w hl]
    unfold heavy rate
    split <;> first | decide | split <;> decide

theorem conserved (hl : botLayer w.P w.read < t) (hu : t < topLayer w.P w.read)
    (ht : t%2=1) :
    ticket w t false + ticket w t true ≤ 1*visits w.P w.read t := by
  rw [Nat.one_mul]
  by_cases hv : visits w.P w.read t ≤ 7
  · have low : Low w.P w.read t := ⟨hv,roster w.ok (by rw [w.drift];rfl) hl hu ht hv⟩
    rw [low_ticket w low,low_ticket w low]
    exact paid _
  · have low : ¬Low w.P w.read t := fun hm => hv hm.1
    rw [high_ticket w low,high_ticket w low,Nat.add_comm]
    exact balanced (by omega) (Nat.mod_lt _ (by decide : 0<2))
      (Nat.mod_lt _ (by decide : 0<2)) (parity w t)

private theorem against_high (s : Bool) (hh : ¬Low w.P w.read (neighbor t s)) :
    6 ≤ ticket w t s + ticket w (neighbor t s) (!s) := by
  rw [high_ticket w hh]
  by_cases hl : Low w.P w.read t
  · rw [low_ticket w hl,heavy,← opposite w,low_tag w (Classical.choice hl.2) s]
    let q := Classical.choice hl.2
    have hb := bounds q s
    by_cases ht : Harbor.tag q s=1
    · rw [rate,ite_eq_left ht]
      exact Nat.add_le_add_right (hb.2.2.1 ht) 4
    have ht₀ : Harbor.tag q s=0 := by unfold Harbor.tag at *;omega
    rw [rate,ite_eq_right ht]
    split
    · next he =>
      have hs : s=false := by simpa using he.1
      by_cases hc : 3 ≤ cost q s
      · exact Nat.add_le_add_right hc 3
      obtain ⟨e,m,z⟩ := hb.2.2.2 ht₀ hs (Nat.lt_of_not_ge hc)
      have hv := Reef.nine w.ok (by rw [w.drift];rfl) (by rw [w.drift];decide) q (s:=s) e m z
      omega
    · exact Nat.add_le_add_right hb.1 5
  · rw [high_ticket w hl]
    unfold heavy rate
    grind

theorem seam (t : Int) : 6 ≤ ticket w t true + ticket w (t+2) false := by
  by_cases hl : Low w.P w.read t
  · by_cases hh : Low w.P w.read (t+2)
    · rw [low_ticket w hl,low_ticket w hh]
      exact revenue w.ok (by rw [w.drift];rfl) w.drift _ _ hl.1 hh.1
    · exact against_high w (t:=t) true hh
  · rw [Nat.add_comm]
    have hn : ¬Low w.P w.read (neighbor (t+2) false) := by simpa [neighbor] using hl
    simpa [neighbor] using against_high w (t:=t+2) false hn

noncomputable def ledger : FaceLedger w.P w.read 1 6 where
  ticket := ticket w
  row _ := conserved w
  seam := seam w

end LangtonsAnt.OddTransit.Lagoon
