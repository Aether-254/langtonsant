import RippleDelay
import RippleOpening

/-!
# Exact ambiguous prefixes on a single standard signal

The fixed planted board has 15 black cells. For m<15 the planted
board need not itself fit the budget: both small witnesses then
reproduce just the stated prefix of its signal.
-/
namespace LangtonsAnt.Ripple.Garden

def last (m : Nat) := if m<18 then early m else width m

variable {m n N : Nat}

theorem demand_mono {a b : Nat} (h : a≤b) : demand a≤demand b := by
  have ha := bill_mono w h
  have hb : other a≤other b := bill_mono _ h
  unfold demand;omega

theorem breakpoint (m : Nat) : demand (last m)≤m ∧ m<demand (last m+1) := by
  by_cases h : m<18
  · obtain ⟨hq,ha,hb,_⟩ := of_decide_eq_true (List.all_eq_true.mp early_ok _ (List.mem_range.mpr h))
    rw [last,ite_eq_left h,←budget_eq (Nat.le_of_lt hq),←budget_eq hq]
    exact ⟨ha,hb⟩
  · have he := crossing (m:=m) (by omega)
    have hw : 86≤width m := by unfold width;omega
    simp only [last,h,↓reduceIte,demand,paid_exact hw,paid_exact (Nat.le_succ_of_le hw),he.1,he.2]
    omega

theorem fits_iff : demand n≤m ↔ n≤last m := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro h₀
    exact Nat.not_lt_of_ge (Nat.le_trans (demand_mono h₀) h) (breakpoint m).2
  · intro h
    exact Nat.le_trans (demand_mono h) (breakpoint m).1

theorem demand_eq (n : Nat) :
    max (bill (guess (signal planted) true) n) (bill (guess (signal planted) false) n)=demand n := by
  rw [demand,other,←planted_correct]
  cases key planted
  · exact Nat.max_comm _ _
  · rfl

theorem ambiguity :
    (Realizes (signal planted) true n m ∧ Realizes (signal planted) false n m) ↔ n≤last m := by
  rw [ambiguous,and_iff_right (valid_signal planted n),demand_eq,fits_iff]

theorem imitators :
    (Possible (signal planted) true N m ∧ Possible (signal planted) false N m) ↔
      N≤last m+2 := by
  by_cases h : N≤2
  · exact ⟨fun _ => by omega,fun _ => ⟨short _ _ _ h,short _ _ _ h⟩⟩
  · have he := ambiguity (n:=N-2) (m:=m)
    unfold Realizes at he
    rw [show N-2+2=N by omega] at he
    unfold Possible
    rw [he]
    omega

theorem ambiguous_length (m : Nat) :
    ∃ a b : State, Light a m ∧ Light b m ∧ Same (signal a) (signal b) (last m+2) ∧
      key a≠key b := by
  obtain ⟨⟨a,ha,hk,he⟩,b,hb,hl,hf⟩ := ambiguity.mpr (Nat.le_refl (last m))
  exact ⟨a,b,ha,hb,fun i hi => (he i hi).trans (hf i hi).symm,by rw [hk,hl];decide⟩

theorem sharp_signal (h : 15≤m) (N : Nat) :
    identify (sample (signal planted) N) m=some (key planted) ↔ last m+3≤N := by
  rw [identify_sample,stop_iff,and_iff_right (possible_self (fit h) N)]
  have he := imitators (N:=N) (m:=m)
  have hg := possible_self (fit h) N
  cases hk : key planted <;> rw [hk] at hg
  · rw [and_iff_left hg] at he
    change ¬Possible _ true _ _ ↔ _
    rw [he];omega
  · rw [and_iff_right hg] at he
    change ¬Possible _ false _ _ ↔ _
    rw [he];omega

theorem lower (m : Nat) : last m+3≤Hunt.deadline m := by
  have h := (Hunt.strict_gap m m (last m)).mp (ambiguous_length m)
  unfold Hunt.deadline;omega

theorem affine (m : Nat) : 52*m ≤ 11*Hunt.deadline m+315 := by
  have hl := lower m
  by_cases h : m<18
  · have hx := (of_decide_eq_true (List.all_eq_true.mp early_ok _ (List.mem_range.mpr h))).2.2.2
    rw [last,ite_eq_left h] at hl
    omega
  · have hx := (delay_bounds (m:=m) (by omega)).1
    simp [last,h] at hl
    unfold delay at hx
    omega

theorem extremal_sequence (k : Nat) : 89+104*k ≤ Hunt.deadline (18+22*k) := by
  rw [←repeated]
  exact lower_deadline (by omega)

end LangtonsAnt.Ripple.Garden
