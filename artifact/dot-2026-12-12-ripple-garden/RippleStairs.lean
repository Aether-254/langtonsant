import RippleHarvest

/-!
# Exact prices from the phase-eight timetable

Offsets are measured from interior query 86. On each further block,
the true invoice stays at 15 and the other invoice rises by 22.
-/
namespace LangtonsAnt.Ripple.Garden

theorem arrivals_ge {j n i : Nat} (h : j∈arrivals n i) : i≤j := by
  induction n generalizing i with
  | zero => simp [arrivals] at h
  | succ n ih =>
    rw [arrivals] at h
    split at h
    · rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih h)
    · exact Nat.le_of_succ_le (ih h)

theorem arrivals_trim (i : Nat) {n t : Nat} (h : t≤n) :
    (arrivals n i).filter (fun j => decide (j<i+t))=arrivals t i := by
  induction n generalizing i t with
  | zero =>
    have he : t=0 := by omega
    simp [he,arrivals]
  | succ n ih =>
    cases t with
    | zero =>
      change _=[]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      obtain ⟨hg,he⟩ := List.mem_filter.mp hj
      have := arrivals_ge hg
      have := of_decide_eq_true he
      omega
    | succ t =>
      rw [arrivals,arrivals,show i+t.succ=i+1+t by omega]
      split
      · simp only [List.filter_cons,decide_eq_true_eq,ite_eq_left (by omega : i<i+1+t)]
        rw [ih (i+1) (by omega : t≤n)]
      · exact ih (i+1) (by omega)

def other (n : Nat) := bill (guess (signal planted) (!key planted)) n

theorem planted_correct : guess (signal planted) (key planted)=w := by
  rw [right_guess]
  funext j
  rw [canonical,normalize_readColor,planted_read]
  rfl

theorem combined {n : Nat} (h : 86≤n) : 15+other n=(roll w n).length := by
  have hc := split_bill (opposite_guess (signal planted) (key planted)) n
  rw [planted_correct,paid_exact h] at hc
  exact hc

theorem accounting (t k : Nat) :
    other (86+t+104*k)=18+(arrivals t 86).length+22*k := by
  induction k with
  | zero =>
    have h : (roll w 86).length=33 := (congrArg List.length init_state.2.2).trans rfl
    have he := combined (n:=86+t) (by omega)
    rw [count_hits,h] at he
    rw [Nat.mul_zero,Nat.add_zero]
    omega
  | succ k ih =>
    have hl := growth (t+104*k)
    rw [←Nat.add_assoc] at hl
    have h₁ := combined (n:=86+t+104*k) (by omega)
    have h₂ := combined (n:=86+t+104*k+104) (by omega)
    rw [show 86+t+104*k.succ=86+t+104*k+104 by omega]
    omega

def offset (j : Nat) := timetable[j]?.getD 86 - 86

def portion (t : Nat) := (timetable.filter fun j => decide (j<86+t)).length

set_option maxRecDepth 5000 in
theorem stairs : (List.range 22).all (fun j =>
    let r := offset j
    decide (r<104 ∧ portion r=j ∧ portion (r+1)=j+1 ∧
      104*j ≤ 22*r+716 ∧ 22*r≤104*j))=true := by decide +kernel

theorem portion_eq {t : Nat} (h : t≤104) :
    portion t=(arrivals t 86).length := by
  rw [portion,←table_ok,arrivals_trim 86 h]

theorem ticks {j : Nat} (h : j<22) (k : Nat) :
    other (86+offset j+104*k)=18+j+22*k ∧
    other (86+offset j+104*k+1)=18+j+22*k+1 := by
  obtain ⟨hr,ht,hq,_⟩ := of_decide_eq_true (List.all_eq_true.mp stairs _ (List.mem_range.mpr h))
  rw [accounting,←portion_eq (Nat.le_of_lt hr),ht,
    show 86+offset j+104*k+1=86+(offset j+1)+104*k by omega,
    accounting,←portion_eq (by omega : offset j+1≤104),hq]
  omega

end LangtonsAnt.Ripple.Garden
