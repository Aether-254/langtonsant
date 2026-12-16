import SignShiftUpdate

/-!
# Streaming all transient comparisons

Cache the phase-ray predicate and the pre-entrance point.
Step the original finite ant once per row while carrying just
the projected black list and one additional membership bit.
-/

namespace LangtonsAnt.SignTrace.Shifts
open Signature (Profile Certified)

structure View where
  active : List Point
  tagged : Bool

def snapshot (f : FiniteState) (r : Profile) (t : Nat) : View :=
  ⟨load f r t,decide (predecessor f r∈(f.run t).black)⟩

def tick (A : Point → Bool) (q p : Point) (z : View) : View :=
  ⟨if A p then toggleCells z.active p else z.active,
    if q=p then !z.tagged else z.tagged⟩

def compareView (z : View) : Ordering :=
  if z.active=[] then if z.tagged then .lt else .eq else .gt

def emit (A : Point → Bool) (q : Point) : Nat → FiniteState → View → List Ordering
  | 0,_,_ => []
  | n+1,g,z => compareView z :: emit A q n g.step (tick A q g.pos z)

def transientRows (f : FiniteState) (r : Profile) :=
  emit (visits f r) (predecessor f r) r.u f (snapshot f r 0)

variable {f : FiniteState} {r : Profile} {t i n : Nat}

theorem tick_eq (f : FiniteState) (r : Profile) (t : Nat) :
    tick (visits f r) (predecessor f r) (f.run t).pos (snapshot f r t)=snapshot f r (t+1) := by
  simp only [tick,snapshot,load_step,View.mk.injEq,true_and]
  by_cases he : predecessor f r=(f.run t).pos
  · rw [ite_eq_left he]
    rw [Bool.eq_iff_iff,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,
      flips,ite_eq_left he]
  rw [ite_eq_right he,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,
    flips,ite_eq_right he]

theorem compare_eq (f : FiniteState) (r : Profile) (ht : t<r.u) :
    compareView (snapshot f r t)=outcome f r t := by
  simp [compareView,snapshot,outcome,Nat.not_le_of_gt ht]

theorem emit_eq (f : FiniteState) (r : Profile) (t n : Nat) (ht : t+n=r.u) (i : Nat) :
    (emit (visits f r) (predecessor f r) n (f.run t) (snapshot f r t))[i]?=
      if i<n then some (outcome f r (t+i)) else none := by
  induction n generalizing t i with
  | zero => simp [emit]
  | succ n ih =>
    rw [emit,tick_eq,Signature.next]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,ite_eq_left (Nat.succ_pos _),Nat.add_zero,
        compare_eq _ _ (by omega)]
    | succ j =>
      rw [List.getElem?_cons_succ,ih _ (by omega),show t+1+j=t+j.succ by omega]
      simp

theorem row_eq (f : FiniteState) (r : Profile) (t : Nat) :
    (transientRows f r)[t]?=if t<r.u then some (outcome f r t) else none := by
  have hh := emit_eq f r 0 r.u (by omega) t
  rw [Nat.zero_add] at hh
  exact hh

theorem earlier_row :
    (transientRows f r)[t]?=some .lt ↔ t∈earlier f r := by
  rw [row_eq,earlier,List.mem_filter,List.mem_range,beq_iff_eq]
  by_cases h : t<r.u <;> simp [h]

theorem same_row :
    (transientRows f r)[t]?=some .eq ↔ t∈same f r := by
  rw [row_eq,same,List.mem_filter,List.mem_range,beq_iff_eq]
  by_cases h : t<r.u <;> simp [h]

end LangtonsAnt.SignTrace.Shifts
