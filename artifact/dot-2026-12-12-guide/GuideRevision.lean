import GuideSignature

/-!
# A finite bound on the number of mind changes

The learner has only the preceding colors and knows no ink cap.
Revisions count adjacent output differences, beginning with the
prediction on the empty word.
-/
namespace LangtonsAnt.Pigment.Guide
open Ledger
set_option maxHeartbeats 0
variable {r : Check} {f : FiniteState} {n k : Nat} {a : Pair}

def observe (r : Check) (xs : List Bool) : Option Pair :=
  scan r xs.length (model xs)

def view (r : Check) (f : FiniteState) (n : Nat) := observe r (tape f.toState n)

def present : Option Pair → Nat
  | none => 0
  | some _ => 1

def changes {α : Type} [DecidableEq α] (answer : Nat → α) : Nat → Nat
  | 0 => 0
  | n+1 => changes answer n + if answer n=answer (n+1) then 0 else 1

theorem observe_eq (r : Check) (f : FiniteState) (n : Nat) :
    view r f n=scan r n (draft f n) := by
  simp only [view,observe,draft,tape,List.length_map,List.length_range]

theorem maintains (e : Accurate r) (m : Reduced) (l : n≤k)
    (u : errors f k≤errors f n) (h : view r f n=some a) : view r f k=some a := by
  rw [observe_eq] at h ⊢
  exact persists e m l (stable_cost l u) h

theorem price (e : Accurate r) (m : Reduced) (f : FiniteState) (n : Nat) :
    changes (view r f) (n+1) + 2*errors f n + present (view r f n) ≤
      changes (view r f) n + 2*errors f (n+1) + present (view r f (n+1)) := by
  have inc : errors f n≤errors f (n+1) :=
    Scribe.mono _ _ (Nat.le_succ n)
  rw [changes]
  cases q : view r f n with
  | none =>
    cases view r f (n+1) <;> simp [present] <;> omega
  | some a =>
    by_cases u : errors f (n+1)≤errors f n
    · rw [maintains e m (Nat.le_succ n) u q]
      simp;omega
    cases view r f (n+1) with
    | none => simp [present];omega
    | some b => simp [present];split <;> omega

theorem local_budget (e : Accurate r) (m : Reduced) (f : FiniteState) (l : n≤k) :
    changes (view r f) k + 2*errors f n + present (view r f n) ≤
      changes (view r f) n + 2*errors f k + present (view r f k) := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step k l ih =>
    have a := price (r:=r) e m f k
    rw [Nat.succ_eq_add_one]
    omega

theorem budget (e : Accurate r) (m : Reduced) (f : FiniteState) (k : Nat) :
    changes (view r f) k ≤ 2*errors f k + present (view r f k) := by
  have a := local_budget (r:=r) e m f (Nat.zero_le k)
  rw [show changes (view r f) 0=0 from rfl] at a
  omega

theorem cap (e : Accurate r) (m : Reduced) (f : FiniteState) (k : Nat) :
    changes (view r f) k ≤ 2*f.black.length + 1 := by
  have b := budget (r:=r) e m f k
  have c := capped f k
  cases q : view r f k <;> simp [present,q] at b <;> omega

theorem postprocess {α β : Type} [DecidableEq α] [DecidableEq β]
    (answer : Nat → α) (g : α → β) (n : Nat) :
    changes (fun i => g (answer i)) n≤changes answer n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [changes]
    apply Nat.add_le_add ih
    by_cases h : answer n=answer (n+1)
    · simp [h]
    simp [h];split <;> omega

#print axioms maintains
#print axioms local_budget
#print axioms budget
#print axioms cap
#print axioms postprocess
end LangtonsAnt.Pigment.Guide
