import SnowQuaySeed

/-!
# A common finite objective for both discovery questions

Retain a prefix exactly when the tape can be realized on B marks
with at most R repeats. Build the better child by comparing
length plus volume. The objective is strictly increasing in
either coordinate; the two coordinate bounds turn out to be
simultaneously attainable.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Quay
open Winding.Fare.Word

instance legalDecidable (B R : Nat) (xs : List Bool) : Decidable (Legal B R xs) := by
  unfold Legal
  infer_instance

def value (xs : List Bool) := xs.length+volume xs

def choose (xs ys : List Bool) := if value xs<value ys then ys else xs

def climb (B R : Nat) : Nat → List Bool → List Bool
  | 0, xs => xs
  | k+1, xs =>
    let go := fun b => if Legal B R (xs++[b]) then climb B R k (xs++[b]) else xs
    choose xs (choose (go false) (go true))

def fork (B R k : Nat) (xs : List Bool) (b : Bool) :=
  if Legal B R (xs++[b]) then climb B R k (xs++[b]) else xs

def top (B R N : Nat) := climb B R N []

variable {xs ys : List Bool} {B R K N : Nat}

theorem step (B R k : Nat) (xs : List Bool) :
    climb B R (k+1) xs=choose xs (choose (fork B R k xs false) (fork B R k xs true)) := by
  rw [climb] <;> rfl

theorem benefits (xs ys : List Bool) :
    value xs≤value (choose xs ys) ∧ value ys≤value (choose xs ys) := by
  unfold choose
  split <;> omega

theorem room (h : Legal B R xs) (hk : xs.length+K≤N) :
    Legal B R (climb B R K xs) ∧ (climb B R K xs).length≤N := by
  induction K generalizing xs with
  | zero => exact ⟨h,hk⟩
  | succ k ih =>
    have hc (b : Bool) :
        Legal B R (fork B R k xs b) ∧ (fork B R k xs b).length≤N := by
      unfold fork
      split
      next he => exact ih he (by simp;omega)
      next => exact ⟨h,by omega⟩
    rw [step]
    have keep {u v : List Bool} (hu : Legal B R u ∧ u.length≤N)
        (hv : Legal B R v ∧ v.length≤N) : Legal B R (choose u v) ∧ (choose u v).length≤N := by
      unfold choose
      split
      · exact hv
      exact hu
    exact keep ⟨h,by omega⟩ (keep (hc false) (hc true))

theorem bounds (B R N : Nat) :
    Legal B R (top B R N) ∧ (top B R N).length≤N :=
  room (xs:=[]) (K:=N) ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩ (by simp)

theorem dominates_tail (K : Nat) (h : Legal B R (xs++ys)) (hk : ys.length≤K) :
    value (xs++ys)≤value (climb B R K xs) := by
  induction K generalizing xs ys with
  | zero =>
    have he : ys=[] := List.length_eq_zero_iff.mp (by omega)
    rw [he,List.append_nil,climb]
    exact Nat.le_refl _
  | succ k ih =>
    rw [step]
    cases ys with
    | nil =>
      rw [List.append_nil]
      exact (benefits _ _).1
    | cons b zs =>
      have ht : xs++b::zs=xs++[b]++zs := by simp
      rw [ht] at h ⊢
      have he : Legal B R (xs++[b]) := h.initial
      have hi := ih h (by simp at hk;omega)
      have hc : fork B R k xs b=climb B R k (xs++[b]) := ite_eq_left he
      rw [←hc] at hi
      apply Nat.le_trans hi
      apply Nat.le_trans _ (benefits _ _).2
      cases b
      · exact (benefits _ _).1
      · exact (benefits _ _).2

theorem majorizes (h : Legal B R xs) (hn : xs.length≤N) :
    value xs≤value (top B R N) :=
  dominates_tail N (xs:=[]) (ys:=xs) h hn

theorem experiment {f : FiniteState} (hb : f.black.length=B) {n : Nat}
    (hr : n≤Survey.reach f.toState n+R) (hn : n≤N) :
    n+Survey.reach f.toState n≤value (top B R N) := by
  have hx := displays f.toState n
  have hl : (tape f.toState n).length=n := by simp [tape]
  have hh := majorizes (N:=N) (accept hb hx (R:=R) (by rw [hl];exact hr))
    (by rw [hl];exact hn)
  unfold value at hh ⊢
  rw [(counts hx).1,hl] at hh
  exact hh

#print axioms step
#print axioms benefits
#print axioms room
#print axioms bounds
#print axioms dominates_tail
#print axioms majorizes
#print axioms experiment
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Quay
