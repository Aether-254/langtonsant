import GulfProof

/-!
# The four incident whites above a full aligned face

The extra white belongs to the upper row. Both possible diagrams
are recorded exactly, before taking account of the winding.
-/
namespace LangtonsAnt.OddTransit.Coral
open Spark Spark.Node

def active (p : Bool) : List Node := [a,b,if p then c else d,zeta]

def pattern (l r : List Node) :=
  (l=[] ∧ r=[b,zeta,d,a]) ∨ (l=[zeta,d,b] ∧ r=[a])

instance (l r : List Node) : Decidable (pattern l r) := by unfold pattern;infer_instance

def splits (xs : List Node) :=
  (List.range 5).all fun j =>
    !(admit true true (xs.take j) (xs.drop j)) || decide (pattern (xs.take j) (xs.drop j))

def paths (p : Bool) (xs : List Node) : Nat → Bool
  | 0 => splits xs
  | n+1 => (active p).all fun i => decide (i ∈ xs) || paths p (xs ++ [i]) n

theorem closed (p : Bool) : paths p [] 4 = true := by
  cases p <;> decide +kernel

private theorem covers {p : Bool} {xs ys : List Node} {n : Nat}
    (h : paths p xs n=true) (hw : ys ⊆ active p)
    (hn : (xs++ys).Nodup) (hl : ys.length=n) : splits (xs++ys)=true := by
  induction ys generalizing xs n with
  | nil => subst n;rw [List.append_nil];exact h
  | cons i ys ih =>
    subst n
    rw [List.length_cons,paths] at h
    have hi := List.all_eq_true.mp h i (hw List.mem_cons_self)
    have ne : i ∉ xs := by
      intro e
      exact (List.nodup_append.mp hn).2.2 i e i List.mem_cons_self rfl
    simp [ne] at hi
    have he : ys ⊆ active p := fun j hj => hw (List.mem_cons_of_mem _ hj)
    simpa using ih hi he (by simpa using hn) rfl

theorem survivor {l r : List Node} {p : Bool}
    (hw : ∀ i, i ∈ l++r ↔ i ∈ active p)
    (hn : (l++r).Nodup) (ha : admit true true l r = true) : pattern l r := by
  have h₁ : l++r ⊆ active p := fun i => (hw i).mp
  have h₂ : active p ⊆ l++r := fun i => (hw i).mpr
  have h₃ : (active p).Nodup := by cases p <;> decide
  have hs := covers (closed p) h₁ (by simpa using hn)
    (Nat.le_antisymm (hn.length_le_of_subset h₁) (h₃.length_le_of_subset h₂))
  have hu : (l++r).length ≤ 4 := hn.length_le_of_subset h₁
  simp only [List.nil_append,splits] at hs
  have h := List.all_eq_true.mp hs l.length (List.mem_range.mpr (by simp at hu;omega))
  simpa [ha] using h

end LangtonsAnt.OddTransit.Coral
